/* Internal adapter framing, carried as base64 by the platform's JSON transport.
 * No pointers, native struct layouts, times, costs, scores or receipts cross.
 * Integer fields are unsigned little-endian 64-bit words. Strings are length
 * prefixed. This header is compiled independently on both sides of the boundary.
 */
#ifndef OPENRSI_CONSENSUS_WIRE_H
#define OPENRSI_CONSENSUS_WIRE_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "common/protocol.h"

#define WIRE_MAX (6u * 1024u * 1024u - 256u)
enum operation {
  SESSION = 1, DRIVER, INIT, PROPOSE, VALIDATE, DELIVER, DEAL, EVAL,
  CRH, POLL, DROP, DESTROY, END_SESSION
};
struct wire { unsigned char *data; size_t size, pos; };
static void wire_die(const char *s) {
  fprintf(stderr, "callback transport: %s\n", s);
  exit(65);
}
static void put(struct wire *w, const void *data, size_t size) {
  if (size > WIRE_MAX - w->size) wire_die("frame exceeds declared bound");
  unsigned char *p = realloc(w->data, w->size + size + 1);
  if (!p) wire_die("allocation failed");
  w->data = p;
  if (size) memcpy(p + w->size, data, size);
  w->size += size;
}
static void word(struct wire *w, uint64_t n) {
  unsigned char b[8];
  for (int i = 0; i < 8; ++i) b[i] = (unsigned char)(n >> (i * 8));
  put(w, b, 8);
}
static uint64_t take(struct wire *w) {
  if (w->pos > w->size || w->size - w->pos < 8) wire_die("truncated integer");
  uint64_t n = 0;
  for (int i = 0; i < 8; ++i) n |= (uint64_t)w->data[w->pos++] << (i * 8);
  return n;
}
static unsigned flag(struct wire *w) {
  uint64_t n = take(w);
  if (n > 1) wire_die("invalid boolean");
  return (unsigned)n;
}
static void blob(struct wire *w, struct bytes b) {
  word(w, b.len); put(w, b.ptr, b.len);
}
static struct bytes take_blob(struct wire *w) {
  uint64_t n = take(w);
  if (w->pos > w->size || n > w->size - w->pos) wire_die("truncated bytes");
  struct bytes b = {w->data + w->pos, (size_t)n};
  w->pos += (size_t)n;
  return b;
}
static void deal(struct wire *w, struct deal_id d) {
  word(w, d.dealer); blob(w, d.tag);
}
static struct deal_id take_deal(struct wire *w) {
  struct deal_id d;
  d.dealer = take(w); d.tag = take_blob(w);
  return d;
}
static void eval_id(struct wire *w, struct eval_id e) {
  deal(w, e.deal); blob(w, e.data);
}
static struct eval_id take_eval(struct wire *w) {
  struct eval_id e;
  e.deal = take_deal(w); e.data = take_blob(w);
  return e;
}
static void consumed(struct wire *w) {
  if (w->pos != w->size) wire_die("trailing fields");
}
static void release_wire(struct wire *w) {
  free(w->data); memset(w, 0, sizeof *w);
}
static void send_frame(FILE *f, struct wire *w) {
  struct wire header = {0};
  word(&header, w->size);
  if (fwrite(header.data, 1, 8, f) != 8 ||
      (w->size && fwrite(w->data, 1, w->size, f) != w->size) ||
      fflush(f)) wire_die("write failed");
  release_wire(&header);
}
static int read_frame(FILE *f, struct wire *w) {
  unsigned char b[8];
  size_t got = fread(b, 1, 8, f);
  if (!got && feof(f)) return 0;
  if (got != 8) wire_die("truncated frame header");
  struct wire header = {b, 8, 0};
  uint64_t n = take(&header);
  if (n > WIRE_MAX) wire_die("oversized frame");
  w->data = malloc((size_t)n + 1);
  if (!w->data) wire_die("allocation failed");
  w->size = (size_t)n; w->pos = 0;
  if (n && fread(w->data, 1, (size_t)n, f) != n) wire_die("truncated frame");
  return 1;
}
static size_t count(struct wire *w) {
  uint64_t n = take(w);
  /* Every encoded element contains at least one length/integer word. */
  if (n > (w->size - w->pos) / 8) wire_die("invalid element count");
  return (size_t)n;
}
static void encode_step(struct wire *w, const struct step_result *r) {
  word(w, r->failed);
  blob(w, (struct bytes){(const uint8_t *)r->fail_reason,
                        strnlen(r->fail_reason, sizeof r->fail_reason)});
  word(w, r->n_payloads);
  for (size_t i = 0; i < r->n_payloads; ++i) {
    if (r->payloads[i].allow) wire_die("worker cannot set adversary masks");
    blob(w, r->payloads[i].data);
  }
  word(w, r->reqs.n_activate);
  for (size_t i = 0; i < r->reqs.n_activate; ++i) deal(w, r->reqs.activate[i]);
  word(w, r->reqs.n_deal);
  for (size_t i = 0; i < r->reqs.n_deal; ++i) blob(w, r->reqs.deal_tags[i]);
  word(w, r->reqs.n_reconstruct);
  for (size_t i = 0; i < r->reqs.n_reconstruct; ++i) deal(w, r->reqs.reconstruct[i]);
  word(w, r->reqs.n_call_eval);
  for (size_t i = 0; i < r->reqs.n_call_eval; ++i) eval_id(w, r->reqs.call_eval[i]);
  word(w, r->reqs.n_crh);
  for (size_t i = 0; i < r->reqs.n_crh; ++i) blob(w, r->reqs.crh_eval[i]);
  word(w, r->committed);
  if (r->committed) blob(w, r->value);
}
static struct step_result decode_step(struct wire *w, int op, int already_committed) {
  struct step_result r;
  step_result_init(&r);
  unsigned failed = flag(w);
  struct bytes reason = take_blob(w);
  if (reason.len >= sizeof r.fail_reason) wire_die("oversized failure reason");
  if (failed) step_result_fail(&r, "%.*s", (int)reason.len, (const char *)reason.ptr);
  size_t n = count(w);
  for (size_t i = 0; i < n; ++i) {
    struct bytes b = take_blob(w);
    if (b.len > 1048576) wire_die("payload exceeds upstream 1 MiB limit");
    step_result_add_payload(&r, b, NULL, 0);
  }
  n = count(w);
  for (size_t i = 0; i < n; ++i) step_result_add_activate(&r, take_deal(w));
  n = count(w);
  for (size_t i = 0; i < n; ++i) step_result_add_deal(&r, take_blob(w));
  n = count(w);
  for (size_t i = 0; i < n; ++i) step_result_add_reconstruct(&r, take_deal(w));
  n = count(w);
  for (size_t i = 0; i < n; ++i) step_result_add_call_eval(&r, take_eval(w));
  n = count(w);
  for (size_t i = 0; i < n; ++i) step_result_add_crh(&r, take_blob(w));
  unsigned committed = flag(w);
  if (committed) {
    if (already_committed) wire_die("duplicate commit");
    step_result_set_committed(&r, take_blob(w));
  }
  consumed(w);
  /* Only poll may emit actions or decide. Callback handlers return state only. */
  if (op != POLL && (r.n_payloads || r.reqs.n_activate || r.reqs.n_deal ||
      r.reqs.n_reconstruct || r.reqs.n_call_eval || r.reqs.n_crh || committed))
    wire_die("handler emitted poll-only outputs");
  /* Fixed ABI costs, reconstructed here; worker-provided counters are absent. */
  r.abi_calls = op == POLL ? 7 + !already_committed + committed : 1;
  r.measured_ns = 0; /* Never include transport time in simulated compute costs. */
  return r;
}
#endif
