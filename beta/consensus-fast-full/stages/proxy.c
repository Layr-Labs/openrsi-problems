/* Trusted replacement for upstream driver.c. All authoritative scenario state
 * remains in the unchanged simulator engine. Candidate code is never loaded. */
#include "wire.h"
#include "protocol_layer/driver/driver.h"
#include "protocol_layer/driver/isolated.h"

struct protocol_lib { int unused; };
struct protocol_session { int n; unsigned drivers; };
struct proxy { uint64_t handle; int n; unsigned committed[10]; };

static struct wire exchange(struct wire *request) {
  struct wire response = {0};
  send_frame(stdout, request); release_wire(request);
  if (!read_frame(stdin, &response)) wire_die("worker closed transport");
  return response;
}
static void ack(struct wire *request) {
  struct wire response = exchange(request);
  consumed(&response); release_wire(&response);
}
struct protocol_lib *protocol_lib_open(const char *path, char *error, size_t size) {
  (void)path; (void)error; (void)size;
  return calloc(1, sizeof(struct protocol_lib));
}
struct protocol_lib *protocol_lib_open_hooked(const char *path, void (*before_protocol)(void),
    char *error, size_t size) {
  (void)before_protocol;
  return protocol_lib_open(path, error, size);
}
void protocol_lib_close(struct protocol_lib *lib) { free(lib); }
const char *protocol_lib_describe(const struct protocol_lib *lib) {
  (void)lib; return "OpenRSI protected callback worker";
}
int64_t protocol_lib_live_states(const struct protocol_lib *lib) { (void)lib; return 0; }
struct protocol driver_isolated_create(const struct isolated_opts *opts) {
  (void)opts;
  wire_die("trusted simulator must not spawn local protocol hosts");
  return (struct protocol){0};
}
int64_t driver_isolated_take_leaks(void) { return 0; }
void driver_watchdog_install(int64_t ns) { (void)ns; }
struct protocol_session *protocol_session_new_sampled(struct protocol_lib *lib,
    int n, int q, int weak, uint64_t range, int samples, uint64_t seed) {
  (void)lib;
  if (n < 1 || n > 10 || samples) wire_die("unsupported committee configuration");
  struct wire w = {0};
  word(&w, SESSION); word(&w, n); word(&w, q); word(&w, weak);
  word(&w, range); word(&w, samples); word(&w, seed);
  ack(&w);
  struct protocol_session *s = calloc(1, sizeof *s);
  if (!s) wire_die("allocation failed");
  s->n = n; return s;
}
struct protocol_session *protocol_session_new(struct protocol_lib *lib,
    int n, int q, int weak, uint64_t range) {
  return protocol_session_new_sampled(lib, n, q, weak, range, 0, 0);
}
void protocol_session_free(struct protocol_session *s) {
  struct wire w = {0}; word(&w, END_SESSION); ack(&w); free(s);
}
static struct wire request(struct proxy *p, int op, sim_node node) {
  if (node < 0 || node >= p->n) wire_die("simulator node out of range");
  struct wire w = {0};
  word(&w, op); word(&w, p->handle); word(&w, (uint64_t)node);
  return w;
}
static struct step_result step(struct proxy *p, int op, sim_node node, struct wire *w) {
  struct wire response = exchange(w);
  struct step_result r = decode_step(&response, op, p->committed[node]);
  if (r.committed) p->committed[node] = 1;
  release_wire(&response); return r;
}
static void init(void *v, sim_node i) {
  struct wire w = request(v, INIT, i); ack(&w);
}
static void drop(void *v, sim_node i) {
  struct wire w = request(v, DROP, i); ack(&w);
}
static struct step_result propose(void *v, sim_node i, struct bytes b) {
  struct wire w = request(v, PROPOSE, i); blob(&w, b);
  return step(v, PROPOSE, i, &w);
}
static struct step_result validate(void *v, sim_node i, struct bytes b) {
  struct wire w = request(v, VALIDATE, i); blob(&w, b);
  return step(v, VALIDATE, i, &w);
}
static struct step_result deliver(void *v, sim_node i, sim_node sender, struct bytes b) {
  struct wire w = request(v, DELIVER, i); word(&w, sender); blob(&w, b);
  return step(v, DELIVER, i, &w);
}
static struct step_result deal_callback(void *v, sim_node i, struct deal_id d) {
  struct wire w = request(v, DEAL, i); deal(&w, d);
  return step(v, DEAL, i, &w);
}
static struct step_result eval_callback(void *v, sim_node i, struct eval_id e, uint64_t value) {
  struct wire w = request(v, EVAL, i); eval_id(&w, e); word(&w, value);
  return step(v, EVAL, i, &w);
}
static struct step_result crh_callback(void *v, sim_node i, struct bytes b, const uint8_t digest[32]) {
  struct wire w = request(v, CRH, i); blob(&w, b); blob(&w, (struct bytes){digest, 32});
  return step(v, CRH, i, &w);
}
static struct step_result poll_callback(void *v, sim_node i, uint64_t random) {
  struct wire w = request(v, POLL, i); word(&w, random);
  return step(v, POLL, i, &w);
}
static void destroy(void *v) {
  struct proxy *p = v;
  struct wire w = {0}; word(&w, DESTROY); word(&w, p->handle); ack(&w); free(p);
}
struct protocol driver_create(struct protocol_session *s, const struct driver_opts *opts) {
  struct proxy *p = calloc(1, sizeof *p);
  if (!p) wire_die("allocation failed");
  struct wire w = {0};
  word(&w, DRIVER); word(&w, opts->call_budget_ns); word(&w, opts->max_payload);
  struct wire response = exchange(&w);
  p->handle = take(&response); p->n = s->n;
  if (s->drivers > 1 || p->handle != s->drivers++) wire_die("invalid driver handle");
  consumed(&response); release_wire(&response);
  return (struct protocol){
    .self = p, .node_init = init, .propose = propose, .add_valid_vote = validate,
    .deliver = deliver, .asks_deliv_deal = deal_callback, .asks_deliv_eval = eval_callback,
    .crh_deliv_eval = crh_callback, .poll = poll_callback,
    .func_allow = NULL, .node_drop = drop, .destroy = destroy
  };
}
