/* Only compiled into the protected worker. The trusted simulator does not link
 * driver.c, Lean, dlopen or any candidate-generated object. */
#include <unistd.h>
#include "wire.h"
#include "protocol_layer/driver/confine.h"
#include "protocol_layer/driver/driver.h"

#ifdef __linux__
static void enter_confinement(void) {
  char error[256] = "";
  if (confine_enter(error, sizeof error) != 0) {
    fprintf(stderr, "%s\n", error);
    _exit(125);
  }
}
#endif

int main(int argc, char **argv) {
  if (argc != 2) return 125;
  /* Preserve a protocol FD; candidate/Lean stdout is diagnostics, not framing. */
  FILE *transport = fdopen(dup(STDOUT_FILENO), "wb");
  if (!transport || dup2(STDERR_FILENO, STDOUT_FILENO) < 0) return 125;
  char error[400];
#ifdef __linux__
  if (confine_prepare(error, sizeof error) != 0) {
    fprintf(stderr, "%s\n", error);
    return 125;
  }
  struct protocol_lib *lib = protocol_lib_open_hooked(argv[1], enter_confinement, error, sizeof error);
#else
  struct protocol_lib *lib = protocol_lib_open(argv[1], error, sizeof error);
#endif
  if (!lib) { fprintf(stderr, "%s\n", error); return 1; }
  struct protocol_session *session = NULL;
  struct protocol drivers[2] = {{0}};
  unsigned active[2] = {0}, total = 0;
  for (;;) {
    struct wire input = {0}, output = {0};
    if (!read_frame(stdin, &input)) break;
    uint64_t op = take(&input);
    if (op == SESSION) {
      if (session) wire_die("session already exists");
      uint64_t n = take(&input), q = take(&input), weak = take(&input);
      uint64_t range = take(&input), samples = take(&input), seed = take(&input);
      if (n < 1 || n > 10 || q > n || weak > n || samples) wire_die("invalid committee");
      session = protocol_session_new_sampled(lib, (int)n, (int)q, (int)weak,
                                             range, (int)samples, seed);
      if (!session) return 1;
    } else if (op == DRIVER) {
      uint64_t budget = take(&input), payload = take(&input);
      if (!session || total == 2 || budget != 5000000000ULL || payload != 1048576)
        wire_die("invalid driver setup");
      struct driver_opts opts = {(int64_t)budget, (sim_bytes)payload};
      driver_watchdog_install((int64_t)budget);
      drivers[total] = driver_create(session, &opts);
      active[total] = 1; word(&output, total++);
    } else if (op == END_SESSION) {
      if (active[0] || active[1] || !session) wire_die("session still active");
      protocol_session_free(session); session = NULL;
    } else {
      uint64_t id = take(&input);
      if (id >= total || !active[id]) wire_die("invalid driver handle");
      struct protocol *p = &drivers[id];
      if (op == DESTROY) {
        p->destroy(p->self); active[id] = 0;
      } else {
        uint64_t node = take(&input);
        if (node >= 10) wire_die("invalid node");
        struct step_result r;
        int has_result = 1;
        switch (op) {
          case INIT: p->node_init(p->self, (sim_node)node); has_result = 0; break;
          case DROP: p->node_drop(p->self, (sim_node)node); has_result = 0; break;
          case PROPOSE: r = p->propose(p->self, (sim_node)node, take_blob(&input)); break;
          case VALIDATE: r = p->add_valid_vote(p->self, (sim_node)node, take_blob(&input)); break;
          case DELIVER: {
            uint64_t sender = take(&input);
            if (sender >= 10) wire_die("invalid sender");
            r = p->deliver(p->self, (sim_node)node, (sim_node)sender, take_blob(&input)); break;
          }
          case DEAL: r = p->asks_deliv_deal(p->self, (sim_node)node, take_deal(&input)); break;
          case EVAL: {
            struct eval_id e = take_eval(&input); uint64_t v = take(&input);
            r = p->asks_deliv_eval(p->self, (sim_node)node, e, v); break;
          }
          case CRH: {
            struct bytes b = take_blob(&input), digest = take_blob(&input);
            if (digest.len != 32) wire_die("invalid digest");
            r = p->crh_deliv_eval(p->self, (sim_node)node, b, digest.ptr); break;
          }
          case POLL: r = p->poll(p->self, (sim_node)node, take(&input)); break;
          default: wire_die("unknown operation");
        }
        if (has_result) { encode_step(&output, &r); step_result_free(&r); }
      }
    }
    consumed(&input);
    send_frame(transport, &output);
    release_wire(&input); release_wire(&output);
  }
  if (session || active[0] || active[1]) return 1;
  protocol_lib_close(lib);
  fclose(transport);
  return 0;
}
