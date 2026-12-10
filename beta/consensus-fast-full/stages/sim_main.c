/* Runs one trusted scenario/index; stdout is exclusively the callback channel. */
#include <stdlib.h>
#include "runner/runner.h"
#include "protocol_layer/driver/driver.h"
#include "common/rng.h"
#include "reporting/report.h"

int main(int argc, char **argv) {
  if (argc != 4) return 125;
  char error[CFG_ERR];
  char *end = NULL;
  long index = strtol(argv[2], &end, 10);
  if (!end || *end || index < 0 || index >= 200) return 125;
  struct cfg *config = cfg_new();
  struct sim_params params;
  if (cfg_load_file(config, argv[1], error) || sim_params_load(config, &params, error)) {
    fprintf(stderr, "%s\n", error); cfg_free(config); return 125;
  }
  if (params.run.n_seeds > 0) {
    int listed = 0;
    for (size_t i = 0; i < params.run.n_seeds; ++i) {
      if (params.run.seeds[i] == (int)index) { listed = 1; break; }
    }
    if (!listed) {
      fprintf(stderr, "execution index %ld is not listed in scenario seeds\n", index);
      sim_params_free(&params); cfg_free(config); return 125;
    }
  }
  FILE *result = fopen(argv[3], "wb");
  if (!result) { sim_params_free(&params); cfg_free(config); return 125; }
  struct protocol_lib *lib = protocol_lib_open("protected", error, sizeof error);
  if (!lib) { fclose(result); sim_params_free(&params); cfg_free(config); return 125; }
  const struct cfg_committee *c = &params.committee;
  uint64_t committee_seed = c->samples ? rng_derive(params.run.seed, 0, STREAM_COMMITTEE) : 0;
  struct protocol_session *session = protocol_session_new_sampled(
    lib, c->n, c->q, c->w, params.func.asks_int_max, c->samples, committee_seed);
  struct result_run r;
  runner_execute(lib, session, &params, (int)index, NULL, &r);
  protocol_session_free(session);
  protocol_lib_close(lib);
  /* result_run_write is the upstream binary worker transport. The scorer
   * consumes the JSON reporting format used by upstream runs.jsonl. */
  struct run_metrics metrics;
  stats_run_metrics(&r, &metrics);
  char *json = report_run_json(&r, &metrics);
  int status = fprintf(result, "%s\n", json) < 0 ? 125 : 0;
  free(json);
  result_run_free(&r); sim_params_free(&params); cfg_free(config);
  if (fclose(result)) status = 125;
  return status;
}
