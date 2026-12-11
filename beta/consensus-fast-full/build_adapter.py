"""Compile publisher-owned adapter binaries during the offline image build."""
from pathlib import Path
import subprocess

ROOT = Path("/opt/consensus-upstream/simulator/src")
ADAPTER = Path("/opt/problem/stages")
OUT = Path("/opt/problem/bin")


def sources(directory):
    return sorted(p for p in directory.glob("*.c")
                  if not p.name.startswith("test_")
                  and p.name != "main.c" and not p.name.endswith("_glue.c"))


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    # Build the upstream C-package compiler. It is used only inside compile.py's
    # protected stage, never to load a candidate in the trusted scorer.
    subprocess.run(["make", "-j4", "build/sim"], cwd=ROOT, check=True)
    src = ROOT / "src"
    common = sources(src / "common")
    flags = ["gcc", "-std=c11", "-D_GNU_SOURCE", "-O2", "-Wall", "-Wextra",
             "-Werror=implicit-function-declaration",
             "-I", str(src), "-I", str(ADAPTER)]
    driver = [src / "protocol_layer/driver/driver.c",
              src / "protocol_layer/driver/confine.c",
              src / "protocol_layer/driver/toy_builtin.c"]
    subprocess.run(flags + [str(p) for p in common + driver]
                   + [str(ADAPTER / "protocol_worker.c"), "-o", str(OUT / "protocol-worker"),
                      "-lm", "-ldl"], check=True)
    # Preserve the pinned runner's scenario setup and execution code verbatim.
    # Its later package loading/forking entrypoints must not be linked here.
    runner = (src / "runner/runner.c").read_text()
    marker = "/* ---- protocol library ---- */"
    if runner.count(marker) != 1:
        raise ValueError("pinned runner boundary changed")
    trusted_runner = OUT / "trusted_runner.c"
    trusted_runner.write_text(runner.split(marker)[0])
    selected = list(common)
    for name in ("configuration_loader", "adversary", "resource_models/network",
                 "resource_models/size", "resource_models/compute",
                 "resource_models/functionality", "scenario_layer/workload",
                 "scenario_layer/scenario", "observers", "simulator_core/scheduler",
                 "simulator_core/node_runtime", "simulator_core/engine", "statistics",
                 "reporting"):
        selected.extend(sources(src / name))
    selected += [src / "protocol_layer/package/json.c", trusted_runner,
                 ADAPTER / "proxy.c", ADAPTER / "sim_main.c"]
    subprocess.run(flags + [str(p) for p in selected]
                   + ["-o", str(OUT / "trusted-sim"), "-lm"], check=True)
    # Defense against accidentally restoring upstream's in-process loader.
    symbols = subprocess.check_output(["nm", "-u", str(OUT / "trusted-sim")], text=True)
    if any(symbol in symbols for symbol in ("dlopen", "dlsym", "glue_", "lean_")):
        raise ValueError("trusted simulator unexpectedly links a native protocol loader")
    trusted_runner.unlink()


if __name__ == "__main__":
    main()
