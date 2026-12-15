#!/bin/sh
set -eu
cp -R /opt/build-source/. /work/
find /work -mindepth 1 -exec chmod u+w {} +
rm -rf /work/src/point_add
cp -R /candidate /work/src/point_add
cp -R /opt/cargo /work/cargo-home
chmod -R u+w /work/cargo-home
export CARGO_NET_OFFLINE=true CARGO_HOME=/work/cargo-home RUSTUP_TOOLCHAIN=1.93.0
cargo build --release --locked --offline --bin build_circuit
./target/release/build_circuit
mv /work/ops.bin /work/submission
