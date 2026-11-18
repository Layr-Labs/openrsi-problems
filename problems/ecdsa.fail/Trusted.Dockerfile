FROM rust:1.93.0-bookworm@sha256:d0a4aa3ca2e1088ac0c81690914a0d810f2eee188197034edf366ed010a2b382
ENV CARGO_HOME=/opt/cargo RUSTUP_TOOLCHAIN=1.93.0
COPY evaluator/ /opt/evaluator/
WORKDIR /opt/evaluator
# Only the approved source and a harmless point_add stub are present while
# compiling the trusted scorer. User code is never linked into this binary.
RUN cargo fetch --locked && cargo build --release --locked --bin eval_circuit \
    && mkdir -p /opt/trusted \
    && cp target/release/eval_circuit /opt/trusted/eval_circuit \
    && rm -rf target \
    && chmod -R a+rX /opt/cargo /opt/evaluator /opt/trusted
WORKDIR /workspace
