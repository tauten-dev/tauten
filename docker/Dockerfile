# Slim, focused tauten 2.0 container images (#220).
#
# Replaces the legacy 18 GB Kani+TLC+multi-toolchain monolith with two focused
# targets:
#   - `tauten-lean`: Lean 4.35.0 + Aeneas + Charon + pinned nightly-2026-09-17
#     with `cargo-tauten` and `tauten-driver` preinstalled (~6 GB vs. 18 GB).
#   - `cli`: minimal Ubuntu runtime carrying `cargo-tauten` + `tauten-driver`
#     for CI jobs that do not need Lean/Charon/Aeneas.

ARG PROOFS_TOOLCHAIN_URL=ghcr.io/tauten-dev/proofs-toolchain:lean-4.35.0-aeneas-c5eb4a2-charon-8cae8fd
ARG PROOFS_TOOLCHAIN_SHA256=5c1fd168f399e028db85e4a76c8e742abc7bdf93207e5270e54b36636b40a2d8

FROM ${PROOFS_TOOLCHAIN_URL}@sha256:${PROOFS_TOOLCHAIN_SHA256} AS builder
WORKDIR /src
COPY Cargo.toml Cargo.lock rust-toolchain.toml ./
COPY crates ./crates
RUN cargo +nightly-2026-09-17 build --release -p tauten-driver --bins

FROM ${PROOFS_TOOLCHAIN_URL}@sha256:${PROOFS_TOOLCHAIN_SHA256} AS tauten-lean
LABEL org.opencontainers.image.source="https://github.com/tauten-dev/tauten"
LABEL org.opencontainers.image.title="tauten-lean"
COPY --from=builder /src/target/release/cargo-tauten /usr/local/bin/cargo-tauten
COPY --from=builder /src/target/release/tauten-v2 /usr/local/bin/tauten-v2
COPY --from=builder /src/target/release/tauten-driver /usr/local/bin/tauten-driver
WORKDIR /workspace

FROM ubuntu:24.04 AS cli
LABEL org.opencontainers.image.source="https://github.com/tauten-dev/tauten"
LABEL org.opencontainers.image.title="tauten-cli"
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates git && rm -rf /var/lib/apt/lists/*
COPY --from=builder /src/target/release/cargo-tauten /usr/local/bin/cargo-tauten
COPY --from=builder /src/target/release/tauten-v2 /usr/local/bin/tauten-v2
COPY --from=builder /src/target/release/tauten-driver /usr/local/bin/tauten-driver
WORKDIR /workspace
