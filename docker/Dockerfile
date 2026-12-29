# syntax=docker/dockerfile:1
# Slim, focused tauten 2.x container images (#220, #223, #238).
#
# Two focused, self-contained targets with BuildKit cache mounts:
#   - `tauten-lean`: Lean 4.35.0 + Aeneas + Charon + pinned nightly-2026-09-17
#     with `cargo-tauten`, `tauten-v2`, `tauten-driver`, and prebuilt
#     `/opt/tauten-machine` installed.
#   - `tauten-cli`: lighter digest-pinned Ubuntu 24.04 image carrying
#     `cargo-tauten`, `tauten-driver`, and only the pinned nightly-2026-09-17
#     sysroot needed to run MIR/HIR analysis without Lean/Mathlib/Aeneas.

ARG PROOFS_TOOLCHAIN_URL=ghcr.io/tauten-dev/proofs-toolchain:lean-4.35.0-aeneas-c5eb4a2-charon-8cae8fd
ARG PROOFS_TOOLCHAIN_SHA256=5c1fd168f399e028db85e4a76c8e742abc7bdf93207e5270e54b36636b40a2d8
ARG UBUNTU_BASE=ubuntu:24.04@sha256:2cdbdced2e493da98397988c0b9d4da21e8d4e4294a9bda51ee17d2df95e246a

FROM ${PROOFS_TOOLCHAIN_URL}@sha256:${PROOFS_TOOLCHAIN_SHA256} AS builder
WORKDIR /src
COPY Cargo.toml Cargo.lock rust-toolchain.toml ./
COPY crates ./crates
RUN --mount=type=cache,id=tauten-cargo-registry,target=/opt/cargo/registry \
    --mount=type=cache,id=tauten-cargo-git,target=/opt/cargo/git \
    --mount=type=cache,id=tauten-target-release,target=/src/target \
    cargo +nightly-2026-09-17 build --release -p tauten-driver --bins && \
    mkdir -p /out && \
    cp /src/target/release/cargo-tauten /src/target/release/tauten-v2 /src/target/release/tauten-driver /out/

FROM ${PROOFS_TOOLCHAIN_URL}@sha256:${PROOFS_TOOLCHAIN_SHA256} AS tauten-lean
LABEL org.opencontainers.image.source="https://github.com/tauten-dev/tauten"
LABEL org.opencontainers.image.title="tauten-lean"
COPY --from=builder /out/cargo-tauten /usr/local/bin/cargo-tauten
COPY --from=builder /out/tauten-v2 /usr/local/bin/tauten-v2
COPY --from=builder /out/tauten-driver /usr/local/bin/tauten-driver
COPY lean/tauten-machine /opt/tauten-machine
RUN --mount=type=cache,id=tauten-machine-lake,target=/cache/tauten-machine-lake \
    cd /opt/tauten-machine && \
    if [ -d /cache/tauten-machine-lake/build ]; then \
        mkdir -p .lake && cp -a /cache/tauten-machine-lake/build .lake/build; \
    fi && \
    lake build && \
    rm -rf /cache/tauten-machine-lake/build && cp -a .lake/build /cache/tauten-machine-lake/build && \
    mkdir -p /opt/tauten/lean && \
    ln -s /opt/tauten-machine /opt/tauten/lean/tauten-machine
WORKDIR /workspace

FROM ${UBUNTU_BASE} AS tauten-cli
LABEL org.opencontainers.image.source="https://github.com/tauten-dev/tauten"
LABEL org.opencontainers.image.title="tauten-cli"
RUN --mount=type=cache,id=tauten-apt-cache,target=/var/cache/apt,sharing=locked \
    --mount=type=cache,id=tauten-apt-lib,target=/var/lib/apt,sharing=locked \
    rm -f /etc/apt/apt.conf.d/docker-clean && \
    apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    build-essential ca-certificates git pkg-config
COPY --from=builder /opt/rustup/toolchains/nightly-2026-09-17-x86_64-unknown-linux-gnu /opt/rustup/toolchains/nightly-2026-09-17-x86_64-unknown-linux-gnu
COPY --from=builder /out/cargo-tauten /usr/local/bin/cargo-tauten
COPY --from=builder /out/tauten-v2 /usr/local/bin/tauten-v2
COPY --from=builder /out/tauten-driver /usr/local/bin/tauten-driver
ENV PATH="/opt/rustup/toolchains/nightly-2026-09-17-x86_64-unknown-linux-gnu/bin:/usr/local/bin:/usr/bin:/bin" \
    RUSTUP_TOOLCHAIN=nightly-2026-09-17
WORKDIR /workspace
