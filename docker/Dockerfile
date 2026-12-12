# syntax=docker/dockerfile:1
# Tool image for tauten's gate: pinned Rust toolchain plus the cargo tools the
# gate runs. Base image pinned by digest; cargo tools pinned by version and
# installed with --locked.
FROM rust:1.98.0-slim-trixie@sha256:17d1ba895198f9934c6314ec5346a0d5115372f3243390c3d731e242f35c2f27 AS toolchain

ARG CARGO_DENY_VERSION=0.21.0
ARG CARGO_MUTANTS_VERSION=27.1.0

RUN --mount=type=cache,id=tauten-apt,target=/var/cache/apt,sharing=locked \
    apt-get update \
    && apt-get install -y --no-install-recommends git ca-certificates util-linux \
    && rm -rf /var/lib/apt/lists/*

RUN rustup component add clippy

RUN --mount=type=cache,id=tauten-tool-registry,target=/usr/local/cargo/registry \
    --mount=type=cache,id=tauten-tool-target,target=/tmp/tool-target \
    CARGO_TARGET_DIR=/tmp/tool-target cargo install --locked \
      cargo-deny@${CARGO_DENY_VERSION} cargo-mutants@${CARGO_MUTANTS_VERSION}

# The context for this target is the verified release binary, not the source
# checkout or a proof toolchain. The public image doesn't need the gate caches.
FROM toolchain AS published
LABEL org.opencontainers.image.source="https://github.com/tauten-dev/tauten"
COPY --chmod=0755 cargo-tauten /usr/local/cargo/bin/cargo-tauten
WORKDIR /workspace

# Keep the dev/gate image the default for existing `docker build docker` users.
FROM toolchain AS dev
RUN apt-get update && apt-get install -y --no-install-recommends python3 python3-yaml \
    && rm -rf /var/lib/apt/lists/*
RUN rustup component add rustfmt && rustup target add x86_64-unknown-linux-musl
ENV CARGO_TARGET_DIR=/cache/target \
    CARGO_TERM_COLOR=always \
    GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0=/work/tauten
WORKDIR /work/tauten
