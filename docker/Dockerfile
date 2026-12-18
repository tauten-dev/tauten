# syntax=docker/dockerfile:1
# Generated from tools.lock.toml by scripts/test_tools_lock.py --write-args
# BEGIN pins
ARG UBUNTU_VERSION=24.04
ARG UBUNTU_URL=ubuntu:24.04
ARG UBUNTU_SHA256=224a1869083a311ef3f13648a154ba79832fbef6364d31493642ca03082da254
ARG PROOFS_TOOLCHAIN_VERSION=lean-4.35.0-aeneas-c5eb4a2-charon-8cae8fd
ARG PROOFS_TOOLCHAIN_URL=ghcr.io/tauten-dev/proofs-toolchain:lean-4.35.0-aeneas-c5eb4a2-charon-8cae8fd
ARG PROOFS_TOOLCHAIN_SHA256=5c1fd168f399e028db85e4a76c8e742abc7bdf93207e5270e54b36636b40a2d8
ARG CHARON_NIGHTLY_VERSION=nightly-2026-09-17
ARG CHARON_NIGHTLY_URL=https://static.rust-lang.org/dist/2026-09-17/channel-rust-nightly.toml
ARG CHARON_NIGHTLY_SHA256=9cec46bc6224bd0ff346b0a01a951ba07f9ccb806f89842b897a5a182d0aaccd
ARG CHARON_VERSION=8cae8fd1905946de61147a65ecdd7122cc6b491b
ARG CHARON_URL=https://codeload.github.com/AeneasVerif/charon/tar.gz/8cae8fd1905946de61147a65ecdd7122cc6b491b
ARG CHARON_SHA256=81913f7cbfe86d24002f395ed04fa895443ecef225d35861e3c0085facaac23a
ARG ELAN_VERSION=4.2.4
ARG ELAN_URL=https://github.com/leanprover/elan/releases/download/v4.2.4/elan-x86_64-unknown-linux-gnu.tar.gz
ARG ELAN_SHA256=42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63
ARG LEAN_VERSION=4.35.0
ARG LEAN_URL=https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst
ARG LEAN_SHA256=7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d
ARG AENEAS_VERSION=nightly-2026.11.07-c5eb4a2
ARG AENEAS_URL=https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.11.07-c5eb4a2/aeneas-linux-x86_64.tar.gz
ARG AENEAS_SHA256=14fbaed4ce8624cf3d668f887d6ebb237a59cc37d7498c792d9f3f97332cbb25
ARG MATHLIB_VERSION=56a005855ea17e0b0958f73ec801ae140b0a1679
ARG MATHLIB_URL=https://codeload.github.com/leanprover-community/mathlib4/tar.gz/56a005855ea17e0b0958f73ec801ae140b0a1679
ARG MATHLIB_SHA256=0b7e30024f363b0a29af119780d720430aa625bad56897faff91a9fcb9e0bdec
ARG RUST_IMAGE_VERSION=1.98.0-slim-trixie
ARG RUST_IMAGE_URL=rust:1.98.0-slim-trixie
ARG RUST_IMAGE_SHA256=17d1ba895198f9934c6314ec5346a0d5115372f3243390c3d731e242f35c2f27
ARG RUSTUP_VERSION=1.29.2
ARG RUSTUP_URL=https://static.rust-lang.org/rustup/archive/1.29.2/x86_64-unknown-linux-gnu/rustup-init
ARG RUSTUP_SHA256=5be191e8c70a5007074254cb74d78dbfdd25cd5a61c27de7b8e5410122ec24f4
ARG RUST_VERSION=1.98.0
ARG RUST_URL=https://static.rust-lang.org/dist/channel-rust-1.98.0.toml
ARG RUST_SHA256=3f7d139b73bbbd0004ef6e58b430831c68cdad2b1f64ee2eb35d54c09199489a
ARG CARGO_DENY_VERSION=0.21.0
ARG CARGO_DENY_URL=https://static.crates.io/crates/cargo-deny/cargo-deny-0.21.0.crate
ARG CARGO_DENY_SHA256=1f157ad008ab03dc465a9c255fa4caff59f3d7f86f005cb34f401142d1b269b5
ARG CARGO_MUTANTS_VERSION=27.1.0
ARG CARGO_MUTANTS_URL=https://static.crates.io/crates/cargo-mutants/cargo-mutants-27.1.0.crate
ARG CARGO_MUTANTS_SHA256=07072e7bcdeb425d5e5fdbfd9f15a2c749e23cb2edf5ef40aee5876760ae1cf9
ARG KANI_VERSION=0.68.0
ARG KANI_URL=https://github.com/model-checking/kani/releases/download/kani-0.68.0/kani-0.68.0-x86_64-unknown-linux-gnu.tar.gz
ARG KANI_SHA256=32e2b484d73ede0bbf64a2cf0879c4259422497d8aec4ee67d448de9ae7843d3
ARG KANI_CBMC=6.11.0
ARG KANI_KISSAT=4.0.1
ARG KANI_NIGHTLY_VERSION=nightly-2026-08-21
ARG KANI_NIGHTLY_URL=https://static.rust-lang.org/dist/2026-08-21/channel-rust-nightly.toml
ARG KANI_NIGHTLY_SHA256=3c30cc655a7549d0b30015cd032f949e8723da5ad039f672d04520bbaea4e76d
ARG JAVA_VERSION=21.0.13.1+2
ARG JAVA_URL=https://github.com/adoptium/temurin21-binaries/releases/download/jdk-21.0.13.1%2B2/OpenJDK21U-jre_x64_linux_hotspot_21.0.13.1_2.tar.gz
ARG JAVA_SHA256=18f44fab9065217f3ba61d0eef8a7b5f3c3713aa7293001b0d4ac10ede3850f0
ARG TLC_VERSION=1.7.4
ARG TLC_URL=https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar
ARG TLC_SHA256=936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88
# END pins

# Verify each top-level .crate before unpacking it. Cargo checks transitive
# downloads against the Cargo.lock shipped in that archive. Keep the small
# download independently buildable for the negative control in CI.
FROM scratch AS deny-source
ARG CARGO_DENY_URL
ARG CARGO_DENY_SHA256
ADD --checksum=sha256:${CARGO_DENY_SHA256} ${CARGO_DENY_URL} /cargo-deny.crate

FROM deny-source AS cargo-sources
ARG CARGO_MUTANTS_URL
ARG CARGO_MUTANTS_SHA256
ADD --checksum=sha256:${CARGO_MUTANTS_SHA256} ${CARGO_MUTANTS_URL} /cargo-mutants.crate

FROM ${RUST_IMAGE_URL}@sha256:${RUST_IMAGE_SHA256} AS toolchain
ARG CARGO_DENY_VERSION
ARG CARGO_MUTANTS_VERSION
ARG RUST_VERSION

RUN --mount=type=cache,id=tauten-apt,target=/var/cache/apt,sharing=locked \
    apt-get update \
    && apt-get install -y --no-install-recommends git ca-certificates util-linux \
    && rm -rf /var/lib/apt/lists/*

# rustup checks component downloads against the installed distribution
# manifest in the digest-pinned Rust base. APT uses signed distro metadata.
RUN rustc --version | grep -F "rustc ${RUST_VERSION} " && rustup component add clippy

RUN --mount=from=cargo-sources,target=/archives \
    --mount=type=cache,id=tauten-tool-registry,target=/usr/local/cargo/registry \
    --mount=type=cache,id=tauten-tool-target,target=/tmp/tool-target \
    cd /tmp && export CARGO_TARGET_DIR=/tmp/tool-target \
    && tar xzf /archives/cargo-deny.crate \
    && cargo install --locked --path "cargo-deny-${CARGO_DENY_VERSION}" \
    && tar xzf /archives/cargo-mutants.crate \
    && cargo install --locked --path "cargo-mutants-${CARGO_MUTANTS_VERSION}" \
    && rm -rf "cargo-deny-${CARGO_DENY_VERSION}" "cargo-mutants-${CARGO_MUTANTS_VERSION}"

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
