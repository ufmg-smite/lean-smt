#!/usr/bin/env bash
# Pack everything needed to run the checker on a machine without elan/lake: the Lean toolchain
# of this project, the compiled libraries of the project and its dependencies (the .olean files),
# the cvc5 plugin, Checker.lean, and the scripts (scripts/ and cluster/). No benchmarks: the
# problems are expected to be on the remote machine already.
#   scripts/pack_remote.sh [output.tar.gz]
# Build first (lake build Smt.Real Checker), so the packed libraries match the sources.
# On the remote machine: see cluster/README.md.
set -euo pipefail
cd "$(dirname "$0")/.."
out="$(realpath "${1:-checker.tar.gz}")"
# the toolchain this project uses (elan resolves it from lean-toolchain); not elan's launcher
toolchain="$(lean --print-prefix)"
[[ -x "$toolchain/bin/lean" ]] || { echo "no toolchain found at $toolchain" >&2; exit 1; }
# stage next to the output, not in /tmp (which can be a small in-memory filesystem)
stage="$(mktemp -d "$(dirname "$out")/.pack_remote.XXXXXX")"
trap 'rm -rf "$stage"' EXIT
mkdir -p "$stage/checker"
cp -a "$toolchain" "$stage/checker/toolchain"
# compiled libraries: only lib/lean (oleans) of each package and of the project
for d in .lake/build/lib/lean .lake/packages/*/.lake/build/lib/lean; do
  mkdir -p "$stage/checker/$d"
  cp -a "$d/." "$stage/checker/$d/"
done
# cvc5 plugin
so="$(find .lake/packages/cvc5/.lake -name 'libcvc5_cvc5.so' | head -1)"
[[ -n "$so" ]] || { echo "cvc5 plugin not found; run lake build first" >&2; exit 1; }
mkdir -p "$stage/checker/$(dirname "$so")"
cp -a "$so" "$stage/checker/$so"
cp -a Checker.lean scripts cluster "$stage/checker/"
tar -C "$stage" -czf "$out" checker
echo "wrote $out ($(du -sh "$out" | cut -f1)); toolchain: $toolchain"
