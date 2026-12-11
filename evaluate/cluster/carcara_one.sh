#!/usr/bin/env bash
# Cluster entry point for the Carcara experiment: one SMT-LIB file per invocation, suitable as the
# EXECUTABLE of submit-job (the benchmark path is the last argument).
#   cluster/carcara_one.sh file.smt2
# Three timed steps, each printing a [time] line (ms) and a [result] line on stdout:
#   1. solve:   cvc5 with the solving options of lean-smt, without producing proofs;
#   2. prove:   cvc5 with all the options of lean-smt, printing the proof in the Alethe format;
#   3. carcara: Carcara checking that proof against the problem.
# Configuration through the environment (all optional):
#   CVC5          the cvc5 binary   (default: /barrett/scratch/tomaz1502/cvc5_bin/cvc5)
#   CARCARA       the Carcara binary (default: /barrett/scratch/tomaz1502/cvc5_bin/carcara)
#   RARE_FILE     the RARE rewrite rules of cvc5 for Carcara (rewrites.eo of the Carcara repository;
#                 default: /barrett/scratch/tomaz1502/cvc5_bin/rewrites.eo)
#   CARCARA_OPTS  options for `carcara check` (default: --allow-int-real-subtyping --rare-file $RARE_FILE)
#   KEEP_PROOF=1  keep the Alethe proof file (in LOGDIR) after checking it
#   LOGDIR        writable directory for the proof file (set by runexec; default: a temp dir)
set -uo pipefail
cvc5="${CVC5:-/barrett/scratch/tomaz1502/cvc5_bin/cvc5}"
carcara="${CARCARA:-/barrett/scratch/tomaz1502/cvc5_bin/carcara}"
rare_file="${RARE_FILE:-/barrett/scratch/tomaz1502/cvc5_bin/rewrites.eo}"
carcara_opts="${CARCARA_OPTS:---allow-int-real-subtyping --rare-file $rare_file}"
file="$(readlink -f "$1")"
work="${LOGDIR:-$(mktemp -d)}"
proof="$work/$(basename "$file").alethe"
echo "[file] $file"

# The options of lean-smt's `defaultSolverOptions` (Smt/Reconstruct.lean), split into those that
# affect solving and those that only concern proofs, so that step 1 solves the same way as step 2.
solve_opts=(--enum-inst --enum-inst-interleave --cegqi-midpoint --produce-models
            --nl-cov-always --nl-cov --nl-ext=none)
proof_opts=(--dag-thresh=0 --produce-proofs --proof-elim-subtypes --proof-granularity=dsl-rewrite
            --no-proof-chain-m-res --dump-proofs --proof-format-mode=alethe)

now() { date +%s%N; }
ms() { echo $(( ($(now) - $1) / 1000000 )); }
# Runs a command with stdout/stderr redirected to $2/$3 and prints its CPU time (user + system, of
# the command and its children) as `[cpu] <name>: <ms>ms`, using bash's `time` keyword.
cpu_run() {
  local name=$1 out=$2 err=$3; shift 3
  local tf="$work/$name.cputime" TIMEFORMAT='%3U %3S'
  { time "$@" > "$out" 2> "$err"; } 2> "$tf"
  local rc=$?
  read -r u s < "$tf"
  echo "[cpu] $name: $(awk -v u="$u" -v s="$s" 'BEGIN { printf "%d", (u + s) * 1000 }')ms"
  return $rc
}

# The first tasks on a machine read the binaries from the shared filesystem; read them into the
# page cache before the timed steps, so that the first step does not pay for it (as check_one.sh).
w0=$(now)
cat "$cvc5" "$carcara" "$rare_file" > /dev/null 2>&1 || true
echo "[time] warmup: $(ms "$w0")ms"

# 1. solving only
t0=$(now)
cpu_run solve "$work/solve.out" "$work/solve.err" "$cvc5" "${solve_opts[@]}" "$file"
echo "[time] solve: $(ms "$t0")ms"
res="$(head -1 "$work/solve.out")"
echo "[result] solve: ${res:-error}"

# 2. solving and printing the Alethe proof (the first line of the output is the answer)
t0=$(now)
cpu_run prove "$work/prove.out" "$work/prove.err" "$cvc5" "${solve_opts[@]}" "${proof_opts[@]}" "$file"
echo "[time] prove: $(ms "$t0")ms"
res="$(head -1 "$work/prove.out")"
echo "[result] prove: ${res:-error}"
if [[ "$res" != unsat ]]; then
  sed 's/^/[prove stderr] /' "$work/prove.err" | head -5
  echo "[result] carcara: skipped (no proof)"
  exit 1
fi
tail -n +2 "$work/prove.out" > "$proof"
rm -f "$work/prove.out"
echo "[proof] bytes: $(stat -c %s "$proof") steps: $(grep -c '(step ' "$proof")"

# 3. checking the proof with Carcara (it prints `valid`, `holey` or `invalid`)
t0=$(now)
# shellcheck disable=SC2086
cpu_run carcara "$work/carcara.out" "$work/carcara.out" "$carcara" check $carcara_opts "$proof" "$file"; rc=$?
echo "[time] carcara: $(ms "$t0")ms"
out="$(cat "$work/carcara.out")"
echo "$out" | grep -v -E '^(valid|holey|invalid)$' | sed 's/^/[carcara output] /' | head -5
echo "[result] carcara: $(echo "$out" | grep -E '^(valid|holey|invalid)$' | tail -1 || true) (exit $rc)"
[[ "${KEEP_PROOF:-0}" == 1 ]] || rm -f "$proof"
exit "$rc"
