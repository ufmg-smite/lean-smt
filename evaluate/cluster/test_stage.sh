#!/usr/bin/env bash
# Tests running the checker from a node-local copy of the Lean runtime (in /tmp) instead of the
# shared filesystem. Run it by hand on a compute node (e.g. inside `srun -p quad --pty bash`):
#   cluster/test_stage.sh file.smt2
# It reports:
#   1. where /tmp lives (tmpfs = RAM, or a local disk), its free space, and the node's memory;
#   2. the size of what has to be copied;
#   3. a run from the shared filesystem (as check_one.sh does now);
#   4. the copy to /tmp: its time, its size, and whether it is charged to this job's memory
#      (only when the cgroup's memory files are readable);
#   5. two runs from the copy (the second one shows the time once the copy is cached);
# and removes the copy at the end. For each run: the checker's [time]/[cpu] lines and the wall /
# CPU time of the whole Lean process (including its startup and the loading of Mathlib).
# Configuration through the environment (all optional):
#   CHECKER_ROOT  the unpacked checker directory (default: the parent of this script's directory)
#   LEAN_HOME     the Lean toolchain (default: $CHECKER_ROOT/toolchain)
#   STAGE_DIR     where to copy (default: a new directory under ${TMPDIR:-/tmp})
#   FULL_COPY=1   copy the library directories entirely instead of only the files Lean loads
#                 (*.olean*, *.ir, *.so)
set -uo pipefail
here="$(cd "$(dirname "$(readlink -f "${BASH_SOURCE[0]}")")" && pwd)"
root="${CHECKER_ROOT:-$(dirname "$here")}"
lean_home="${LEAN_HOME:-$root/toolchain}"
file="$(readlink -f "$1")"
so="$(find "$root/.lake/packages/cvc5/.lake" -name 'libcvc5_cvc5.so' | head -1)"
libs=("$root/.lake/build/lib/lean")
for d in "$root"/.lake/packages/*/.lake/build/lib/lean; do libs+=("$d"); done
libs+=("$lean_home/lib/lean")
now() { date +%s%N; }
ms() { echo $(( ($(now) - $1) / 1000000 )); }
section() { echo; echo "=== $*"; }

section "1. node and /tmp"
echo "host: $(hostname)"
echo "cpu: $(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | head -1)"
base="${TMPDIR:-/tmp}"
findmnt -T "$base" -o TARGET,SOURCE,FSTYPE,SIZE,AVAIL,OPTIONS 2>/dev/null || df -hT "$base"
df -h "$base" | tail -1
free -g | head -2
cg="/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup 2>/dev/null)"
mem_now() { cat "$cg/memory.current" 2>/dev/null; }
mem_stat() { awk -v k="$1" '$1 == k { print $2 }' "$cg/memory.stat" 2>/dev/null; }
if [[ -n "$(mem_now)" ]]; then
  echo "cgroup: $cg (memory.max: $(cat "$cg/memory.max" 2>/dev/null))"
else
  echo "cgroup memory files not readable: the memory accounting of the copy cannot be checked here"
fi

section "2. size of what has to be copied"
filter=(\( -name '*.olean*' -o -name '*.ir' -o -name '*.so' \))
[[ "${FULL_COPY:-0}" == 1 ]] && filter=()
du -shc "${libs[@]}" 2>/dev/null | tail -1 | sed 's/total/all files of the library directories/'
bytes=$(find "${libs[@]}" -type f "${filter[@]}" -printf '%s\n' 2>/dev/null | awk '{ s += $1 } END { print s }')
echo "files to copy: $(( bytes / 1024 / 1024 )) MB, plus lean ($(du -h "$lean_home/bin/lean" | cut -f1)) and the plugin ($(du -h "$so" | cut -f1))"

# Runs the checker with the given lean binary, library path and plugin; prints its lines and the
# wall / CPU time of the whole process.
run() {
  local label=$1 lean=$2 lpath=$3 plugin=$4
  local work; work="$(mktemp -d)"
  printf 'import Checker\nrun_cmd Checker.check "%s"\n' "$file" > "$work/driver.lean"
  local tf="$work/time" TIMEFORMAT='%3R %3U %3S'
  { time LEAN_PATH="$lpath" "$lean" -j 1 --plugin="$plugin" "$work/driver.lean" > "$work/out" 2>&1; } 2> "$tf"
  local r u s; read -r r u s < "$tf"
  echo "--- $label"
  grep -E '^\[(time|cpu|result)\]' "$work/out" || { echo "no checker output:"; head -20 "$work/out"; }
  awk -v r="$r" -v u="$u" -v s="$s" 'BEGIN { printf "lean process: wall %.2fs, cpu %.2fs (user %.2fs, sys %.2fs)\n", r, u + s, u, s }'
  rm -rf "$work"
}
join_path() { local IFS=:; echo "$*"; }

section "3. run from the shared filesystem"
run "from $root" "$lean_home/bin/lean" "$(join_path "${libs[@]}")" "$so"

section "4. copy to node-local storage"
stage="${STAGE_DIR:-$(mktemp -d "$base/stage_test.XXXXXX")}"
trap 'rm -rf "$stage"' EXIT
m0=$(mem_now); f0=$(mem_stat file); s0=$(mem_stat shmem)
t0=$(now)
ok=true
# the toolchain keeps its layout: lean finds its shared libraries in ../lib/lean
mkdir -p "$stage/toolchain/bin" && cp "$lean_home/bin/lean" "$stage/toolchain/bin/" || ok=false
cp "$so" "$stage/" || ok=false
staged=()
i=0
for d in "${libs[@]}"; do
  if [[ "$d" == "$lean_home/lib/lean" ]]; then dst="$stage/toolchain/lib/lean"; else dst="$stage/lib$i"; fi
  mkdir -p "$dst"
  # plain copies (no -a or -p): preserving permissions also copies NFS ACLs, which /tmp may reject
  (cd "$d" && find . -type f "${filter[@]}" -print0 | xargs -0 -r cp --parents -t "$dst") || ok=false
  staged+=("$dst"); i=$((i + 1))
done
echo "copy: $(ms "$t0")ms, $(du -sh "$stage" | cut -f1), $($ok && echo ok || echo FAILED)"
if [[ -n "$m0" ]]; then
  m1=$(mem_now); f1=$(mem_stat file); s1=$(mem_stat shmem)
  echo "job memory: $(( m0 / 1048576 )) MB -> $(( m1 / 1048576 )) MB" \
       "(file cache +$(( (f1 - f0) / 1048576 )) MB, shmem/tmpfs +$(( (s1 - s0) / 1048576 )) MB)"
  echo "  a large shmem increase means the copy itself counts against the job's memory limit;"
  echo "  file cache is reclaimable and is not a problem"
fi

if $ok; then
  section "5. runs from the copy"
  run "from $stage (first)" "$stage/toolchain/bin/lean" "$(join_path "${staged[@]}")" "$stage/$(basename "$so")"
  run "from $stage (second)" "$stage/toolchain/bin/lean" "$(join_path "${staged[@]}")" "$stage/$(basename "$so")"
else
  echo "the copy failed; not running from it (try FULL_COPY=1 or another STAGE_DIR)"
fi
