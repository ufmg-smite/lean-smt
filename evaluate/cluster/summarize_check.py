#!/usr/bin/env python3
"""Summarize checker runs from the results files of submit-job (JSONL, gzipped or not).

  cluster/summarize_check.py RUN.json                       one run
  cluster/summarize_check.py --fine F.json --coarse C.json  both runs, plus a paired comparison
  options: --csv OUT.csv   also write one line per task (and per run: OUT.fine.csv / OUT.coarse.csv)
           --coverings-only  keep only the problems whose proof uses the coverings rules in at least one of
                             the given runs (from the checker's [rule] lines); the others are refuted by
                             linear reasoning or rewriting before the coverings solver runs

Per run: outcome counts, the error messages, timing distributions of the accepted problems
(solve / reconstruct / kernel from the checker's [time] lines; cputime / walltime / memory from
runexec), and the overhead outside the checker's own timers (import loading, waiting).

Outcomes:
  ok, trusted steps           the checker's [result]
  error: <message>            the checker's [result] error, with the first error line of the log
  sat / unknown / solver error
  timeout (cpu)               runexec killed it and it had used >= WAIT_RATIO of its wall time as CPU
  timeout (waiting)           killed on wall time while mostly NOT using the CPU (e.g. waiting on the
                              filesystem): says nothing about the checker; rerun these
  memout                      runexec memory limit
  failed                      no result line and no termination reason
"""
import argparse, collections, csv, os, re, statistics as st, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collect import records, run_value, termination  # noqa: E402

WAIT_RATIO = 0.5  # cpu/wall below this on a timeout: the task was mostly waiting
STALL_LIMIT = 5   # seconds of I/O stall above which the timings of an accepted task are suspect
# proof rules of the univariate coverings proofs: the fine-grained ones and the coarse one
COVERINGS_RULES = {"COVER", "SGN_INV_INTRO", "SGN_INV_ELIM", "IS_ROOT_INTRO", "RAN_EVAL", "ARITH_COVERINGS_UNIV"}

def num(x):
    try:
        return float(x.rstrip("sB"))
    except (ValueError, AttributeError):
        return None

def parse(path):
    rows = {}
    for r in records([path]):
        if r.get("type") != "task":
            continue
        log, run = r.get("output_log") or "", r.get("run_log") or ""
        f = r.get("job_args", "")
        t = {k: (int(m.group(1)) if (m := re.search(rf"^\[time\] {k}: (\d+)", log, re.M)) else None)
             for k in ("solve", "reconstruct", "kernel", "total")}
        # CPU times of the same phases, printed by checkers that read /proc/self/stat
        tcpu = {k: (int(m.group(1)) if (m := re.search(rf"^\[cpu\] {k}: (\d+)", log, re.M)) else None)
               for k in ("solve", "reconstruct", "kernel", "total")}
        cpu, wall = num(run_value(run, "cputime")), num(run_value(run, "walltime"))
        mem = num(run_value(run, "memory"))
        term = termination(run)
        m = re.search(r"^\[result\] (.*)$", log, re.M)
        res = m.group(1).strip() if m else None
        if term in ("cputime", "walltime"):
            outcome = "timeout (cpu)" if cpu and wall and cpu >= WAIT_RATIO * wall else "timeout (waiting)"
        elif term == "memory":
            outcome = "memout"
        elif res is None:
            outcome = "failed"
        elif res.startswith("error"):
            errs = [l for l in log.splitlines() if "error" in l and not l.startswith("[result]")]
            msg = errs[0].split("error:", 1)[-1].strip() if errs else res
            outcome = "error: " + msg[:120]
        else:
            outcome = res
        wm = re.search(r"^\[time\] warmup: (\d+)", log, re.M)
        cr = re.search(r"^\[time\] discarded-cold-run: (\d+)", log, re.M)
        rs = re.search(r"^\[time\] io_stall: (\d+)", log, re.M)
        host = re.search(r"^c host:\s*(\S+)", run, re.M)
        rows[f] = dict(file=f, outcome=outcome, **{f"{k}_ms": v for k, v in t.items()},
                       **{f"cpu_{k}_ms": v for k, v in tcpu.items()},
                       cputime_s=cpu, walltime_s=wall, memory_mb=(mem / 2**20 if mem else None),
                       io_stall_s=num(run_value(run, "pressure-io-some")),
                       warmup_ms=(int(wm.group(1)) if wm else None),
                       cold_rerun_ms=(int(cr.group(1)) if cr else None),
                       run_io_stall_ms=(int(rs.group(1)) if rs else None),
                       rules=set(re.findall(r"^\[rule\] (\S+):", log, re.M)),
                       host=(host.group(1).split(".")[0] if host else ""),
                       termination=term)
    return rows

def coverings_only(runs):
    """Restricts every run to the problems whose proof uses the coverings rules in some run (a run
    where a problem failed, e.g. a memout, prints no rules, so the other runs decide)."""
    keep = {f for rows in runs.values() for f, r in rows.items() if r["rules"] & COVERINGS_RULES}
    for name, rows in runs.items():
        n = len(rows)
        runs[name] = {f: r for f, r in rows.items() if f in keep}
        print(f"({name}: kept {len(runs[name])} of {n} tasks, those whose proof uses the coverings rules)")
    return runs

def suspect(r):
    """Whether the I/O stall of the reported run is known to exceed STALL_LIMIT: from the wrapper's
    per-run measurement when present, else from runexec's whole-task value without a warm-up."""
    if r["run_io_stall_ms"] is not None:
        return r["run_io_stall_ms"] / 1000 > STALL_LIMIT
    return (r["io_stall_s"] or 0) > STALL_LIMIT and r["warmup_ms"] is None

def dist(xs):
    xs = sorted(x for x in xs if x is not None)
    if not xs:
        return "n/a"
    q = lambda p: xs[min(len(xs) - 1, int(p * len(xs)))]
    return f"median {st.median(xs):9.2f}  p90 {q(.9):9.2f}  max {xs[-1]:9.2f}  total {sum(xs):11.1f}"

def report(name, rows):
    print(f"=== {name}: {len(rows)} tasks")
    kinds = collections.Counter(("error" if r["outcome"].startswith("error") else r["outcome"]) for r in rows.values())
    for k, n in kinds.most_common():
        print(f"  {n:6d}  {k}")
    errs = collections.Counter(r["outcome"] for r in rows.values() if r["outcome"].startswith("error"))
    for e, n in errs.most_common(8):
        print(f"          {n:4d} x {e[7:]}")
    ok = [r for r in rows.values() if r["outcome"] == "ok"]
    if ok:
        print(f"  accepted ({len(ok)}), seconds:")
        for k in ("solve", "reconstruct", "kernel"):
            print(f"    {k:12s} {dist([r[k + '_ms'] / 1000 for r in ok if r[k + '_ms'] is not None])}")
        print(f"    {'cputime':12s} {dist([r['cputime_s'] for r in ok])}")
        phases = ("cpu_solve_ms", "cpu_reconstruct_ms", "cpu_kernel_ms")
        inner = [sum(r[k] for k in phases) / 1000 for r in ok if all(r[k] is not None for k in phases)]
        if inner:
            print(f"    {'cpu checker':12s} {dist(inner)}   (solve + reconstruct + kernel, without Lean's startup)")
        total = [r["cpu_total_ms"] / 1000 for r in ok if r["cpu_total_ms"] is not None]
        if total:
            print(f"    {'cpu lean':12s} {dist(total)}   (whole Lean process, with startup and imports)")
        print(f"    {'walltime':12s} {dist([r['walltime_s'] for r in ok])}")
        own = [(r["solve_ms"] or 0) / 1000 + (r["reconstruct_ms"] or 0) / 1000 + (r["kernel_ms"] or 0) / 1000 for r in ok]
        over = [r["cputime_s"] - o for r, o in zip(ok, own) if r["cputime_s"] is not None]
        wait = [r["walltime_s"] - r["cputime_s"] for r in ok if r["walltime_s"] and r["cputime_s"]]
        print(f"    {'cpu outside':12s} {dist(over)}   (imports, startup)")
        print(f"    {'waiting':12s} {dist(wait)}   (wall - cpu)")
        print(f"    {'memory MB':12s} {dist([r['memory_mb'] for r in ok])}")
        print(f"    {'I/O stall':12s} {dist([r['io_stall_s'] for r in ok])}   (runexec pressure-io-some)")
        warmed = [r for r in ok if r["warmup_ms"] is not None]
        if warmed:
            print(f"    {'warm-up':12s} {dist([r['warmup_ms'] / 1000 for r in warmed])}   (files read before Lean starts)")
        rerun = [r for r in ok if r["cold_rerun_ms"] is not None]
        if rerun:
            print(f"    cold machine: {len(rerun)} accepted tasks ran the checker once before the reported run;"
                  f" discarded run {dist([r['cold_rerun_ms'] / 1000 for r in rerun])}")
        measured = [r for r in ok if r["run_io_stall_ms"] is not None]
        if measured:
            print(f"    {'run I/O stall':12s} {dist([r['run_io_stall_ms'] / 1000 for r in measured])}   (reported run only)")
        stalled = [r for r in ok if suspect(r)]
        if stalled:
            print(f"  WARNING: {len(stalled)} accepted tasks were stalled on I/O for more than {STALL_LIMIT}s during the"
                  f" reported run: their solve/reconstruct/kernel times include that waiting")
    tw = [r for r in rows.values() if r["outcome"] == "timeout (waiting)"]
    if tw:
        print(f"  timeouts while waiting: {len(tw)}, their CPU time: {dist([r['cputime_s'] for r in tw])}")

def compare(fine, coarse):
    both = sorted(set(fine) & set(coarse))
    print(f"=== paired: {len(both)} problems in both runs")
    tab = collections.Counter((fine[f]["outcome"].split(":")[0], coarse[f]["outcome"].split(":")[0]) for f in both)
    for (a, b), n in tab.most_common(12):
        print(f"  {n:6d}  fine {a:18s} coarse {b}")
    ok = [f for f in both if fine[f]["outcome"] == coarse[f]["outcome"] == "ok"]
    if not ok:
        return
    print(f"  accepted by both: {len(ok)}")
    for k in ("reconstruct", "kernel"):
        fv = [fine[f][k + "_ms"] for f in ok]; cv = [coarse[f][k + "_ms"] for f in ok]
        rat = sorted(c / a for a, c in zip(fv, cv) if a)
        slower = sum(c > a for a, c in zip(fv, cv))
        print(f"    {k:12s} total fine {sum(fv)/1000:9.1f}s coarse {sum(cv)/1000:9.1f}s (x{sum(cv)/max(1,sum(fv)):.2f});"
              f" coarse/fine median {st.median(rat):.2f} p90 {rat[int(.9*len(rat))]:.2f} max {rat[-1]:.2f};"
              f" coarse slower on {slower}/{len(ok)}")

def write_csv(path, rows):
    cols = ["file", "outcome", "solve_ms", "reconstruct_ms", "kernel_ms", "cputime_s", "walltime_s", "memory_mb",
            "io_stall_s", "warmup_ms", "cold_rerun_ms", "run_io_stall_ms", "host", "termination"]
    with open(path, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        for r in sorted(rows.values(), key=lambda r: r["file"]):
            w.writerow(r)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("run", nargs="?")
    ap.add_argument("--fine"); ap.add_argument("--coarse"); ap.add_argument("--csv")
    ap.add_argument("--coverings-only", action="store_true")
    a = ap.parse_args()
    runs = {}
    if a.run: runs["run"] = parse(a.run)
    if a.fine: runs["fine"] = parse(a.fine)
    if a.coarse: runs["coarse"] = parse(a.coarse)
    if not runs:
        ap.error("give a results file, or --fine and/or --coarse")
    if a.coverings_only:
        runs = coverings_only(runs)
    for name, rows in runs.items():
        report(name, rows)
        if a.csv:
            write_csv(a.csv if len(runs) == 1 else a.csv.replace(".csv", f".{name}.csv"), rows)
    if "fine" in runs and "coarse" in runs:
        compare(runs["fine"], runs["coarse"])

if __name__ == "__main__":
    main()
