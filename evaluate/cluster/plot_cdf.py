#!/usr/bin/env python3
"""Problems solved over time (a CDF of per-problem times, log x), one line per configuration.

  cluster/plot_cdf.py --carcara CAR.json --fine F.json --native N.json --coarse C.json --out PREFIX
                      [--coarse-native CN.json] [--all-problems] [--cpu [--carcara-wall]]

Configurations, from the runs given:
  cvc5                    Carcara run, step `solve`  (cvc5 without proofs)
  cvc5 + proof            Carcara run, step `prove`  (cvc5 printing the Alethe proof)
  cvc5 + proof + Carcara  Carcara run, `prove` + `carcara`
  lean-smt (fine), lean-smt (fine, native), lean-smt (coarse), lean-smt (coarse, native)
                          the checker runs: cvc5 inside Lean + reconstruction + kernel
The cvc5 steps of the Carcara run are separate processes (their times include starting cvc5);
the checker runs exclude Lean's startup and imports. A problem counts as solved by a
configuration if every step succeeded; memouts and errors never count.
By default only the problems whose proof uses the coverings rules are plotted (see
summarize_check.py); --all-problems plots every problem. With --cpu, --carcara-wall keeps the
wall-clock times of the Carcara run (for runs made before it printed [cpu] lines). Writes
PREFIX.pdf and PREFIX.png.
"""
import argparse, os, re, sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collect import records  # noqa: E402
from summarize_check import COVERINGS_RULES, parse  # noqa: E402

# reference categorical palette (dataviz skill), slots 1-6 in fixed order; chart chrome
SERIES = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300", "#7d5cc6"]
# one hollow marker per series, every MARK_EVERY problems, so the curves can be told apart in print
MARKERS = ["o", "s", "^", "D", "v", "P", "X"]
MARK_EVERY = 400
INK, INK2, MUTED = "#0b0b0b", "#52514e", "#898781"
GRID, AXIS, SURFACE = "#e1e0d9", "#c3c2b7", "#ffffff"


def carcara_times(path, cpu=False):
    """Per problem: (solve, prove, prove + carcara) in seconds, None for a failed step (or, with
    `cpu`, a step without a CPU time)."""
    tag = "cpu" if cpu else "time"
    out = {}
    for r in records([path]):
        if r.get("type") != "task":
            continue
        log = r.get("output_log") or ""
        t = {k: (int(m.group(1)) / 1000 if (m := re.search(rf"^\[{tag}\] {k}: (\d+)", log, re.M)) else None)
             for k in ("solve", "prove", "carcara")}
        ok = lambda k: re.search(rf"^\[result\] {k}: (unsat|valid)", log, re.M) is not None and t[k] is not None
        out[r.get("job_args", "")] = (
            t["solve"] if ok("solve") else None,
            t["prove"] if ok("prove") else None,
            t["prove"] + t["carcara"] if ok("prove") and ok("carcara") else None)
    return out


def checker_times(rows, cpu=False):
    pre = "cpu_" if cpu else ""
    out = {}
    for f, r in rows.items():
        ts = [r[f"{pre}{k}_ms"] for k in ("solve", "reconstruct", "kernel")]
        out[f] = sum(ts) / 1000 if r["outcome"] == "ok" and None not in ts else None
    return out


def main():
    ap = argparse.ArgumentParser()
    for k in ("carcara", "fine", "native", "coarse", "out"):
        ap.add_argument(f"--{k}", required=True)
    ap.add_argument("--coarse-native")
    ap.add_argument("--all-problems", action="store_true")
    ap.add_argument("--compact", action="store_true",
                    help="a small plot (half the text width) with the legend above it")
    ap.add_argument("--carcara-wall", action="store_true",
                    help="with --cpu: wall-clock times for the Carcara run")
    ap.add_argument("--cpu", action="store_true",
                    help="CPU times ([cpu] lines) instead of wall-clock times, for every configuration")
    a = ap.parse_args()
    F, N, C = parse(a.fine), parse(a.native), parse(a.coarse)
    CN = parse(a.coarse_native) if a.coarse_native else {}
    car = carcara_times(a.carcara, a.cpu and not a.carcara_wall)
    probs = {f for f in F if F[f]["outcome"] != "failed" and not f.endswith("/") and f.endswith(".smt2")}
    if not a.all_problems:
        probs = {f for f in probs if any(R.get(f, {}).get("rules", set()) & COVERINGS_RULES for R in (F, N, C, CN))}
    fine, native, coarse, coarse_native = (checker_times(R, a.cpu) for R in (F, N, C, CN))
    configs = [
        ("cvc5", {f: car.get(f, (None,) * 3)[0] for f in probs}, "--"),
        ("cvc5 + proof", {f: car.get(f, (None,) * 3)[1] for f in probs}, "--"),
        ("cvc5 + proof + Carcara", {f: car.get(f, (None,) * 3)[2] for f in probs}, "--"),
        ("lean-smt (fine-grained)", {f: fine.get(f) for f in probs}, "-"),
        ("lean-smt (fine-grained, native)", {f: native.get(f) for f in probs}, "-"),
        ("lean-smt (coarse-grained)", {f: coarse.get(f) for f in probs}, "-"),
    ]
    if a.coarse_native:
        configs.append(("lean-smt (coarse-grained, native)", {f: coarse_native.get(f) for f in probs}, "-"))

    plt.rcParams.update({"font.family": "sans-serif", "font.size": 8,
                         "axes.edgecolor": AXIS, "axes.labelcolor": INK2,
                         "xtick.color": MUTED, "ytick.color": MUTED})
    lw, ms = (1.1, 3.2) if a.compact else (1.6, 4.5)
    if a.compact:
        plt.rcParams.update({"font.size": 7.5})
    fig, ax = plt.subplots(figsize=(2.6, 2.6) if a.compact else (4.6, 3.4))
    fig.patch.set_facecolor(SURFACE)
    ax.set_facecolor(SURFACE)
    ax.set_xscale("log")
    ax.set_axisbelow(True)
    ax.grid(True, which="major", color=GRID, linewidth=0.5)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        ax.spines[side].set_linewidth(0.6)

    lo, hi = 1e9, 0
    for (name, times, style), color, marker in zip(configs, SERIES, MARKERS):
        ts = sorted(t for t in times.values() if t is not None)
        if not ts:
            sys.exit(f"no times for '{name}'" + (" (no [cpu] lines: run made before they existed?)" if a.cpu else ""))
        lo, hi = min(lo, ts[0]), max(hi, ts[-1])
        # step curve: number of problems solved within t seconds
        ax.step(ts, range(1, len(ts) + 1), where="post", color=color, linewidth=lw, linestyle=style)
        marks = range(MARK_EVERY, len(ts) + 1, MARK_EVERY)
        mark_style = dict(color=color, marker=marker, markersize=ms, markerfacecolor=SURFACE,
                          markeredgecolor=color, markeredgewidth=1.1)
        ax.plot([ts[k - 1] for k in marks], list(marks), linestyle="none", zorder=3, **mark_style)
        # legend entry: the line with its marker
        label = name.replace("-grained", "") if a.compact else f"{name} ({len(ts):,})"
        ax.plot([], [], linewidth=lw, linestyle=style, label=label, **mark_style)
        print(f"{name:34s} solved {len(ts):5d}  total {sum(ts):9.1f}s  median {ts[len(ts) // 2]:.3f}s  max {ts[-1]:.2f}s")
    ax.axhline(len(probs), color=MUTED, linewidth=0.6, linestyle=":")
    ax.set_xlim(lo / 1.5, hi * 1.5)
    ax.set_ylim(0, len(probs) * 1.04)
    ax.set_xlabel(f"{'CPU time' if a.cpu else 'time'} per problem (s)" if a.compact else
                  f"{'CPU time' if a.cpu else 'time'} per problem (s, log scale)")
    ax.set_ylabel("problems solved")
    # below the axes: the curves span the whole plot area, so a legend inside would cover some
    if a.compact:
        ax.legend(loc="lower center", bbox_to_anchor=(0.42, 1.0), ncol=2, frameon=False, fontsize=5.9,
                  handlelength=2.0, columnspacing=0.6, labelspacing=0.3, handletextpad=0.4,
                  labelcolor=INK)
    else:
        ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=2, frameon=False, fontsize=7,
                  handlelength=2.6, columnspacing=1.2, labelcolor=INK)
    fig.tight_layout()
    for ext in ("pdf", "png"):
        fig.savefig(f"{a.out}.{ext}", dpi=220, facecolor=SURFACE)
    print(f"{len(probs)} problems; wrote {a.out}.pdf/.png")


if __name__ == "__main__":
    main()
