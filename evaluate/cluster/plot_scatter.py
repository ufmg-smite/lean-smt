#!/usr/bin/env python3
"""Scatter plot of the per-cell checking times of two checker runs: fine-grained (x) against
coarse (y), log-log, one point per cell.

  cluster/plot_scatter.py --fine F.json --coarse C.json --out PREFIX [--metric kernel|checking]
                          [--plain-labels] [--coverings-only] [--cpu]

Writes PREFIX.pdf (for the paper) and PREFIX.png. Cells accepted by both runs are the main series;
cells the coarse run did not finish (memout or timeout) are pinned in a band at the top, at the
fine time. Coarse errors are left out and reported on stdout. `--metric checking` plots
reconstruction + kernel and leaves out the tasks that started on a cold host (warm-up > 300 s in
either run), whose reconstruction times include file loading. `--cpu` plots CPU times ([cpu] lines),
which file loading does not inflate, so no task is left out.
"""
import argparse, os, sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize_check import coverings_only, parse  # noqa: E402

# reference palette (dataviz skill): series slots 1-2, chart chrome
BLUE, ORANGE = "#2a78d6", "#eb6834"
INK, INK2, MUTED = "#0b0b0b", "#52514e", "#898781"
GRID, AXIS, SURFACE = "#e1e0d9", "#c3c2b7", "#ffffff"
COLD_MS = 300_000
FLOOR = 1e-3  # seconds; times below are drawn at the floor


def seconds(r, metric, cpu=False):
    pre = "cpu_" if cpu else ""
    ms = r[f"{pre}kernel_ms"] if metric == "kernel" else r[f"{pre}reconstruct_ms"] + r[f"{pre}kernel_ms"]
    return max(ms / 1000, FLOOR)


def cold(r):
    # a cold task whose wrapper discarded a first run reports a warm second run
    return (r["warmup_ms"] or 0) > COLD_MS and r.get("cold_rerun_ms") is None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fine", required=True)
    ap.add_argument("--coarse", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--metric", choices=["kernel", "checking"], default="kernel")
    ap.add_argument("--plain-labels", action="store_true",
                    help="axis labels without the metric (the caption names it)")
    ap.add_argument("--coverings-only", action="store_true",
                    help="only the problems whose proof uses the coverings rules (see summarize_check.py)")
    ap.add_argument("--cpu", action="store_true", help="CPU times instead of wall-clock times")
    ap.add_argument("--small", action="store_true",
                    help="a smaller plot, for two side by side (half the text width each)")
    ap.add_argument("--title", help="a title above the plot")
    ap.add_argument("--lim", nargs=2, type=float, metavar=("LO", "HI"),
                    help="axis range in seconds (the same for two plots that are compared)")
    a = ap.parse_args()
    F, C = parse(a.fine), parse(a.coarse)
    if a.coverings_only:
        runs = coverings_only({"fine": F, "coarse": C})
        F, C = runs["fine"], runs["coarse"]

    both, lost, skipped_cold, coarse_err = [], [], 0, []
    for f, rf in F.items():
        rc = C.get(f)
        if rf["outcome"] != "ok" or rc is None:
            continue
        if a.metric == "checking" and not a.cpu and (cold(rf) or cold(rc)):
            skipped_cold += 1
            continue
        if rc["outcome"] == "ok":
            both.append((seconds(rf, a.metric, a.cpu), seconds(rc, a.metric, a.cpu)))
        elif rc["outcome"] == "memout" or rc["outcome"].startswith("timeout"):
            lost.append(seconds(rf, a.metric, a.cpu))
        elif rc["outcome"].startswith("error"):
            coarse_err.append(os.path.basename(f))

    xs = [x for x, _ in both] + lost
    ys = [y for _, y in both]
    # axes from the decade below the smallest time to the decade above the largest
    lo = max(FLOOR, 10 ** __import__("math").floor(__import__("math").log10(min(xs + ys))))
    hi = 10 ** __import__("math").ceil(__import__("math").log10(max(xs + ys) * 1.5))
    if a.lim:
        lo, hi = a.lim
    band = hi * 2.2  # where the unfinished coarse checks are pinned

    plt.rcParams.update({"font.family": "sans-serif", "font.size": 8,
                         "axes.edgecolor": AXIS, "axes.labelcolor": INK2,
                         "xtick.color": MUTED, "ytick.color": MUTED})
    if a.small:
        plt.rcParams.update({"font.size": 7.5})
    fig, ax = plt.subplots(figsize=(2.6, 2.55) if a.small else (3.6, 3.5))
    fig.patch.set_facecolor(SURFACE)
    ax.set_facecolor(SURFACE)
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(lo, hi)
    ax.set_ylim(lo, band * 1.8)
    ax.set_axisbelow(True)
    ax.grid(True, which="major", color=GRID, linewidth=0.5)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        ax.spines[side].set_linewidth(0.6)

    # equal time, and coarse 2x / 10x slower
    for k, color, lw in ((1, INK2, 0.8), (2, MUTED, 0.5), (10, MUTED, 0.5)):
        ax.plot([lo, hi / k], [lo * k, hi], color=color, linewidth=lw, zorder=1)
        if k == 1:  # the diagonal ends in the corner: label it just below its end
            ax.text(hi / 1.3, hi / 3, "1×", color=MUTED, fontsize=7, ha="right", va="top")
        else:
            ax.text(hi / k, hi * 1.12, f"{k}×", color=MUTED, fontsize=7, ha="center", va="bottom")

    ax.scatter([x for x, _ in both], [y for _, y in both], s=6, color=BLUE, alpha=0.35,
               linewidths=0, zorder=2, label=f"both accepted ({len(both):,})")
    if lost:
        ax.axhspan(band / 1.5, band * 1.5, color=GRID, alpha=0.5, linewidth=0, zorder=0)
        ax.scatter(lost, [band] * len(lost), s=24, marker="^", color=ORANGE,
                   edgecolors=SURFACE, linewidths=0.6, zorder=3,
                   label=f"coarse out of memory ({len(lost)})")
        ax.text(lo * 1.3, band, "memout", color=MUTED, fontsize=7, va="center")

    what = "" if a.plain_labels else (", kernel time" if a.metric == "kernel" else ", checking time")
    ax.set_xlabel(f"fine-grained rules{what} (s)")
    ax.set_ylabel(f"coarse rule{what} (s)")
    if a.title:
        ax.set_title(a.title, fontsize=8, color=INK)
    if a.small:  # below the diagonal, where there are no points
        ax.legend(loc="lower right", frameon=False, fontsize=6.5, handletextpad=0.3,
                  borderaxespad=0.3, labelcolor=INK)
    else:
        ax.legend(loc="upper left", bbox_to_anchor=(0.0, 0.93), frameon=False, fontsize=7,
                  handletextpad=0.3, labelcolor=INK)
    fig.tight_layout()
    for ext in ("pdf", "png"):
        fig.savefig(f"{a.out}.{ext}", dpi=220, facecolor=SURFACE)

    above = sum(y > x for x, y in both)
    print(f"{len(both)} cells accepted by both ({above} above the diagonal), {len(lost)} coarse "
          f"memouts/timeouts, {len(coarse_err)} coarse errors left out {coarse_err}"
          + (f", {skipped_cold} cold-start tasks left out" if a.metric == "checking" and not a.cpu else ""))


if __name__ == "__main__":
    main()
