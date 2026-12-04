"""Animated explainer for MathOverflow 448472 (worst margin when halving the hypercube).

Scenes: (A) the cube {-1,1}^3 split by a coordinate plane, best margin 1; (B) the plane turns to
the diagonal split; (C) the diagonal split, whose best margin is 1/sqrt(3) = d_3; (D) the exact
values 1/d_n^2 for n <= 6 against the proved bound. Run: python make_gif.py out.gif
"""
import itertools
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.animation import FuncAnimation, PillowWriter
from mpl_toolkits.mplot3d.art3d import Line3DCollection, Poly3DCollection

BG, FG, DIM = "#0d1117", "#e6edf3", "#7d8590"
POS, NEG, PLANE, ACC = "#ff7b72", "#58a6ff", "#f2cc60", "#3fb950"

V = np.array(list(itertools.product([-1, 1], repeat=3)), dtype=float)
EDGES = [(i, j) for i in range(8) for j in range(i + 1, 8) if np.sum(V[i] != V[j]) == 1]

N_A, N_B, N_C, N_D = 45, 30, 55, 70
TOTAL = N_A + N_B + N_C + N_D
n0 = np.array([1.0, 0.0, 0.0])
n1 = np.ones(3) / np.sqrt(3)


def slerp(a, b, t):
    w = np.arccos(np.clip(a @ b, -1, 1))
    return (np.sin((1 - t) * w) * a + np.sin(t * w) * b) / np.sin(w)


def section(nrm):
    """Polygon where the plane nrm.x = 0 meets the cube [-1,1]^3."""
    pts = []
    for i, j in EDGES:
        a, b = nrm @ V[i], nrm @ V[j]
        if a * b < 0:
            pts.append(V[i] + (V[j] - V[i]) * a / (a - b))
    pts = np.array(pts)
    u = np.cross(nrm, [0.3, 0.5, 0.8]); u /= np.linalg.norm(u)
    w = np.cross(nrm, u)
    ang = np.arctan2(pts @ w, pts @ u)
    return pts[np.argsort(ang)]


fig = plt.figure(figsize=(8, 8), dpi=100, facecolor=BG)
ax3 = fig.add_axes([0.0, 0.08, 1.0, 0.78], projection="3d", facecolor=BG)
ax2 = fig.add_axes([0.14, 0.17, 0.78, 0.55], facecolor=BG)
title = fig.text(0.5, 0.94, "", color=FG, ha="center", va="center", fontsize=21, weight="bold")
sub = fig.text(0.5, 0.885, "", color=DIM, ha="center", va="center", fontsize=13.5)
cap = fig.text(0.5, 0.075, "", color=FG, ha="center", va="center", fontsize=16)
cap2 = fig.text(0.5, 0.035, "", color=DIM, ha="center", va="center", fontsize=12)


def ease(t):
    return 0.5 - 0.5 * np.cos(np.pi * np.clip(t, 0, 1))


def draw_cube(f, nrm, show_margin):
    ax3.cla()
    ax3.set_axis_off()
    ax3.set_facecolor(BG)
    lim = 1.45
    ax3.set_xlim(-lim, lim); ax3.set_ylim(-lim, lim); ax3.set_zlim(-lim, lim)
    ax3.set_box_aspect((1, 1, 1))
    ax3.view_init(elev=18, azim=-60 + 0.9 * f)
    ax3.add_collection3d(Line3DCollection([(V[i], V[j]) for i, j in EDGES], colors=DIM, lw=1.4))
    u = np.cross(nrm, [0.3, 0.5, 0.8]); u /= np.linalg.norm(u)
    w = np.cross(nrm, u)
    th = np.linspace(0, 2 * np.pi, 60)
    disc = [1.75 * (np.cos(a) * u + np.sin(a) * w) for a in th]
    ax3.add_collection3d(Poly3DCollection([disc], facecolors=PLANE, alpha=0.10, edgecolors="none"))
    poly = Poly3DCollection([section(nrm)], facecolors=PLANE, alpha=0.30, edgecolors=PLANE, lw=1.8)
    ax3.add_collection3d(poly)
    s = V @ nrm
    ax3.scatter(*V[s > 0].T, s=170, c=POS, depthshade=False, edgecolors=BG, lw=1.5)
    ax3.scatter(*V[s < 0].T, s=170, c=NEG, depthshade=False, edgecolors=BG, lw=1.5)
    if show_margin:
        m = np.min(np.abs(s))
        for v, sv in zip(V, s):
            if abs(abs(sv) - m) < 1e-9:
                p = v - sv * nrm
                ax3.plot(*np.array([v, p]).T, color=ACC, lw=3.2, solid_capstyle="round")
                ax3.scatter(*p, s=30, c=ACC, depthshade=False)


ns = np.arange(1, 7)
exact = np.array([1, 1, 3, 7, 19, 59], dtype=float)
bound = (ns + 1.0) ** ns / 4.0 ** (ns - 1) - 1


def draw_plot(t):
    ax2.cla()
    ax2.set_facecolor(BG)
    for sp in ("top", "right"):
        ax2.spines[sp].set_visible(False)
    for sp in ("left", "bottom"):
        ax2.spines[sp].set_color(DIM)
    ax2.tick_params(colors=DIM, labelsize=12)
    ax2.set_yscale("log")
    ax2.set_xlim(0.6, 6.4); ax2.set_ylim(0.7, 200)
    ax2.set_xticks(ns)
    ax2.set_xlabel("dimension n", color=DIM, fontsize=13)
    ax2.set_ylabel(r"$1/d_n^{\,2}$", color=DIM, fontsize=15)
    k = int(np.clip(np.ceil(t * 6 * 1.4), 0, 6))
    ax2.plot(ns[:k], bound[:k], color=PLANE, lw=2.4, marker="D", ms=7,
             label=r"proved bound $(n{+}1)^n/4^{n-1}-1$")
    ax2.scatter(ns[:k], exact[:k], s=110, color=ACC, zorder=3, label=r"exact value of $1/d_n^{\,2}$")
    for x, y in zip(ns[:k], exact[:k]):
        ax2.annotate(f"{int(y)}", (x, y), textcoords="offset points", xytext=(9, -16), color=FG,
                     fontsize=12)
    ax2.legend(loc="upper left", frameon=False, labelcolor=FG, fontsize=12.5)


def frame(f):
    if f < N_A + N_B + N_C:
        ax3.set_visible(True); ax2.set_visible(False)
        title.set_text("Halving the cube with a plane through 0")
        sub.set_text("Each such plane splits the corners {−1, 1}ⁿ into two halves (here n = 3)")
        if f < N_A:
            draw_cube(f, n0, True)
            cap.set_text("Easy split: the plane stays distance 1 from every corner")
            cap2.set_text("For each split, push the plane as far from the corners as it can go")
        elif f < N_A + N_B:
            t = ease((f - N_A) / (N_B - 1))
            draw_cube(f, slerp(n0, n1, t), False)
            cap.set_text("Elser asked: which split forces the plane closest?")
            cap2.set_text("That worst best-margin is called dₙ")
        else:
            draw_cube(f, n1, True)
            cap.set_text("Worst split: the best margin is only 1/√3, so d₃ = 1/√3")
            cap2.set_text("The plane x + y + z = 0 cuts the cube in a hexagon")
    else:
        ax3.set_visible(False); ax2.set_visible(True)
        t = (f - N_A - N_B - N_C) / (N_D - 1)
        draw_plot(t)
        title.set_text("Proved in Lean 4 for every n")
        sub.set_text(r"$d_n = \min\{1/\Vert m^{-1}e\Vert : m$ a $\pm1$ matrix$\}$   and   "
                     r"$d_n \geq ((n{+}1)^n/4^{n-1}-1)^{-1/2}$")
        cap.set_text("Answers MathOverflow 448472 (V. Elser)")
        cap2.set_text("Bound is exact for n = 1 and n = 3")
    return []


anim = FuncAnimation(fig, frame, frames=TOTAL, blit=False)
anim.save(sys.argv[1] if len(sys.argv) > 1 else "hypercube.gif", writer=PillowWriter(fps=15),
          savefig_kwargs={"facecolor": BG})
