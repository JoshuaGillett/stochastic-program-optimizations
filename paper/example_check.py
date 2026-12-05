"""Exact check of the running example of the paper (Figure 1): plan values, interactions, and H.

Run from the repository root:  python3 paper/example_check.py
Uses the exact engine (experiments/vprog.py) and the static analysis (experiments/static.py).
Arithmetic is rational.
"""
import os, sys, itertools
from fractions import Fraction as Fr
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from lang import Prim, assign, copy, ite, sample
from vprog import Event, Site, VInstance, reference_all, vseq, mobius, dist, const_prim
from static import H_refined, member_restricted

def build(p, hard_route, hard_cheap):
    prims = {"gen": const_prim("gen", {1: p, 0: 1 - p}),
             "route": const_prim("route", {1: hard_route, 0: 1 - hard_route}),
             "cheap": const_prim("cheap", {1: hard_cheap, 0: 1 - hard_cheap})}
    body = vseq(
        sample("x", "gen", "q"),
        Site(0, sample("y", "gen", "q"), copy("y", "x"), "1"),
        Site(1, sample("z", "gen", "q"), copy("z", "y"), "2"),
        Site(2, sample("r", "route", "q"), sample("r", "cheap", "q"), "3"),
        ite(("r",), lambda r: r == 1,
            assign("v", ("x", "z"), lambda a, b: int(a == b), "agree"),
            assign("v", ("y",), lambda a: a, "pick"), "hard"))
    names = ["q", "x", "y", "z", "r", "v"]
    return VInstance("fig1", {n: (0, 1) for n in names}, prims, body,
                     Event(("v",), lambda v: v == 1), {n: 0 for n in names}, 3)

def name(m): return "{" + ",".join(str(i + 1) for i in range(3) if m >> i & 1) + "}"

for p, a, b in [(Fr(3, 4), Fr(1, 2), Fr(1, 4)), (Fr(1, 2), Fr(1, 2), Fr(1, 4))]:
    vi = build(p, a, b)
    F = reference_all(vi); fh = mobius(F, 3)
    print(f"p={p} route={a} cheap={b}")
    print("  F   :", {name(m): str(F[m]) for m in range(8)})
    print("  fhat:", {name(m): str(fh[m]) for m in range(1, 8)})
vi = build(Fr(3, 4), Fr(1, 2), Fr(1, 4))
print("H (static.H_refined):", sorted(name(s) for s in H_refined(vi)))
print("member_restricted per sigma:", {name(s): member_restricted(vi, s) for s in range(1, 8)})
