"""
decomposition.py -- synthesis without inference, and how much inference the static decomposition avoids.

Per instance (all exact):
  X   exactness: demand test (synth0.exact_by_demands) == PlanCheck.exact == [no member of H below tau] (all tau)
  S   best model-independent exact plan: structured algorithm (chain DP / star MWIS / tree brute force) vs DFS with
      the PlanCheck oracle; kept savings of the Bar-Yehuda--Even 2-approximation
  L   linkage: exact (from the full H, product algorithm) vs coparticipation (polynomial, sound); order-2 graph
  I   inference: graded engine on P (all coefficients) vs on P|C for each component C containing a member of H
      (components without one cost 0); coefficients compared; plan-price counts 2^k vs sum 2^|C|
  E   eps-synthesis (eps = 1/argv[1], default 50; retry seed argv[2], default 2): per-component frontiers vs brute force over all 2^k plans (same optimum);
      single-plan query at the optimum: pair engine on P vs on the touched, statically inexact components only
Usage: python decomposition.py 1000 2 > results/decomposition_eps1_1000.txt   (and: 50 1 > results/decomposition_eps1_50.txt)
"""
from __future__ import annotations

import random
import time
from fractions import Fraction as Fr

from families import debate, mapreduce, retry
from prod import PlanCheck, Prod, coparticipation
from synth0 import (best_exact_brute, best_exact_structured, components_from_pairs, demand_structure,
                    eps_frontier, exact_by_demands)
from engine import Abort, graded_coeffs, pair_delta
from vprog import VInstance, restrict
from workflow import triage

import sys
EPS = Fr(1, int(sys.argv[1])) if len(sys.argv) > 1 else Fr(1, 50)
RSEED = int(sys.argv[2]) if len(sys.argv) > 2 else 2
BUDGET = 20_000_000


def sub_vi(vi, C):
    return VInstance(vi.name + f":C{C}", vi.domains, vi.prims, restrict(vi.prog, C), vi.event, vi.init, vi.k)


def run(vi):
    k = vi.k
    rng = random.Random(k * 7 + len(vi.name))
    w = [rng.randint(1, 9) for _ in range(k)]
    t0 = time.perf_counter()
    P = Prod(vi)
    H = P.H()
    t_H = time.perf_counter() - t0
    # X
    pc = PlanCheck(vi)
    try:
        ds = demand_structure(vi)
    except ValueError:
        ds = None
    xmis = 0
    t0 = time.perf_counter()
    exact_set = set()
    for tau in range(1 << k):
        e = pc.exact(tau)
        if e:
            exact_set.add(tau)
        brute = not any((m & tau) == m for m in H)
        d = exact_by_demands(ds, tau) if ds else e
        xmis += (e != brute) + (d != e)
    t_X = time.perf_counter() - t0
    # S
    bv, bplan, calls = best_exact_brute(k, pc.exact, w)
    if ds:
        sv, splan, methods, av = best_exact_structured(ds, w)
    else:
        sv, splan, methods, av = None, None, ["n/a"], None
    # L
    linked = set()
    for m in H:
        b = [i for i in range(k) if (m >> i) & 1]
        for x in range(len(b)):
            for y in range(x + 1, len(b)):
                linked.add((1 << b[x]) | (1 << b[y]))
    cp = coparticipation(vi)
    h2 = {m for m in H if bin(m).count("1") == 2}
    active = {i for m in H for i in range(k) if (m >> i) & 1}
    comps, idle = components_from_pairs(k, linked, active)
    comps_cp, _ = components_from_pairs(k, cp, active)
    comps_h2, _ = components_from_pairs(k, h2, active)
    # I
    try:
        full, eng = graded_coeffs(vi, max_steps=BUDGET)
        full_steps = eng.steps
    except Abort:
        full, full_steps = None, None
    dec_steps, dec = 0, {}
    for C in comps_cp:
        co, e2 = graded_coeffs(sub_vi(vi, C), max_steps=BUDGET)
        dec_steps += e2.steps
        for m, v in co.items():
            if m and (m & C) == m and v != 0:
                dec[m] = v
    coeff_ok = (full is None) or ({m: v for m, v in full.items() if m and v != 0} == dec)
    nz = set(dec)
    # E
    eps_ok = "n/a"
    comp_prices = []
    for C in comps_cp:
        pr = {}
        sub = C
        while True:
            pr[sub] = -sum((v for m, v in dec.items() if (m & sub) == m), Fr(0))
            if sub == 0:
                break
            sub = (sub - 1) & C
        comp_prices.append(pr)
    sv_eps, dv_eps, tau_eps = eps_frontier(comp_prices, comps_cp, w, EPS)
    free = 0
    for i in range(k):
        if not any((C >> i) & 1 for C in comps_cp):
            free |= 1 << i           # sites in no member of H: price 0 always
    tau_eps |= free
    sv_eps += sum(w[i] for i in range(k) if (free >> i) & 1)
    if k <= 14:
        best = 0
        for tau in range(1 << k):
            d = -sum((v for m, v in dec.items() if (m & tau) == m), Fr(0))
            if d <= EPS:
                best = max(best, sum(w[i] for i in range(k) if (tau >> i) & 1))
        eps_ok = best == sv_eps
    # single plan query
    try:
        dP, eP = pair_delta(vi, tau_eps, max_steps=BUDGET)
        single_full = eP.steps
    except Abort:
        dP, single_full = None, None
    single_dec, dsum = 0, Fr(0)
    for C in comps_cp:
        t = tau_eps & C
        if pc.exact(t):
            continue
        d, e = pair_delta(vi, t, max_steps=BUDGET)
        single_dec += e.steps
        dsum += d
    single_ok = dP is None or dP == dsum
    print(f"{vi.name:26} k={k:2} |H|={len(H):4} nonzero={len(nz):4} | X mism={xmis} exact plans={len(exact_set):5} "
          f"(static, {t_X:.2f}s) | S best exact={bv} brute(calls {calls}) structured={sv} {methods} "
          f"2approx-kept={av} | L linked pairs={len(linked)} copart={len(cp)} H2={len(h2)}; comps exact="
          f"{[bin(c).count('1') for c in comps]} copart={[bin(c).count('1') for c in comps_cp]} "
          f"H2={[bin(c).count('1') for c in comps_h2]} idle sites={bin(sum(idle)).count('1') if idle else 0}",
          flush=True)
    print(f"{'':26} I graded full={full_steps} decomposed={dec_steps} ratio="
          f"{(dec_steps / full_steps) if full_steps else float('nan'):.2f} coeffs equal={coeff_ok}; plan prices "
          f"2^k={1 << k} vs sum 2^|C|={sum(1 << bin(c).count('1') for c in comps_cp)} | E eps={EPS}: savings "
          f"{sv_eps} (brute agrees: {eps_ok}) plan={tau_eps:#x}; single-plan pair engine full={single_full} "
          f"decomposed={single_dec} (equal Delta: {single_ok}) | H by product {t_H:.2f}s", flush=True)


def main():
    insts = []
    for R in (2, 3, 4):
        insts.append(debate(R, 3, "adaptive"))
    for R in (3, 5):
        insts.append(debate(R, 2, "all"))
        insts.append(debate(R, 2, "router"))
    insts.append(debate(3, 3, "router"))
    for n in (4, 6, 8):
        for mode in ("shards", "windows", "all"):
            insts.append(mapreduce(n, mode))
    for T, R in ((2, 2), (2, 3), (3, 3)):
        for mode in ("router", "all"):
            insts.append(retry(T, R, mode, seed=RSEED))
    for k in (2, 3, 4):
        insts.append(triage(k, 4, "off", True))
    for vi in insts:
        run(vi)


if __name__ == "__main__":
    main()
