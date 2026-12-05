"""
fams.py -- program families for the exact engines.

  gadget(m, clauses)       a #P-hard region: u_1..u_m ~ coin, acc := [u satisfies the 3-CNF]  (Pr[acc]=#phi/2^m)
  hard_L1/L2/L3            the three lower-bound constructions (input cone, between sites, pivotal) + controls
  sep(k, m)                the separation family: k rounds with a cacheable retry, router-first evaluation
                           (per-round best-of-2 with a hard follow-up, adjacent-round consistency, hard audit)
  pipe(k, ...)             an adaptive pipeline: the next prompt depends on whether round j's two answers agree
"""
from __future__ import annotations

import itertools
import random
from fractions import Fraction as Fr
from typing import List, Tuple

from vprog import COIN, Event, Site, VInstance, const_prim, dist, table_prim, vseq
from lang import assign, const, copy, ite, sample

# ----------------------------------------------------------------------------------------- hard region


def random_3cnf(m: int, n_clauses: int, seed: int):
    rng = random.Random(seed)
    cls = []
    for _ in range(n_clauses):
        vs = rng.sample(range(m), 3)
        cls.append(tuple((v, rng.random() < 0.5) for v in vs))
    return cls


def count_models(m, clauses):
    c = 0
    for b in itertools.product((0, 1), repeat=m):
        if all(any((b[v] == 1) == pos for v, pos in cl) for cl in clauses):
            c += 1
    return c


def gadget(m, clauses, out="acc", prefix="u"):
    """Region R: draws m fair bits (each just before its first use) and computes acc = [CNF satisfied]."""
    us = [f"{prefix}{i}" for i in range(m)]
    first_use = {}
    for j, cl in enumerate(clauses):
        for v, _ in cl:
            first_use.setdefault(v, j)
    cmds = [const(out, 1)]
    drawn = set()
    for j, cl in enumerate(clauses):
        for v, _ in cl:
            if v not in drawn:
                cmds.append(sample(us[v], "coin"))
                drawn.add(v)
        rd = (out,) + tuple(us[v] for v, _ in cl)
        pos = tuple(p for _, p in cl)
        cmds.append(assign(out, rd, (lambda acc, *b, _p=pos: int(acc == 1 and any((bb == 1) == pp
                                                                                   for bb, pp in zip(b, _p)))),
                           f"cl{j}"))
    for v in range(m):
        if v not in drawn:
            cmds.append(sample(us[v], "coin"))
    doms = {u: (0, 1) for u in us}
    doms[out] = (0, 1)
    return vseq(*cmds), doms


def param_region(i, out="acc"):
    """Parametric excision of a binary-output, input-free region: base acc:=0, alt acc:=1 (weight theta)."""
    return Site(i, const(out, 0), const(out, 1), "region")


# ----------------------------------------------------------------------------------------- hardness families

F2_PROMPT = {(0,): dist(1, 1), (1,): dist(1, 0)}       # prompt 0: fair guess; prompt 1: always answers 0


def hard_L2(m, clauses, excise=False, xor=True):
    """Two reuse sites separated by a hard region feeding site 2's prompt:  a2 := [x1==y1] XOR acc."""
    g, gd = (param_region(2), {"acc": (0, 1)}) if excise else gadget(m, clauses)
    doms = {"x1": (0, 1), "y1": (0, 1), "a2": (0, 1), "x2": (0, 1), "y2": (0, 1), "r": (0, 1), "o": (0, 1)}
    doms.update(gd)
    nxt = assign("a2", ("x1", "y1", "acc"), lambda x, y, s: int((x == y) != (s == 1)), "xor") if xor else \
        assign("a2", ("x1", "y1"), lambda x, y: int(x == y), "agree")
    prog = vseq(sample("x1", "f1"), Site(0, sample("y1", "f1"), copy("y1", "x1")),
                g, nxt,
                sample("x2", "f2", "a2"), Site(1, sample("y2", "f2", "a2"), copy("y2", "x2")),
                sample("r", "coin"),
                assign("o", ("r", "x2", "y2"), lambda r, x, y: int(x == y) if r else int(x == 1), "score"))
    prims = {"f1": const_prim("f1", dist(1, 1)), "f2": table_prim("f2", F2_PROMPT), "coin": const_prim("coin", COIN)}
    init = {v: 0 for v in doms}
    return VInstance("L2", doms, prims, prog, Event(("o",), lambda o: o == 1), init, 3 if excise else 2)


def hard_L1(m, clauses, excise=False):
    """Hard region upstream feeding a site's prompt (input cone)."""
    g, gd = (param_region(1), {"acc": (0, 1)}) if excise else gadget(m, clauses)
    doms = {"x": (0, 1), "y": (0, 1)}
    doms.update(gd)
    prog = vseq(g, sample("x", "f2", "acc"), Site(0, sample("y", "f2", "acc"), copy("y", "x")))
    prims = {"f2": table_prim("f2", F2_PROMPT), "coin": const_prim("coin", COIN)}
    return VInstance("L1", doms, prims, prog, Event(("x", "y"), lambda a, b: a == b), {v: 0 for v in doms},
                     2 if excise else 1)


def hard_L3(m, clauses, excise=False, additive=False):
    """Hard region downstream: pivotal (o := [x==y] AND acc) or additive (o := r ? [x==y] : acc)."""
    g, gd = (param_region(1), {"acc": (0, 1)}) if excise else gadget(m, clauses)
    doms = {"x": (0, 1, 2), "y": (0, 1, 2), "r": (0, 1), "o": (0, 1)}
    doms.update(gd)
    if additive:
        tail = vseq(sample("r", "coin"), ite(("r",), lambda r: r == 1,
                                              assign("o", ("x", "y"), lambda a, b: int(a == b), "agree"),
                                              vseq(g, copy("o", "acc"))))
    else:
        tail = vseq(g, assign("o", ("x", "y", "acc"), lambda a, b, s: int(a == b and s == 1), "and"))
    prog = vseq(sample("x", "f"), Site(0, sample("y", "f"), copy("y", "x")), tail)
    prims = {"f": const_prim("f", dist(3, 2, 1)), "coin": const_prim("coin", COIN)}
    return VInstance("L3a" if additive else "L3", doms, prims, prog, Event(("o",), lambda o: o == 1),
                     {v: 0 for v in doms}, 2 if excise else 1)


# ----------------------------------------------------------------------------------------- separation family

K_ANS = (0, 1, 2)
REWARD = {0: 0, 1: 1, 2: 2}
F_A = {(0,): dist(3, 2, 1), (1,): dist(1, 2, 3)}
BEST = 2


def judge_table():
    tab = {}
    for x in K_ANS:
        for y in K_ANS:
            p1 = (1 + Fr(REWARD[x] - REWARD[y], 3)) / 2       # position-unbiased: J(x,y)+J(y,x) = 1
            tab[(x, y)] = {1: p1, 2: 1 - p1}
    return tab


def _round(i, xv="x", yv="y"):
    return vseq(sample(xv, "f", "a"), Site(i, sample(yv, "f", "a"), copy(yv, xv), f"cache{i}"))


def sep_contexts(k, m, clauses):
    """Return the list of (name, body, sites-touched) contexts of the separation family."""
    g_cmds, g_doms = gadget(m, clauses)
    ctx = []
    for i in range(k):                                        # ROUND(i): best-of-2 with a hard follow-up
        body = vseq(sample("a", "coin"), _round(i),
                    sample("w", "judge", "x", "y"), sample("g", "coin"),
                    ite(("g",), lambda g: g == 1,
                        vseq(g_cmds, assign("o", ("acc", "w", "a"),
                                            lambda acc, w, a: int(acc == 1 and w == 1 and a == 0), "out")),
                        assign("o", ("w", "x", "y"), lambda w, x, y: int((x if w == 1 else y) == BEST), "pick")))
        ctx.append((f"round{i}", body, (i,)))
    for i in range(k - 1):                                    # PAIR(i): both rounds self-consistent
        body = vseq(sample("a", "coin"), _round(i), _round(i + 1, "x2", "y2"),
                    assign("o", ("x", "y", "x2", "y2"), lambda x, y, x2, y2: int(x == y and x2 == y2), "both"))
        ctx.append((f"pair{i}", body, (i, i + 1)))
    theta = (k + 1) // 2                                      # AUDIT: hard check of the reported answers
    cmds = [sample("a", "coin"), const("c", 0)]
    for t in range(k):
        cmds += [_round(t), assign("c", ("c", "y"), lambda c, y: c + int(y == BEST), "count")]
    cmds += [g_cmds, assign("o", ("acc", "c"), lambda acc, c, _t=theta: int(acc == 1 and c >= _t), "audit")]
    ctx.append(("audit", vseq(*cmds), tuple(range(k))))
    doms = {"a": (0, 1), "x": K_ANS, "y": K_ANS, "x2": K_ANS, "y2": K_ANS, "w": (1, 2), "g": (0, 1), "o": (0, 1),
            "c": tuple(range(k + 1)), "r": tuple(range(len(ctx)))}
    doms.update(g_doms)
    return ctx, doms


def _chain(var, bodies, j=0):
    if j == len(bodies) - 1:
        return bodies[j]
    return ite((var,), (lambda v, _j=j: v == _j), bodies[j], _chain(var, bodies, j + 1))


def sep_prims(nctx):
    return {"f": table_prim("f", F_A), "coin": const_prim("coin", COIN), "judge": table_prim("judge", judge_table()),
            "router": const_prim("router", {c: Fr(1, nctx) for c in range(nctx)})}


def sep(k, m, seed=0):
    clauses = random_3cnf(m, max(1, int(round(3.0 * m / 2))), seed) if m >= 3 else [((0, True), (0, True), (0, True))]
    ctx, doms = sep_contexts(k, m, clauses)
    prog = vseq(sample("r", "router"), _chain("r", [b for _, b, _ in ctx]))
    vi = VInstance(f"sep_k{k}_m{m}", doms, sep_prims(len(ctx)), prog, Event(("o",), lambda o: o == 1),
                   {v: d[0] for v, d in doms.items()}, k, meta={"clauses": clauses, "ctx": ctx})
    return vi


def sep_context_instance(vi, j):
    """The j-th context alone (router fixed); its probability must be weighted by 1/#contexts."""
    ctx = vi.meta["ctx"]
    name, body, touched = ctx[j]
    return VInstance(f"{vi.name}:{name}", vi.domains, vi.prims, body, vi.event, vi.init, vi.k), touched


# ----------------------------------------------------------------------------------------- adaptive pipeline


def pipe(k, w=2, gamma=Fr(1, 5), seed=0):
    """Round j: answer x_j ~ f(p_j), cacheable retry y_j; next prompt p_{j+1} depends on agree_j = [x_j == y_j]
    (agree -> 'follow-up' prompt, disagree -> 'clarify' prompt), with a reset to a fixed prompt law w.p. gamma.
    Final event: the last round's answer is correct.  Interface between rounds: the prompt (w values)."""
    rng = random.Random(seed)
    nans = 3
    f = {}
    for p in range(w):
        ws = [rng.randint(1, 6) for _ in range(nans)]
        f[(p,)] = dist(*ws)
    reset = dist(*[rng.randint(1, 3) for _ in range(w)])
    nxt = {}
    for p in range(w):
        for ag in (0, 1):
            target = dist(*[rng.randint(0, 4) + (6 if q == (p + ag) % w else 0) for q in range(w)])
            nxt[(p, ag)] = {q: (1 - gamma) * target.get(q, 0) + gamma * reset.get(q, 0) for q in range(w)}
    correct = {p: rng.randrange(nans) for p in range(w)}
    doms = {"p": tuple(range(w)), "x": tuple(range(nans)), "y": tuple(range(nans)), "ag": (0, 1)}
    stages = []
    for j in range(k):
        st = vseq(sample("x", "f", "p"), Site(j, sample("y", "f", "p"), copy("y", "x"), f"cache{j}"),
                  assign("ag", ("x", "y"), lambda a, b: int(a == b), "agree"),
                  sample("p", "nxt", "p", "ag"))
        stages.append(st)
    final = sample("x", "f", "p")
    prog = vseq(sample("p", "start"), *stages, final)
    prims = {"f": table_prim("f", f), "nxt": table_prim("nxt", nxt), "start": const_prim("start", reset)}
    ev = Event(("p", "x"), lambda p, x, _c=correct: x == _c[p])
    vi = VInstance(f"pipe_k{k}_w{w}", doms, prims, prog, ev, {v: d[0] for v, d in doms.items()}, k,
                   meta={"stages": stages, "final": final, "start": reset, "f": f, "nxt": nxt, "correct": correct,
                         "w": w, "gamma": gamma})
    return vi


def pipe_designed(k, gamma=Fr(1, 4), seed=0):
    """Pipeline where caching hurts: prompt 0 = 'careful' (accurate), 1 = 'hasty'.  Agreement pushes the next
    prompt towards 'hasty' (overconfidence), disagreement towards 'careful'; reset w.p. gamma.  Per-round answer
    laws are randomized so that prices differ across rounds."""
    rng = random.Random(seed)
    nans = 3
    f = {(0,): dist(8, 1, 1), (1,): dist(4, 3, 3)}          # answer 0 is correct
    reset = dist(1, 1)
    nxt = {}
    for p in (0, 1):
        for ag in (0, 1):
            target = dist(3, 7) if ag else dist(7, 3)
            nxt[(p, ag)] = {q: (1 - gamma) * target[q] + gamma * reset[q] for q in (0, 1)}
    doms = {"p": (0, 1), "x": tuple(range(nans)), "y": tuple(range(nans)), "ag": (0, 1)}
    stages = []
    fr = {}
    for j in range(k):
        # round j uses its own answer law (a random tilt), so per-round prices differ
        tilt = rng.randint(0, 4)
        fr[j] = {(0,): dist(8 + tilt, 1, 1), (1,): dist(4, 3 + tilt, 3)}
        st = vseq(sample("x", f"f{j}", "p"), Site(j, sample("y", f"f{j}", "p"), copy("y", "x"), f"cache{j}"),
                  assign("ag", ("x", "y"), lambda a, b: int(a == b), "agree"),
                  sample("p", "nxt", "p", "ag"))
        stages.append(st)
    final = sample("x", "f", "p")
    prog = vseq(sample("p", "start"), *stages, final)
    prims = {"f": table_prim("f", f), "nxt": table_prim("nxt", nxt), "start": const_prim("start", reset)}
    for j in range(k):
        prims[f"f{j}"] = table_prim(f"f{j}", fr[j])
    correct = {0: 0, 1: 0}
    ev = Event(("p", "x"), lambda p, x: x == 0)
    return VInstance(f"piped_k{k}", doms, prims, prog, ev, {v: d[0] for v, d in doms.items()}, k,
                     meta={"stages": stages, "final": final, "start": reset, "f": f, "nxt": nxt,
                           "correct": correct, "w": 2, "gamma": gamma})


def pipe_persistent(k, drift=Fr(3, 10), gamma=Fr(1, 20), seed=0):
    """Slowly mixing pipeline where caching hurts: the prompt state persists; agreement drifts it to 'hasty' (1)
    w.p. drift, disagreement drifts it back to 'careful' (0) w.p. drift; small reset gamma.  The final answer's
    correctness depends on the final prompt.  Per-round answer laws vary, so per-round prices differ."""
    rng = random.Random(seed)
    nans = 3
    f = {(0,): dist(8, 1, 1), (1,): dist(4, 3, 3)}
    reset = dist(1, 1)
    nxt = {}
    for p in (0, 1):
        for ag in (0, 1):
            q = 1 if ag else 0
            base = {p: 1 - drift, q: drift} if p != q else {p: Fr(1)}
            nxt[(p, ag)] = {r: (1 - gamma) * base.get(r, 0) + gamma * reset[r] for r in (0, 1)}
    doms = {"p": (0, 1), "x": tuple(range(nans)), "y": tuple(range(nans)), "ag": (0, 1)}
    stages, fr = [], {}
    for j in range(k):
        a, b = rng.randint(1, 6), rng.randint(1, 6)
        fr[j] = {(0,): dist(a, b, b), (1,): dist(b, a, a)}
        st = vseq(sample("x", f"f{j}", "p"), Site(j, sample("y", f"f{j}", "p"), copy("y", "x"), f"cache{j}"),
                  assign("ag", ("x", "y"), lambda u, w: int(u == w), "agree"),
                  sample("p", "nxt", "p", "ag"))
        stages.append(st)
    final = sample("x", "f", "p")
    prog = vseq(sample("p", "start"), *stages, final)
    prims = {"f": table_prim("f", f), "nxt": table_prim("nxt", nxt), "start": const_prim("start", reset)}
    for j in range(k):
        prims[f"f{j}"] = table_prim(f"f{j}", fr[j])
    ev = Event(("p", "x"), lambda p, x: x == 0)
    return VInstance(f"pipep_k{k}", doms, prims, prog, ev, {v: d[0] for v, d in doms.items()}, k,
                     meta={"stages": stages, "final": final, "start": reset, "f": f, "nxt": nxt,
                           "correct": {0: 0, 1: 0}, "w": 2, "gamma": gamma})
