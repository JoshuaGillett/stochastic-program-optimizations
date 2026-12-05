"""
families.py -- workflow families for the synthesis / decomposition experiments.

  debate(R, A, mode)   R rounds, A agents; per-round cache: agents 1..A-1 reuse agent 0's draw (same prompt s).
                       mode 'adaptive': s ~ upd(s, majority) (next prompt depends on the round); o = [s = 2].
                       mode 'all':      rounds independent (fixed prompt), o = [majority of round verdicts = 2].
                       mode 'router':   rounds independent, the observable reads one round chosen by a router.
  mapreduce(n, mode)   n map calls with a shared prompt q, cache rooted at an UNREAD prefetch draw r ~ f(q)
                       (site i: m_i := r).  A router picks which part answers the query:
                       'shards' (disjoint groups of 2), 'windows' (overlapping pairs m_j, m_{j+1}), 'all' (one
                       reducer reads every m_i).
  retry(T, R, mode)    T tasks; attempt 1 is judged; on failure retry with the SAME prompt (cache site: the retry
                       returns attempt 1) up to R attempts (nested); skip-judge sites on attempt 1.
                       mode 'router' (one task asked) or 'all' (every task must succeed).
"""
from __future__ import annotations

import random
from fractions import Fraction as Fr

from vprog import COIN, Event, Site, VInstance, const_prim, dist, table_prim, vseq
from lang import assign, const, copy, ite, sample

T3 = (0, 1, 2)


def _rd(rng, n=3, lo=1, hi=5):
    return dist(*[rng.randint(lo, hi) for _ in range(n)])


def _chain(var, bodies, j=0):
    if j == len(bodies) - 1:
        return bodies[j]
    return ite((var,), (lambda v, _j=j: v == _j), bodies[j], _chain(var, bodies, j + 1), f"route{j}")


def maj3(*xs):
    c = [0, 0, 0]
    for x in xs:
        c[x] += 1
    return max(range(3), key=lambda v: (c[v], -v))


def debate(R, A, mode="adaptive", seed=0):
    rng = random.Random(seed * 101 + 7 * R + A)
    doms = {"s": T3, "maj": T3, "o": (0, 1), "j": tuple(range(R))}
    for a in range(A):
        doms[f"x{a}"] = T3
    prims = {"init": const_prim("init", _rd(rng)), "router": const_prim("router", {r: Fr(1, R) for r in range(R)})}
    cmds = [sample("s", "init")]
    k = 0
    for r in range(R):
        prims[f"gen{r}"] = table_prim(f"gen{r}", {(s,): _rd(rng) for s in T3})
        xs = tuple(f"x{a}" for a in range(A))
        cmds.append(sample("x0", f"gen{r}", "s"))
        for a in range(1, A):
            cmds.append(Site(k, sample(f"x{a}", f"gen{r}", "s"), copy(f"x{a}", "x0"), f"cache{r}_{a}"))
            k += 1
        if mode == "adaptive":
            prims[f"upd{r}"] = table_prim(f"upd{r}", {(s, m): _rd(rng) for s in T3 for m in T3})
            cmds += [assign("maj", xs, maj3, "maj"), sample("s", f"upd{r}", "s", "maj")]
        else:
            doms[f"c{r}"] = T3
            cmds.append(assign(f"c{r}", xs, maj3, f"maj{r}"))
    if mode == "adaptive":
        cmds.append(assign("o", ("s",), lambda s: int(s == 2), "final"))
    elif mode == "all":
        cs = tuple(f"c{r}" for r in range(R))
        cmds.append(assign("o", cs, lambda *c: int(maj3(*c) == 2), "final"))
    else:
        cmds.append(sample("j", "router"))
        cmds.append(_chain("j", [assign("o", (f"c{r}",), lambda c: int(c == 2), f"read{r}") for r in range(R)]))
    return VInstance(f"debate_R{R}_A{A}_{mode}", doms, prims, vseq(*cmds), Event(("o",), lambda o: o == 1),
                     {v: d[0] for v, d in doms.items()}, k)


def mapreduce(n, mode="shards", seed=0):
    rng = random.Random(seed * 103 + n)
    doms = {"q": (0, 1), "r": T3, "o": (0, 1)}
    for i in range(n):
        doms[f"m{i}"] = T3
    prims = {"qd": const_prim("qd", dist(1, 2)), "f": table_prim("f", {(q,): _rd(rng) for q in (0, 1)})}
    cmds = [sample("q", "qd"), sample("r", "f", "q")]
    for i in range(n):
        cmds.append(Site(i, sample(f"m{i}", "f", "q"), copy(f"m{i}", "r"), f"cache{i}"))
    if mode == "shards":
        parts = [tuple(f"m{i}" for i in range(j, min(n, j + 2))) for j in range(0, n, 2)]
    elif mode == "windows":
        parts = [(f"m{j}", f"m{j + 1}") for j in range(n - 1)]
    else:
        parts = [tuple(f"m{i}" for i in range(n))]
    bodies = []
    for p in parts:
        tgt = rng.randrange(3)
        bodies.append(assign("o", p, (lambda *v, _t=tgt: int(maj3(*v) == _t or len(set(v)) == 1)), "reduce"))
    if len(parts) > 1:
        doms["j"] = tuple(range(len(parts)))
        prims["router"] = const_prim("router", {j: Fr(1, len(parts)) for j in range(len(parts))})
        cmds += [sample("j", "router"), _chain("j", bodies)]
    else:
        cmds += bodies
    return VInstance(f"mapreduce_n{n}_{mode}", doms, prims, vseq(*cmds), Event(("o",), lambda o: o == 1),
                     {v: d[0] for v, d in doms.items()}, n)


def retry(T, R, mode="router", seed=0):
    """Task t: a1 ~ gen_t; v1 ~ judge_t(a1) [skip-judge site: v1 := 1]; if v1 then ans := a1 else
       (a2 ~ gen_t [cache site: a2 := a1]; v2 ~ judge_t(a2); if v2 then ans := a2 else (a3 ...)); ok_t := [ans = c_t]."""
    rng = random.Random(seed * 107 + 11 * T + R)
    doms = {"o": (0, 1), "ans": T3, "v": (0, 1)}
    prims = {}
    k = 0
    tasks = []
    for t in range(T):
        prims[f"gen{t}"] = const_prim(f"gen{t}", _rd(rng))
        jt = {}
        for a in T3:
            p = Fr(rng.randint(1, 5), 6)
            jt[(a,)] = {1: p, 0: 1 - p}
        prims[f"judge{t}"] = table_prim(f"judge{t}", jt)
        for r in range(R):
            doms[f"a{t}_{r}"] = T3
        doms[f"ok{t}"] = (0, 1)
        correct = rng.randrange(3)

        # build nested from the last attempt
        inner = copy("ans", f"a{t}_{R - 1}")
        for r in range(R - 2, -1, -1):
            nxt = f"a{t}_{r + 1}"
            draw = Site(-1, sample(nxt, f"gen{t}"), copy(nxt, f"a{t}_{r}"), "cache")   # index fixed below
            body = vseq(draw, sample("v", f"judge{t}", nxt), inner) if r + 1 < R - 1 else vseq(draw, inner)
            inner = ("ITE", r, body)
        tasks.append((t, inner, correct))
    # assign site indices deterministically and materialise the nested ifs
    cmds = []
    for t, inner, correct in tasks:
        cmds.append(sample(f"a{t}_0", f"gen{t}"))
        judge = Site(k, sample("v", f"judge{t}", f"a{t}_0"), const("v", 1), f"skipjudge{t}")
        k += 1
        cmds.append(judge)

        def mat(node, t=t):
            nonlocal k
            if isinstance(node, tuple) and node and node[0] == "ITE":
                _, r, body = node
                cs = []
                for c in body.cmds:
                    if isinstance(c, Site) and c.i == -1:
                        cs.append(Site(k, c.base, c.alt, f"cache{t}_{r + 1}"))
                        k += 1
                    elif isinstance(c, tuple):
                        cs.append(mat(c))
                    else:
                        cs.append(c)
                return ite(("v",), lambda v: v == 1, copy("ans", f"a{t}_{r}"), vseq(*cs), f"accept{t}_{r}")
            return node
        cmds.append(mat(inner) if R > 1 else copy("ans", f"a{t}_0"))
        cmds.append(assign(f"ok{t}", ("ans",), lambda a, _c=correct: int(a == _c), f"check{t}"))
    oks = tuple(f"ok{t}" for t in range(T))
    if mode == "all":
        cmds.append(assign("o", oks, lambda *v: int(all(v)), "all"))
    else:
        doms["u"] = tuple(range(T))
        prims["router"] = const_prim("router", {t: Fr(1, T) for t in range(T)})
        cmds += [sample("u", "router"), _chain("u", [copy("o", f"ok{t}") for t in range(T)])]
    return VInstance(f"retry_T{T}_R{R}_{mode}", doms, prims, vseq(*cmds), Event(("o",), lambda o: o == 1),
                     {v: d[0] for v, d in doms.items()}, k)
