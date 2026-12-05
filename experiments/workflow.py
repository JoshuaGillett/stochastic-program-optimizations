"""
workflow.py -- a parameterised agentic workflow family (not tuned to any method).

triage(k, m, place, skip):
    q ~ intake                         ticket type: 0 = FAQ, 1 = task for the agent loop, 2 = escalate
    [PRE]                              optional hard preprocessing ("retrieve and analyse"), result ctx
    route on q:
      FAQ       ans ~ faq(ctx); o := [ans = 1]
      AGENT     s := initial state (random, or ctx when place = 'upad')
                k adaptive steps:  x ~ gen_j(s);  y ~ gen_j(s)   <- cache site j:  y := x
                                   v ~ judge(x, y)               <- optional generic site k+j: v := 1 (skip judge)
                                   c := v ? x : y;  s ~ upd(s, c)     (the next prompt depends on the choice)
                o := [s = 2]            (place = 'on': o := [s = 2] and POST(s), a hard final validation whose
                                         instance depends on the final state)
      ESCALATE  [ESC] hard handler; o := acc
    event: o = 1

place:  'none'  no hard region            'off'  ESC handler is hard (never on a path with a site)
        'up'    PRE before the router, read only by the FAQ handler
        'upad'  PRE before the router, feeds the agent's initial state (input cone of every site)
        'on'    POST after the agent loop, input = final state (downstream, adaptive input)
Hard regions are #3SAT gadgets on m fair bits (fams.gadget).
"""
from __future__ import annotations

import random
from fractions import Fraction as Fr

from vprog import COIN, Event, Seq, Site, VInstance, const_prim, dist, table_prim, vseq  # noqa: E402
from lang import Skip, assign, const, copy, ite, sample  # noqa: E402
from fams import gadget, random_3cnf  # noqa: E402

Q = (0, 1, 2)


def judge_table():
    tab = {}
    for x in Q:
        for y in Q:
            p1 = Fr(1, 2) + Fr(x - y, 6)
            tab[(x, y)] = {1: p1, 0: 1 - p1}
    return tab


def triage(k, m, place="none", skip=False, seed=0):
    rng = random.Random(1000 * seed + 17 * k + m)
    doms = {"q": Q, "ctx": (0, 1), "ans": (0, 1), "s": Q, "x": Q, "y": Q, "v": (0, 1), "c": Q, "o": (0, 1),
            "acc": (0, 1)}
    prims = {"intake": const_prim("intake", dist(3, 5, 2)), "coin": const_prim("coin", COIN),
             "faq": table_prim("faq", {(0,): dist(2, 3), (1,): dist(1, 4)}),
             "judge": table_prim("judge", judge_table()),
             "init": const_prim("init", dist(3, 2, 1)),
             "upd": table_prim("upd", {(s, c): dist(*[1 + 3 * (t == min(2, max(0, s + c - 1))) + (t == s)
                                                       for t in Q]) for s in Q for c in Q})}
    regions = {}

    def hard(name, out, prefix):
        cl = random_3cnf(m, max(1, int(round(1.5 * m))), rng.randrange(10 ** 6))
        g, gd = gadget(m, cl, out=out, prefix=prefix)
        doms.update(gd)
        return ite((), lambda: True, g, Skip(), name)      # boxed, so that sequencing does not flatten the region

    pre = const("ctx", 1)
    if place in ("up", "upad"):
        pre = hard("PRE", "ctx", "u")
        regions["PRE"] = pre
    faq = vseq(sample("ans", "faq", "ctx"), assign("o", ("ans",), lambda a: int(a == 1), "faq_ok"))
    steps = []
    for j in range(k):
        tab = {(s,): dist(*[rng.randint(1, 4) + (2 if t == s else 0) for t in Q]) for s in Q}
        prims[f"gen{j}"] = table_prim(f"gen{j}", tab)
        jd = sample("v", "judge", "x", "y")
        if skip:
            jd = Site(k + j, jd, const("v", 1), f"skipjudge{j}")
        steps.append(vseq(sample("x", f"gen{j}", "s"),
                          Site(j, sample("y", f"gen{j}", "s"), copy("y", "x"), f"cache{j}"),
                          jd,
                          assign("c", ("v", "x", "y"), lambda v, x, y: x if v == 1 else y, "choose"),
                          sample("s", "upd", "s", "c")))
    s0 = assign("s", ("ctx",), lambda c: c, "seed") if place == "upad" else sample("s", "init")
    if place == "on":
        gs = []
        for sv in Q:
            g = hard(f"POST{sv}", "acc", f"w{sv}_")
            gs.append(g)
        post = ite(("s",), lambda s: s == 0, gs[0], ite(("s",), lambda s: s == 1, gs[1], gs[2]))
        regions["POST"] = post
        fin = vseq(post, assign("o", ("s", "acc"), lambda s, a: int(s == 2 and a == 1), "final_and"))
    else:
        fin = assign("o", ("s",), lambda s: int(s == 2), "final")
    agent = vseq(s0, *steps, fin)
    if place == "off":
        esc = hard("ESC", "acc", "e")
        regions["ESC"] = esc
        esc_h = vseq(esc, copy("o", "acc"))
    else:
        esc_h = vseq(sample("acc", "coin"), copy("o", "acc"))
    prog = vseq(sample("q", "intake"), pre,
                ite(("q",), lambda q: q == 0, faq, ite(("q",), lambda q: q == 1, agent, esc_h)))
    nsites = 2 * k if skip else k
    init = {v: d[0] for v, d in doms.items()}
    return VInstance(f"triage_k{k}_m{m}_{place}{'_skip' if skip else ''}", doms, prims, prog,
                     Event(("o",), lambda o: o == 1), init, nsites, meta={"regions": regions})
