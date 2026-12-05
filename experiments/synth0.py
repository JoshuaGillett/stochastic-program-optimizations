"""
synth0.py -- synthesis without inference.

  demand_structure(vi)    merge forest (site -> child, root), co-read cell pairs (two-carrier search per pair),
                          generic sites whose marker reaches the observable.  Polynomial.
  exact_by_demands        tau exact <=> no relevant generic site in tau and no co-read pair joined by tau's merges
  best_exact_brute        DFS over the (down-closed) family of exact plans with any exactness oracle; exponential
  chain_stab              a tree that is a path: keep a set of edges cutting no demand interval = complement of a
                          minimum-weight interval stabbing set; exact DP, O(m^2 + |demands|)
  mwis_exact / vc_2approx stars with unread centre: kept leaves = independent set in the co-read conflict graph;
                          exact branch and bound (exponential worst case); Bar-Yehuda--Even local ratio gives
                          forgone savings <= 2 OPT_forgone (no guarantee on kept savings)
  best_exact_structured   per tree: path -> chain_stab, star -> mwis_exact, else brute force over the tree's edges
  components / eps        linked components and the additive decomposition of prices
"""
from __future__ import annotations

import itertools
from fractions import Fraction as Fr
from typing import Dict, List, Tuple

from prod import Prog, Search
from vprog import VInstance


def demand_structure(vi: VInstance):
    k = vi.k
    pg = Prog(vi, vi.prog)
    occ = pg.occurrences((1 << k) - 1)
    edges = {}
    gens = []
    for i, lst in occ.items():
        if len(lst) != 1:
            raise ValueError("site with several occurrences: use PlanCheck")
        o = lst[0]
        if o[0] == "merge":
            edges[i] = (o[1], o[2])
        else:
            gens.append(i)
    relevant = set()
    for i in gens:
        if Search(pg, {}, {i: 0}, 1).accepts():
            relevant.add(i)
    cells = sorted({c for e in edges.values() for c in e if c[0] != "v"}, key=repr)
    coread = set()
    nsearch = 0
    for a, b in itertools.combinations(cells, 2):
        nsearch += 1
        if Search(pg, {a: 0, b: 1}, {}, 2).accepts():
            coread.add(frozenset((a, b)))
    return dict(edges=edges, gens=gens, relevant=relevant, cells=cells, coread=coread, searches=nsearch)


def exact_by_demands(ds, tau: int) -> bool:
    if any((tau >> i) & 1 for i in ds["relevant"]):
        return False
    par = {}

    def f(a):
        while par.get(a, a) != a:
            a = par[a]
        return a
    for i, (c, r) in ds["edges"].items():
        if (tau >> i) & 1:
            par[f(c)] = f(r)
    return not any(f(a) == f(b) for a, b in (tuple(p) for p in ds["coread"]))


def best_exact_brute(k: int, exact, w: List[int]):
    best = [0, 0]
    calls = [0]

    def dfs(j, tau, val):
        if val > best[0]:
            best[0], best[1] = val, tau
        if val + sum(w[j:]) <= best[0]:
            return
        for i in range(j, k):
            t2 = tau | (1 << i)
            calls[0] += 1
            if exact(t2):
                dfs(i + 1, t2, val + w[i])
    dfs(0, 0, 0)
    return best[0], best[1], calls[0]


# ------------------------------------------------------------------------------------------ structure

def trees(ds):
    adj: Dict[object, list] = {}
    for i, (c, r) in ds["edges"].items():
        adj.setdefault(c, []).append((r, i))
        adj.setdefault(r, []).append((c, i))
    seen = set()
    out = []
    for v in adj:
        if v in seen:
            continue
        comp, st, es = {v}, [v], set()
        while st:
            u = st.pop()
            for x, i in adj[u]:
                es.add(i)
                if x not in comp:
                    comp.add(x)
                    st.append(x)
        seen |= comp
        out.append((comp, es, adj))
    return out


def chain_stab(order: List[object], eidx: List[int], demands: List[Tuple[int, int]], w: List[int]):
    """order: cells along the path, eidx[p] = site of the edge between order[p] and order[p+1].
    demands: (a, b) positions with a < b; each needs some edge in [a, b-1] removed.  Min-weight removal by DP over
    the position of the last removed edge.  Returns (kept weight, kept mask)."""
    m = len(eidx)
    iv = [(a, b - 1) for a, b in demands]
    INF = float("inf")
    # dp[p] = min cost of a removal set whose last removed edge is p and which stabs every interval ending before p
    dp = [INF] * m
    prv = [None] * m
    for p in range(m):
        # previous removed edge q (or none): no interval strictly between q and p
        cands = [(-1, 0)] + [(q, dp[q]) for q in range(p)]
        for q, cost in cands:
            if cost == INF:
                continue
            if any(l > q and r < p for l, r in iv):
                continue
            c = cost + w[eidx[p]]
            if c < dp[p]:
                dp[p], prv[p] = c, q
    best, last = (0, -1) if not any(True for _ in iv) else (INF, None)
    for p in range(m):
        if dp[p] < INF and not any(l > p for l, r in iv) and dp[p] < best:
            best, last = dp[p], p
    removed = set()
    p = last
    while p is not None and p >= 0:
        removed.add(eidx[p])
        p = prv[p]
    kept = 0
    for i in eidx:
        if i not in removed:
            kept |= 1 << i
    return sum(w[i] for i in eidx) - best, kept


def mwis_exact(nodes: List[int], conflict: set, w: List[int]):
    nodes = sorted(nodes, key=lambda i: -w[i])
    nb = {i: {j for j in nodes if frozenset((i, j)) in conflict} for i in nodes}
    best = [0, 0]

    def bb(cand, val, mask):
        if val > best[0]:
            best[0], best[1] = val, mask
        if not cand or val + sum(w[i] for i in cand) <= best[0]:
            return
        i = cand[0]
        bb([j for j in cand[1:] if j not in nb[i]], val + w[i], mask | (1 << i))
        bb(cand[1:], val, mask)
    bb(nodes, 0, 0)
    return best[0], best[1]


def vc_2approx(nodes: List[int], conflict: set, w: List[int]):
    """Bar-Yehuda--Even local ratio on the conflict graph: cover C with w(C) <= 2 min cover; keep nodes - C."""
    res = {i: Fr(w[i]) for i in nodes}
    for e in conflict:
        a, b = tuple(e)
        if a in res and b in res:
            d = min(res[a], res[b])
            res[a] -= d
            res[b] -= d
    cover = {i for i in nodes if res[i] == 0}
    kept = 0
    for i in nodes:
        if i not in cover:
            kept |= 1 << i
    return sum(w[i] for i in nodes if i not in cover), kept


def best_exact_structured(ds, w: List[int]):
    """Returns (kept weight, plan, method per tree, approx kept weight from the 2-approx on stars)."""
    total, plan, methods, approx = 0, 0, [], 0
    for i in ds["gens"]:
        if i not in ds["relevant"]:
            total += w[i]
            plan |= 1 << i
            approx += w[i]
    coread = ds["coread"]
    for comp, es, adj in trees(ds):
        es = sorted(es)
        deg = {v: len(adj[v]) for v in comp}
        dem = [tuple(p) for p in coread if set(p) <= comp]
        if all(d <= 2 for d in deg.values()):                     # path
            ends = [v for v in comp if deg[v] == 1]
            order, eidx = [ends[0]], []
            prev = None
            while len(order) < len(comp):
                u = order[-1]
                for x, i in adj[u]:
                    if x != prev and x not in order:
                        order.append(x)
                        eidx.append(i)
                        prev = u
                        break
            pos = {v: p for p, v in enumerate(order)}
            ivs = [tuple(sorted((pos[a], pos[b]))) for a, b in dem]
            val, kept = chain_stab(order, eidx, ivs, w)
            methods.append("chain-DP")
            total += val
            plan |= kept
            approx += val
            continue
        centre = [v for v in comp if deg[v] == len(comp) - 1]
        if centre and all(ds["edges"][i][1] == centre[0] for i in es):   # star, edges child -> centre
            c = centre[0]
            leaf_of = {ds["edges"][i][0]: i for i in es}
            allowed = [i for i in es if frozenset((ds["edges"][i][0], c)) not in coread]
            conf = {frozenset((leaf_of[a], leaf_of[b])) for a, b in dem if a in leaf_of and b in leaf_of}
            val, kept = mwis_exact(allowed, conf, w)
            aval, _ = vc_2approx(allowed, conf, w)
            methods.append("star-MWIS")
            total += val
            plan |= kept
            approx += aval
            continue
        # general tree: brute force over its edges
        best = (0, 0)
        for r in range(len(es), -1, -1):
            for comb in itertools.combinations(es, r):
                t = 0
                for i in comb:
                    t |= 1 << i
                if exact_by_demands(dict(ds, relevant=set()), t):
                    v = sum(w[i] for i in comb)
                    if v > best[0]:
                        best = (v, t)
        methods.append("tree-brute")
        total += best[0]
        plan |= best[1]
        approx += best[0]
    return total, plan, methods, approx


# ------------------------------------------------------------------------------------------ components

def components_from_pairs(k: int, pairs, active: set):
    par = list(range(k))

    def f(a):
        while par[a] != a:
            a = par[a]
        return a
    for m in pairs:
        b = [i for i in range(k) if (m >> i) & 1]
        par[f(b[0])] = f(b[1])
    comps: Dict[int, int] = {}
    for i in range(k):
        comps[f(i)] = comps.get(f(i), 0) | (1 << i)
    return [c for c in comps.values() if c & sum(1 << i for i in active)], \
           [c for c in comps.values() if not (c & sum(1 << i for i in active))]


def eps_frontier(comp_prices: List[Dict[int, Fr]], comp_masks: List[int], w: List[int], eps: Fr):
    """Delta additive over components: combine per-component (savings, min price) frontiers. Exact."""
    front = {0: (Fr(0), 0)}                     # savings -> (min price, plan)
    for C, prices in zip(comp_masks, comp_prices):
        local: Dict[int, Tuple[Fr, int]] = {}
        sub = C
        while True:
            s = sum(w[i] for i in range(len(w)) if (sub >> i) & 1)
            d = prices[sub]
            if s not in local or d < local[s][0]:
                local[s] = (d, sub)
            if sub == 0:
                break
            sub = (sub - 1) & C
        new = {}
        for s1, (d1, p1) in front.items():
            for s2, (d2, p2) in local.items():
                s, d = s1 + s2, d1 + d2
                if s not in new or d < new[s][0]:
                    new[s] = (d, p1 | p2)
        front = new
    ok = [(s, d, p) for s, (d, p) in front.items() if d <= eps]
    return max(ok, key=lambda x: x[0])
