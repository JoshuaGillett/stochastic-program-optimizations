"""
prod.py -- polynomial membership "sigma in H" for fixed |sigma|.

Decides exactly the predicate of static.py:member_restricted (Analysis(P|sigma).member(sigma)) without
enumerating path records.

Reduction: on P|sigma, a path supports sigma iff its lineage R contains
  - the marker g_i of every generic (replacement / skip) site i in sigma, and
  - every LEAF (node of degree 1) of the forest formed by sigma's merge edges.
(Edge separation <=> every degree-1 node is read: an edge's two sides each contain a leaf of the tree, and a leaf
 not in R leaves its own edge unseparated.)  Execution of the sites is implied (a leaf is drawn only if every merge
 on its root path ran; a marker is born only at the site's exit).  So the question is a multi-source reachability
 problem with q <= 2|sigma| demands, each a single cell.

Search: forward over the program, one CARRIER per demand.  A carrier is unborn (-1), a variable index (>= 0), or a
pending implicit-flow token J_d (-(2+d)) of the enclosing `if` at nesting depth d.  Lineage is distributive
(c in taint(v) iff one def-use / implicit-flow chain leads from c to v), so one carrier per cell suffices and all
carriers walk the same syntactic path.  States are sets of carrier tuples; carriers are dropped as soon as their
variable is not taint-live.  Cost <= |P| * (V+2+depth)^q state visits.

Also here:
  exact_plan(tau)      "Delta_I(tau) = 0 for every interpretation I": two carriers,
                       polynomial for EVERY plan size.
  coparticipation()    sound over-approximation of the 'linked' relation (pairs), polynomial.
  keyed caches         vi.meta['keyed'] = {site i: root key}: the site's base draw is merged with the FUNCTION cell
                       of the root (runtime-keyed cache).
"""
from __future__ import annotations

import itertools
from typing import Dict, List, Optional, Tuple

from vprog import Assign, Ite, Sample, Seq, Site, Skip, VInstance, restrict, vlive, vwrites  # noqa: E402
from static import Analysis, is_reuse_shape  # noqa: E402


def _shim(regions_by_id):
    sh = object.__new__(Analysis)
    sh.regions = regions_by_id
    return sh


class Prog:
    """Preprocessed program: merge recognition per Seq (same rule as static.py), cells, taint-liveness."""

    def __init__(self, vi: VInstance, prog, regions: Optional[Dict[str, object]] = None,
                 keyed: Optional[Dict[int, object]] = None):
        self.vi = vi
        self.names = vi.variables()
        self.idx = {n: i for i, n in enumerate(self.names)}
        self.regions = {id(c): name for name, c in (regions or {}).items()}
        self.keyed = keyed or {}
        self.prog = prog if isinstance(prog, Seq) else Seq((prog,))
        self._sh = _shim(self.regions)
        self._rec: Dict[int, list] = {}
        self._live: Dict[Tuple[int, frozenset], frozenset] = {}
        self._keep = []
        self.Lend = frozenset(vi.event.reads)

    # ---------------------------------------------------------------- recognition
    def seq_kinds(self, c: Seq):
        """For each position: ('merge', site, child_key, root_key) or None."""
        r = self._rec.get(id(c))
        if r is not None:
            return r
        out = []
        for j, d in enumerate(c.cmds):
            kind = None
            if isinstance(d, Site) and id(d) not in self.regions:
                if d.i in self.keyed and isinstance(d.base, Sample):
                    kind = ("merge", d, ("y", id(d)), self.keyed[d.i])
                elif is_reuse_shape(d):
                    root = Analysis.find_root(self._sh, c.cmds, j)
                    if root is not None:
                        kind = ("merge", d, ("y", id(d)), root[0])
            out.append(kind)
        self._rec[id(c)] = out
        self._keep.append(c)
        return out

    def is_keyed(self, c) -> bool:
        """Runtime-keyed cache sites are function-cell merges wherever they occur (no Seq-local root pattern)."""
        return isinstance(c, Site) and c.i in self.keyed and isinstance(c.base, Sample) and id(c) not in self.regions

    def occurrences(self, sigma: int):
        """site i -> list of ('merge', child, root) | ('gen',) occurrences in self.prog."""
        occ: Dict[int, list] = {}

        def go(c):
            if isinstance(c, (Skip, Assign, Sample)) or id(c) in self.regions:
                return
            if isinstance(c, Seq):
                kinds = self.seq_kinds(c)
                for d, kd in zip(c.cmds, kinds):
                    if kd is not None:
                        occ.setdefault(d.i, []).append(("merge", kd[2], kd[3]))
                    else:
                        go(d)
                return
            if isinstance(c, Ite):
                go(c.then)
                go(c.else_)
                return
            if isinstance(c, Site) and self.is_keyed(c):
                occ.setdefault(c.i, []).append(("merge", ("y", id(c)), self.keyed[c.i]))
                return
            if isinstance(c, Site):
                occ.setdefault(c.i, []).append(("gen",))
                go(c.base)
                go(c.alt)
                return
            raise TypeError(c)
        go(self.prog)
        return occ

    # ---------------------------------------------------------------- taint-liveness (mirrors the transfer functions)
    def live(self, c, L: frozenset) -> frozenset:
        key = (id(c), L)
        r = self._live.get(key)
        if r is not None:
            return r
        if isinstance(c, Skip):
            r = L
        elif id(c) in self.regions:
            W = vwrites(c)
            r = (L - W) | vlive(c, frozenset(W)) if (W & L) else L
        elif isinstance(c, Assign):
            r = (L - {c.x}) | frozenset(c.reads) if c.x in L else L
        elif isinstance(c, Sample):
            r = (L - {c.x}) | frozenset(c.args) if c.x in L else L
        elif isinstance(c, Seq):
            kinds = self.seq_kinds(c)
            r = L
            for d, kd in zip(reversed(c.cmds), reversed(kinds)):
                r = self.live(d.base if kd is not None else d, r)
        elif isinstance(c, Ite):
            r = self.live(c.then, L) | self.live(c.else_, L)
            if vwrites(c) & L:
                r = r | frozenset(c.reads)
        elif isinstance(c, Site) and self.is_keyed(c):
            r = self.live(c.base, L)
        elif isinstance(c, Site):
            r = self.live(c.base, L) | self.live(c.alt, L)
        else:
            raise TypeError(c)
        self._live[key] = r
        self._keep.append(c)
        return r


class Search:
    """One forward product search for a fixed demand list."""

    def __init__(self, pg: Prog, cell_dem: Dict[object, int], gen_dem: Dict[int, int], q: int,
                 budget: Optional[int] = None):
        self.pg = pg
        self.idx = pg.idx
        self.cell_dem = cell_dem          # cell key -> carrier index (forced birth at the cell's statement)
        self.gen_dem = gen_dem            # site i -> carrier index (born at the site's exit, into its writes)
        self.q = q
        self.work = 0
        self.peak = 0
        self.budget = budget

    def charge(self, S):
        self.work += len(S)
        if len(S) > self.peak:
            self.peak = len(S)
        if self.budget is not None and self.work > self.budget:
            raise RuntimeError("budget")

    def _move(self, S, x, reads, Lmask, born=None):
        """x := e(reads) (born: carrier index whose cell is drawn here, forced into x)."""
        out = set()
        xi = self.idx[x]
        xl = Lmask[xi]
        rd = {self.idx[r] for r in reads}
        for st in S:
            opts = []
            ok = True
            for j, v in enumerate(st):
                if j == born:
                    if not xl or v != -1:
                        ok = False
                        break
                    opts.append((xi,))
                    continue
                if v < 0:
                    opts.append((v,))
                    continue
                o = []
                if v != xi and Lmask[v]:
                    o.append(v)
                if v in rd and xl:
                    o.append(xi)
                if not o:
                    ok = False
                    break
                opts.append(o)
            if ok:
                out.update(itertools.product(*opts))
        return out

    def mask(self, L):
        return [n in L for n in self.pg.names]

    def run(self, c, S, L: frozenset, depth: int):
        if not S:
            return S
        pg = self.pg
        self.charge(S)
        if isinstance(c, Skip):
            return S
        if id(c) in pg.regions:
            W = vwrites(c)
            inp = {self.idx[v] for v in vlive(c, frozenset(W))}
            Wl = [self.idx[w] for w in sorted(W) if w in L]
            Wi = {self.idx[w] for w in W}
            Lm = self.mask(L)
            born = self.cell_dem.get(("R", pg.regions[id(c)]))
            out = set()
            for st in S:
                opts = []
                ok = True
                for j, v in enumerate(st):
                    if j == born and v == -1:
                        o = list(Wl)
                    elif v < 0:
                        o = [v]
                    else:
                        o = []
                        if v not in Wi and Lm[v]:
                            o.append(v)
                        if v in inp:
                            o.extend(Wl)
                    if not o:
                        ok = False
                        break
                    opts.append(o)
                if ok:
                    out.update(itertools.product(*opts))
            return out
        if isinstance(c, Assign):
            return self._move(S, c.x, c.reads, self.mask(L))
        if isinstance(c, Sample):
            return self._move(S, c.x, c.args, self.mask(L), self.cell_dem.get(("s", id(c))))
        if isinstance(c, Seq):
            kinds = pg.seq_kinds(c)
            n = len(c.cmds)
            Ls = [None] * n
            cur = L
            for j in range(n - 1, -1, -1):
                Ls[j] = cur
                d = c.cmds[j]
                cur = pg.live(d.base if kinds[j] is not None else d, cur)
            for j, d in enumerate(c.cmds):
                kd = kinds[j]
                if kd is not None:
                    b = d.base
                    S = self._move(S, b.x, b.args, self.mask(Ls[j]), self.cell_dem.get(kd[2]))
                else:
                    S = self.run(d, S, Ls[j], depth)
                if not S:
                    return S
            return S
        if isinstance(c, Ite):
            W = vwrites(c)
            Wl = [self.idx[w] for w in sorted(W) if w in L]
            J = -(2 + depth)
            rd = {self.idx[r] for r in c.reads}
            if Wl and rd:
                S2 = set()
                for st in S:
                    opts = [((v, J) if (v >= 0 and v in rd) else (v,)) for v in st]
                    S2.update(itertools.product(*opts))
            else:
                S2 = S
            out = self.run(c.then, S2, L, depth + 1) | self.run(c.else_, S2, L, depth + 1)
            if Wl and rd:
                res = set()
                for st in out:
                    if J in st:
                        opts = [(Wl if v == J else (v,)) for v in st]
                        res.update(itertools.product(*opts))
                    else:
                        res.add(st)
                out = res
            return out
        if isinstance(c, Site) and pg.is_keyed(c):
            b = c.base
            return self._move(S, b.x, b.args, self.mask(L), self.cell_dem.get(("y", id(c))))
        if isinstance(c, Site):                   # generic site (not a recognised merge): marker born at exit
            out = self.run(c.base, S, L, depth) | self.run(c.alt, S, L, depth)
            j = self.gen_dem.get(c.i)
            if j is None:
                return out
            Wl = [self.idx[w] for w in sorted(vwrites(c)) if w in L]
            res = set()
            for st in out:
                if st[j] == -1:
                    for w in Wl:
                        res.add(st[:j] + (w,) + st[j + 1:])
                else:
                    res.add(st)
            return res
        raise TypeError(c)

    def accepts(self) -> bool:
        S = {(-1,) * self.q}
        S = self.run(self.pg.prog, S, self.pg.Lend, 0)
        # Every carrier must end in a variable the observable reads. Accepting any born carrier
        # also accepted carriers left in dead variables at the end of a path, a strict superset of H.
        ok = {self.idx[n] for n in self.pg.Lend}
        return any(all(v in ok for v in st) for st in S)


def forest_leaves(edges: List[Tuple[object, object]]) -> List[object]:
    deg: Dict[object, int] = {}
    for a, b in edges:
        deg[a] = deg.get(a, 0) + 1
        deg[b] = deg.get(b, 0) + 1
    return sorted((v for v, d in deg.items() if d == 1), key=repr)


class Prod:
    """sigma in H by the product search on P|sigma (one search per occurrence choice; usually exactly one)."""

    def __init__(self, vi: VInstance, regions: Optional[Dict[str, object]] = None, budget: Optional[int] = None,
                 keyed: Optional[Dict[int, object]] = None):
        self.vi = vi
        self.regions = regions
        self.keyed = keyed if keyed is not None else vi.meta.get("keyed") if vi.meta else None
        self.budget = budget
        self.work = 0
        self.peak = 0
        self.searches = 0

    def program(self, sigma: int) -> Prog:
        prog = restrict(self.vi.prog, sigma)
        return Prog(self.vi, prog, self.regions, self.keyed)

    def member(self, sigma: int) -> bool:
        pg = self.program(sigma)
        occ = pg.occurrences(sigma)
        sites = [i for i in range(self.vi.k) if (sigma >> i) & 1]
        if any(i not in occ for i in sites):
            return False
        for choice in itertools.product(*[occ[i] for i in sites]):
            edges, gens = [], []
            for i, o in zip(sites, choice):
                if o[0] == "merge":
                    edges.append((o[1], o[2]))
                else:
                    gens.append(i)
            if self.check(pg, edges, gens):
                return True
        return False

    def check(self, pg: Prog, edges, gens) -> bool:
        leaves = forest_leaves(edges)
        cell_dem = {c: j for j, c in enumerate(leaves)}
        gen_dem = {i: len(leaves) + t for t, i in enumerate(sorted(set(gens)))}
        if any(c[0] == "v" for c in leaves):      # virtual (never drawn) cache root is a leaf: cannot be read
            return False
        s = Search(pg, cell_dem, gen_dem, len(cell_dem) + len(gen_dem), self.budget)
        try:
            return s.accepts()
        finally:
            self.searches += 1
            self.work += s.work
            self.peak = max(self.peak, s.peak)

    def H(self, max_order: Optional[int] = None) -> set:
        k = self.vi.k
        r = k if max_order is None else min(max_order, k)
        out = set()
        for o in range(1, r + 1):
            for comb in itertools.combinations(range(k), o):
                m = 0
                for i in comb:
                    m |= 1 << i
                if self.member(m):
                    out.add(m)
        return out


# ====================================================================================== plan exactness


class PlanCheck:
    """Delta_I(tau) = 0 for every I  <=>  no nonempty sigma <= tau in H  <=>  on P|tau no path has
       (a) an executed generic site i in tau with g_i in R, or (b) two distinct R-cells joined by tau's merges.
    Two carriers, labelled by the tau-class (tree) of the cell they were born at: polynomial in |P| for every tau."""

    def __init__(self, vi: VInstance, regions=None, keyed=None):
        self.vi = vi
        self.regions = regions
        self.keyed = keyed if keyed is not None else (vi.meta.get("keyed") if vi.meta else None)
        self.work = 0

    def exact(self, tau: int) -> bool:
        if tau == 0:
            return True
        pg = Prog(self.vi, restrict(self.vi.prog, tau), self.regions, self.keyed)
        occ = pg.occurrences(tau)
        # union-find over cells joined by tau's merge edges (all occurrences: exclusive occurrences never co-execute,
        # and a joined pair needs both cells drawn, which forces the occurrences on its tree path)
        par: Dict[object, object] = {}

        def find(a):
            while par.get(a, a) != a:
                a = par[a]
            return a
        gens = set()
        for i, lst in occ.items():
            for o in lst:
                if o[0] == "merge":
                    a, b = find(o[1]), find(o[2])
                    if a != b:
                        par[a] = b
                else:
                    gens.add(i)
        # (a) one carrier: some generic site's marker reaches R
        for i in sorted(gens):
            s = Search(pg, {}, {i: 0}, 1)
            ok = s.accepts()
            self.work += s.work
            if ok:
                return False
        # (b) two carriers born at distinct cells of one tau-class
        classes: Dict[object, list] = {}
        for c in list(par):
            classes.setdefault(find(c), []).append(c)
        for r, members in classes.items():
            cells = sorted(set(members) | {r}, key=repr)
            cells = [c for c in cells if c[0] != "v"]
            if len(cells) < 2:
                continue
            if PairSearch(pg, set(cells)).accepts(self):
                return False
        return True


class PairSearch(Search):
    """Two carriers; each may be born at any cell of `cells` (distinct cells; birth optional)."""

    def __init__(self, pg: Prog, cells: set):
        super().__init__(pg, {}, {}, 4)
        self.cells = cells
        # state: (carrier1, carrier2, born1_id, born2_id) -- birth ids only to enforce distinctness
        self.ids = {c: t for t, c in enumerate(sorted(cells, key=repr))}

    def _move(self, S, x, reads, Lmask, born=None):
        xi = self.idx[x]
        xl = Lmask[xi]
        rd = {self.idx[r] for r in reads}
        out = set()
        for st in S:
            a, b, ia, ib = st
            opts = []
            ok = True
            for v in (a, b):
                if v < 0:
                    opts.append((v,))
                    continue
                o = []
                if v != xi and Lmask[v]:
                    o.append(v)
                if v in rd and xl:
                    o.append(xi)
                if not o:
                    ok = False
                    break
                opts.append(o)
            if not ok:
                continue
            for na, nb in itertools.product(*opts):
                out.add((na, nb, ia, ib))
                if born is not None and xl:
                    if na == -1 and ib != born:
                        out.add((xi, nb, born, ib))
                    if nb == -1 and ia != born:
                        out.add((na, xi, ia, born))
        return out

    def run(self, c, S, L, depth):
        if isinstance(c, Sample):
            self.charge(S)
            key = ("s", id(c))
            return self._move(S, c.x, c.args, self.mask(L), self.ids.get(key))
        if isinstance(c, Seq):
            pg = self.pg
            kinds = pg.seq_kinds(c)
            n = len(c.cmds)
            Ls = [None] * n
            cur = L
            for j in range(n - 1, -1, -1):
                Ls[j] = cur
                d = c.cmds[j]
                cur = pg.live(d.base if kinds[j] is not None else d, cur)
            for j, d in enumerate(c.cmds):
                kd = kinds[j]
                if kd is not None:
                    self.charge(S)
                    b = d.base
                    S = self._move(S, b.x, b.args, self.mask(Ls[j]), self.ids.get(kd[2]))
                else:
                    S = self.run(d, S, Ls[j], depth)
                if not S:
                    return S
            return S
        if id(c) in self.pg.regions:
            # regions: the pair carriers pass through as in Search; a region cell is never a merge endpoint
            self.charge(S)
            W = vwrites(c)
            inp = {self.idx[v] for v in vlive(c, frozenset(W))}
            Wl = [self.idx[w] for w in sorted(W) if w in L]
            Wi = {self.idx[w] for w in W}
            Lm = self.mask(L)
            out = set()
            for a, b, ia, ib in S:
                opts = []
                ok = True
                for v in (a, b):
                    if v < 0:
                        o = [v]
                    else:
                        o = ([v] if (v not in Wi and Lm[v]) else []) + (Wl if v in inp else [])
                    if not o:
                        ok = False
                        break
                    opts.append(o)
                if ok:
                    for na, nb in itertools.product(*opts):
                        out.add((na, nb, ia, ib))
            return out
        if isinstance(c, Ite):
            self.charge(S)
            W = vwrites(c)
            Wl = [self.idx[w] for w in sorted(W) if w in L]
            J = -(2 + depth)
            rd = {self.idx[r] for r in c.reads}
            S2 = set()
            for a, b, ia, ib in S:
                oa = (a, J) if (a >= 0 and a in rd and Wl) else (a,)
                ob = (b, J) if (b >= 0 and b in rd and Wl) else (b,)
                for na in oa:
                    for nb in ob:
                        S2.add((na, nb, ia, ib))
            out = self.run(c.then, S2, L, depth + 1) | self.run(c.else_, S2, L, depth + 1)
            res = set()
            for a, b, ia, ib in out:
                oa = Wl if a == J else (a,)
                ob = Wl if b == J else (b,)
                for na in oa:
                    for nb in ob:
                        res.add((na, nb, ia, ib))
            return res
        if isinstance(c, Site) and self.pg.is_keyed(c):
            self.charge(S)
            b = c.base
            return self._move(S, b.x, b.args, self.mask(L), self.ids.get(("y", id(c))))
        if isinstance(c, Site):
            self.charge(S)
            return self.run(c.base, S, L, depth) | self.run(c.alt, S, L, depth)
        return super().run(c, S, L, depth)

    def accepts(self, owner=None) -> bool:
        S = {(-1, -1, -1, -1)}
        S = self.run(self.pg.prog, S, self.pg.Lend, 0)
        if owner is not None:
            owner.work += self.work
        ok = {self.idx[n] for n in self.pg.Lend}     # as in Search.accepts
        return any(a in ok and b in ok for a, b, _, _ in S)


# ====================================================================================== linkage

def coparticipation(vi: VInstance, regions=None, keyed=None) -> set:
    """Sound over-approximation of 'i and j are linked' (some member of H contains both), as a set of pair masks.
    i participates on a path of P (all sites present) if: generic -> g_i in R; merge -> both sides of its edge in the
    EXECUTED merge forest contain an R-cell (computed per pair with the product search on the forest of {i, j} plus
    the other executed merges: here approximated by sigma = {i, j} with every other site kept as a site, i.e. the
    pair's own edges plus the leaves of the full forest are NOT required).  Implementation: i ~ j iff some path of P
    has both i and j participating, where participation of a merge is taken w.r.t. the forest of ALL merge sites
    (each side must contain a read cell)."""
    k = vi.k
    full = (1 << k) - 1
    pg = Prog(vi, vi.prog, regions, keyed if keyed is not None else (vi.meta.get("keyed") if vi.meta else None))
    occ = pg.occurrences(full)
    out = set()
    for i in range(k):
        for j in range(i + 1, k):
            if _copart(pg, occ, i, j):
                out.add((1 << i) | (1 << j))
    return out


def _copart(pg, occ, i, j) -> bool:
    """exists a path where i and j both participate. For merges: some cell on each side of the edge (sides in the
    forest of all merge occurrences) is read. Enumerates one witness cell per side (polynomially many choices)."""
    edges = []
    for s, lst in occ.items():
        for o in lst:
            if o[0] == "merge":
                edges.append((s, o[1], o[2]))
    adj: Dict[object, list] = {}
    for s, a, b in edges:
        adj.setdefault(a, []).append((b, s))
        adj.setdefault(b, []).append((a, s))

    def sides(site_occ):
        _, a, b = site_occ

        def comp(start, banned):
            seen = {start}
            st = [start]
            while st:
                u = st.pop()
                for v, s in adj.get(u, []):
                    if (u, v) in banned or (v, u) in banned:
                        continue
                    if v not in seen:
                        seen.add(v)
                        st.append(v)
            return [c for c in seen if c[0] != "v"]
        ban = {(a, b)}
        return comp(a, ban), comp(b, ban)

    def options(s):
        res = []
        for o in occ.get(s, []):
            if o[0] == "merge":
                A, B = sides(("m", o[1], o[2]))
                res.append([("cells", A, B)])
            else:
                res.append([("gen", s)])
        return [r[0] for r in res]
    for oi in options(i):
        for oj in options(j):
            dems = []
            gens = []
            for o in (oi, oj):
                if o[0] == "gen":
                    gens.append(o[1])
                else:
                    dems.append(o[1])
                    dems.append(o[2])
            for pick in itertools.product(*dems):
                cells = sorted(set(pick), key=repr)
                cell_dem = {c: t for t, c in enumerate(cells)}
                gen_dem = {g: len(cells) + t for t, g in enumerate(sorted(set(gens)))}
                if Search(pg, cell_dem, gen_dem, len(cell_dem) + len(gen_dem)).accepts():
                    return True
    return False
