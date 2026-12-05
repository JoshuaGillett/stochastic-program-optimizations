"""
static.py -- static discovery of the interaction / dependence structure of plan prices.

Input: a variational program (vprog.py) and, optionally, a set of site-free REGIONS (command
objects, identified by identity).  No primitive table, expression or guard is ever evaluated: the analysis sees
only reads, writes and the shape of the sites.

Abstract domain (path-sensitive lineage).  A *cell* is one of
  - a plain `Sample` statement (its tape cell),
  - the base draw of a reuse site (the "child" cell of the merge edge),
  - a marker g_i for a generic site i (its difference lives on the variables written by either alternative),
  - a region (one macro cell: out := omega_R(in)).
A path state is (taint, A, edges): taint[v] = set of cells the value of v may depend on along this path, A = the
generic sites whose ALTERNATIVE the path takes, edges = the reuse sites executed on the path with their
(child cell, root cell).  Reuse sites are always walked through their base (tape view: plan tau runs the base
program on a merged tape).  Implicit flows: at the exit of an `Ite`, every variable written by either arm also
receives the taint of the guard.  States are kept as an antichain under the dominance order
(smaller A, equal edges, pointwise larger taints), which preserves every query below (they are monotone).

A *record* is a final (A, edges, R) with R = taint of the event's reads.  Record rho SUPPORTS sigma iff
  (1) A <= sigma;
  (2) every generic i in sigma has g_i in R;
  (3) every reuse i in sigma is executed on the path, and in the forest formed by the merge edges of sigma every
      edge has an R-cell on its child side and an R-cell on its root side.
H = { sigma != 0 : some record supports sigma }.   Soundness: fhat(sigma) != 0 implies sigma in H.
Dep(sigma) = union of R over the records that support sigma (cells / regions the coefficient may depend on).
"""
from __future__ import annotations

from typing import Dict, List, Optional, Tuple

from vprog import (Assign, Ite, Sample, Seq, Site, Skip, VInstance, vlive, vwrites)  # noqa: E402


def is_reuse_shape(c) -> bool:
    return (isinstance(c, Site) and isinstance(c.base, Sample) and isinstance(c.alt, Assign)
            and c.alt.name == "copy" and len(c.alt.reads) == 1 and c.alt.x == c.base.x
            and c.alt.reads[0] != c.base.x and c.base.x not in c.base.args
            and c.alt.reads[0] not in c.base.args)


class Analysis:
    def __init__(self, vi: VInstance, regions: Optional[Dict[str, object]] = None, copy_aware: bool = True,
                 max_states: int = 200000):
        self.vi = vi
        self.names = vi.variables()
        self.idx = {n: i for i, n in enumerate(self.names)}
        self.regions = {id(c): name for name, c in (regions or {}).items()}
        self._region_objs = dict(regions or {})
        self.copy_aware = copy_aware
        self.max_states = max_states
        self.cells: Dict[object, int] = {}        # key -> dense index
        self.cell_keys: List[object] = []
        self.cell_stmt: Dict[int, object] = {}
        self.reuse_root: Dict[int, Optional[object]] = {}   # id(site occurrence) -> root cell key or None
        self._keep = []
        self.peak = 0
        self.records = self._run()

    # ------------------------------------------------------------------ cells
    def cell(self, key, stmt=None) -> int:
        c = self.cells.get(key)
        if c is None:
            c = len(self.cell_keys)
            self.cells[key] = c
            self.cell_keys.append(key)
            if stmt is not None:
                self.cell_stmt[c] = stmt
                self._keep.append(stmt)
        return c

    def gcell(self, i) -> int:
        return self.cell(("g", i))

    # ------------------------------------------------------------------ reuse recognition (per Seq)
    def find_root(self, cmds, j):
        """Root cell key of the reuse-shaped site cmds[j], or None if the tape-merge pattern is not established:
        the nearest earlier statement of the same Seq writing x or an argument must be `x ~ f(args)` itself (a
        plain Sample, or a recognised reuse site whose base is that draw)."""
        s = cmds[j]
        x = s.alt.reads[0]
        prim, args = s.base.prim, s.base.args
        watch = set(args) | {x}
        for t in range(j - 1, -1, -1):
            d = cmds[t]
            if id(d) in self.regions:
                if vwrites(d) & watch:
                    return None
                continue
            w = vwrites(d)
            if not (w & watch):
                continue
            if isinstance(d, Sample) and d.x == x and d.prim == prim and d.args == args and x not in args:
                return ("s", id(d)), d
            if is_reuse_shape(d) and d.base.x == x and d.base.prim == prim and d.base.args == args:
                r = self.find_root(cmds, t)
                if r is not None:
                    return ("y", id(d)), d
            return None
        return None

    # ------------------------------------------------------------------ walk
    def _prune(self, states):
        # states: list of (taint tuple, A, edges tuple)
        uniq = list(dict.fromkeys(states))
        if len(uniq) > self.peak:
            self.peak = len(uniq)
        if len(uniq) > self.max_states:
            raise RuntimeError("too many path states")
        if len(uniq) <= 1:
            return uniq
        groups: Dict[tuple, list] = {}
        for s in uniq:
            groups.setdefault(s[2], []).append(s)
        out = []
        for g in groups.values():
            g.sort(key=lambda s: (bin(s[1]).count("1"), -sum(bin(t).count("1") for t in s[0])))
            kept = []
            for s in g:
                dom = False
                for q in kept:
                    if (q[1] & ~s[1]) == 0 and all((b & ~a) == 0 for a, b in zip(q[0], s[0])):
                        dom = True
                        break
                if not dom:
                    kept.append(s)
            out.extend(kept)
        return out

    def walk(self, c, states):
        if not states:
            return states
        idx = self.idx
        if isinstance(c, Skip):
            return states
        if id(c) in self.regions:
            cid = self.cell(("R", self.regions[id(c)]), c)
            W = vwrites(c)
            inp = vlive(c, frozenset(W))
            out = []
            for taint, A, edges in states:
                t = 1 << cid
                for v in inp:
                    t |= taint[idx[v]]
                tl = list(taint)
                for w in W:
                    tl[idx[w]] = t
                out.append((tuple(tl), A, edges))
            return self._prune(out)
        if isinstance(c, Assign):
            i = idx[c.x]
            rd = [idx[r] for r in c.reads]
            out = []
            for taint, A, edges in states:
                t = 0
                for r in rd:
                    t |= taint[r]
                out.append((taint[:i] + (t,) + taint[i + 1:], A, edges))
            return self._prune(out)
        if isinstance(c, Sample):
            cid = self.cell(("s", id(c)), c)
            i = idx[c.x]
            rd = [idx[r] for r in c.args]
            out = []
            for taint, A, edges in states:
                t = 1 << cid
                for r in rd:
                    t |= taint[r]
                out.append((taint[:i] + (t,) + taint[i + 1:], A, edges))
            return self._prune(out)
        if isinstance(c, Seq):
            cmds = c.cmds
            for j, d in enumerate(cmds):
                if self.copy_aware and is_reuse_shape(d) and id(d) not in self.regions:
                    root = self.find_root(cmds, j)
                    if root is not None:
                        states = self.walk_reuse(d, root, states)
                        continue
                states = self.walk(d, states)
            return states
        if isinstance(c, Ite):
            rd = [idx[r] for r in c.reads]
            W = [idx[w] for w in vwrites(c)]
            out = []
            for st in states:
                g = 0
                for r in rd:
                    g |= st[0][r]
                for arm in (c.then, c.else_):
                    for taint, A, edges in self.walk(arm, [st]):
                        if g:
                            tl = list(taint)
                            for w in W:
                                tl[w] |= g
                            taint = tuple(tl)
                        out.append((taint, A, edges))
            return self._prune(out)
        if isinstance(c, Site):
            g = 1 << self.gcell(c.i)
            W = [idx[w] for w in vwrites(c)]
            out = []
            for arm, bit in ((c.base, 0), (c.alt, 1 << c.i)):
                for taint, A, edges in self.walk(arm, states):
                    tl = list(taint)
                    for w in W:
                        tl[w] |= g
                    out.append((tuple(tl), A | bit, edges + ((c.i, -1, -1),)))
            return self._prune(out)
        raise TypeError(c)

    def walk_reuse(self, s, root, states):
        rkey, rstmt = root
        rc = self.cell(rkey, rstmt if rkey[0] == "s" else None)
        cc = self.cell(("y", id(s)), s.base)
        i = self.idx[s.base.x]
        rd = [self.idx[r] for r in s.base.args]
        out = []
        for taint, A, edges in states:
            t = 1 << cc
            for r in rd:
                t |= taint[r]
            out.append((taint[:i] + (t,) + taint[i + 1:], A, edges + ((s.i, cc, rc),)))
        return self._prune(out)

    def _run(self):
        vi = self.vi
        n = len(self.names)
        states = self.walk(vi.prog, [((0,) * n, 0, ())])
        rd = [self.idx[r] for r in vi.event.reads]
        recs = {}
        for taint, A, edges in states:
            R = 0
            for r in rd:
                R |= taint[r]
            recs[(A, edges, R)] = None
        return list(recs)

    # ------------------------------------------------------------------ queries
    def supports(self, rec, sigma: int) -> bool:
        A, edges, R = rec
        if A & ~sigma:
            return False
        par = {}
        seen = 0
        for (i, cc, rc) in edges:
            if not (sigma >> i) & 1:
                continue
            seen |= 1 << i
            if cc < 0:
                if not (R >> self.gcell(i)) & 1:
                    return False
            else:
                par[cc] = rc
        if seen != sigma:
            return False
        if not par:
            return True
        # forest over cells: child -> root, restricted to sigma
        nodes = set(par) | set(par.values())

        def top(v):
            while v in par:
                v = par[v]
            return v
        comp: Dict[int, int] = {}
        for v in nodes:
            comp.setdefault(top(v), 0)
            if (R >> v) & 1:
                comp[top(v)] += 1
        # child side of edge (c -> r): c and its descendants
        below: Dict[int, int] = {v: (1 if (R >> v) & 1 else 0) for v in nodes}
        depth = {}

        def dep(v):
            if v not in depth:
                depth[v] = 0 if v not in par else dep(par[v]) + 1
            return depth[v]
        for v in sorted(nodes, key=dep, reverse=True):
            if v in par:
                below[par[v]] += below[v]
        for c in par:
            if below[c] == 0 or comp[top(c)] - below[c] == 0:
                return False
        return True

    def useful(self, rec) -> bool:
        """Does the record support at least one nonempty sigma?"""
        A, edges, R = rec
        gen_ok = [i for (i, cc, rc) in edges if cc < 0 and (R >> self.gcell(i)) & 1]
        if A:
            return all((R >> self.gcell(i)) & 1 for i in range(self.vi.k) if (A >> i) & 1)
        if gen_ok:
            return True
        par = {cc: rc for (i, cc, rc) in edges if cc >= 0}
        cnt: Dict[int, int] = {}
        for v in set(par) | set(par.values()):
            t = v
            while t in par:
                t = par[t]
            if (R >> v) & 1:
                cnt[t] = cnt.get(t, 0) + 1
        return any(n >= 2 for n in cnt.values())

    def candidates(self, rec) -> int:
        A, edges, R = rec
        m = 0
        for (i, cc, rc) in edges:
            if cc < 0:
                if (R >> self.gcell(i)) & 1:
                    m |= 1 << i
            else:
                m |= 1 << i
        return m

    def H(self, max_order: Optional[int] = None) -> set:
        """All sigma supported by some record (optionally only |sigma| <= max_order)."""
        out = set()
        for rec in self.records:
            cand = self.candidates(rec)
            A = rec[0]
            if A & ~cand:
                continue
            free = [i for i in range(self.vi.k) if (cand >> i) & 1 and not (A >> i) & 1]
            base_order = bin(A).count("1")

            def rec_enum(j, cur, order):
                if j == len(free):
                    if cur and cur not in out and self.supports(rec, cur):
                        out.add(cur)
                    return
                rec_enum(j + 1, cur, order)
                if max_order is None or order < max_order:
                    rec_enum(j + 1, cur | (1 << free[j]), order + 1)
            if max_order is None or base_order <= max_order:
                rec_enum(0, A, base_order)
        return out

    def member(self, sigma: int) -> bool:
        return any(self.supports(rec, sigma) for rec in self.records)

    def dep(self, sigma: int) -> int:
        R = 0
        for rec in self.records:
            if self.supports(rec, sigma):
                R |= rec[2]
        return R

    def slice_cells(self) -> int:
        """Differential slice: cells some nonempty coefficient may depend on."""
        R = 0
        for rec in self.records:
            if self.useful(rec):
                R |= rec[2]
        return R

    def full_cells(self) -> int:
        R = 0
        for rec in self.records:
            R |= rec[2]
        return R

    def region_names(self, mask: int) -> List[str]:
        return sorted(k[1] for c, k in enumerate(self.cell_keys) if (mask >> c) & 1 and k[0] == "R")

    def protected_cells(self) -> int:
        """Cells that are endpoints of recognised merge edges (never trivialised by the slicer)."""
        m = 0
        for c, k in enumerate(self.cell_keys):
            if k[0] == "y":
                m |= 1 << c
        for rec in self.records:
            for (i, cc, rc) in rec[1]:
                if cc >= 0:
                    m |= (1 << cc) | (1 << rc)
        return m


# ---------------------------------------------------------------------------------- differential slicing


def trivialise(vi: VInstance, an: Analysis, keep_mask: int):
    """Replace every plain Sample statement / region whose cell is outside keep_mask (and is not an endpoint of a
    merge edge) by constant assignments of the default value.  Returns (new VInstance, #cells removed)."""
    from lang import const
    from vprog import vseq
    protected = an.protected_cells()
    removed = [0]
    kill = {}
    for c, key in enumerate(an.cell_keys):
        if key[0] in ("s", "R") and not (keep_mask >> c) & 1 and not (protected >> c) & 1:
            kill[id(an.cell_stmt[c])] = True
    # cells never reached by the walk (e.g. inside reuse alternatives) are left alone

    def tr(c):
        if id(c) in kill:
            removed[0] += 1
            return vseq(*[const(w, vi.domains[w][0]) for w in sorted(vwrites(c))])
        if isinstance(c, (Skip, Assign, Sample)):
            return c
        if id(c) in an.regions:
            return c
        if isinstance(c, Seq):
            return Seq(tuple(tr(d) for d in c.cmds))
        if isinstance(c, Ite):
            return Ite(c.reads, c.guard, tr(c.then), tr(c.else_), c.name)
        if isinstance(c, Site):
            return Site(c.i, tr(c.base), tr(c.alt), c.name)
        raise TypeError(c)
    prog = tr(vi.prog)
    return VInstance(vi.name + ":dslice", vi.domains, vi.prims, prog, vi.event, vi.init, vi.k, dict(vi.meta)), \
        removed[0]


# ---------------------------------------------------------------------------------- sigma-restricted refinement


def member_restricted(vi: VInstance, sigma: int) -> bool:
    """sigma in H, decided on the program in which every site outside sigma is replaced by its base command
    (fhat(sigma) only involves plans tau <= sigma).  This removes the one imprecision of the single-pass analysis:
    implicit flows through variables written only by the ALTERNATIVE of a site outside sigma."""
    from vprog import restrict
    prog = restrict(vi.prog, sigma)
    if not isinstance(prog, Seq):
        prog = Seq((prog,))
    v2 = VInstance(vi.name, vi.domains, vi.prims, prog, vi.event, vi.init, vi.k, {})
    return Analysis(v2).member(sigma)


def H_refined(vi: VInstance, max_order: Optional[int] = None, coarse: Optional[set] = None) -> set:
    """H := { sigma in H_coarse : member_restricted(sigma) }.  One extra analysis per coarse hyperedge."""
    if coarse is None:
        coarse = Analysis(vi).H(max_order)
    return {s for s in coarse if member_restricted(vi, s)}
