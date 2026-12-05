"""
engine.py -- exact forward engines for variational programs.

One forward runner with eager marginalization (projection onto the strong-live set of the variational program after
every atomic statement and at branch entry), parameterized by a WEIGHT ALGEBRA:

  Scalar  probabilities of ONE instantiated plan (independent inference; baseline (i)).
  Graded  the graded / hyper-dual measure: per state a dict {sigma (bit mask): signed Fraction}; a site i maps
          component sigma (i not in sigma) to K_i(sigma) and creates sigma|i := (K_i' - K_i)(sigma).  The base
          component (sigma = 0) is DROPPED as soon as no site can execute any more (so F(empty) is never
          computed); exact zeros are dropped; an optional down-closed family `allowed` truncates components.
          (Our method.)
  Family  value basis, one weight per partial plan: per state a function of the plan bits it depends on, stored
          as a dense table over its relevant sites with don't-care reduction (a site is forgotten as soon as the
          function no longer depends on it) -- lazy splitting + early joining, an ADD-like family-based engine.
          Computes every F(tau) including F(empty).  (Baseline (ii).)
  Pair    (mu_empty(s), mu_tau(s)) for ONE plan tau (only tau's sites are Sites); once no site of tau can execute
          any more a state keeps only its difference and is dropped when it is 0 (= signed propagation for the
          composite change tau).  (Baseline (iii), per plan.)

Cost metric: `steps` = sum over executed atomic statements of the number of weight entries in the input table
(states x components / table cells); `maxsup` = the largest table (in entries) at any point.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Callable, Dict, Optional, Tuple

from vprog import (Assign, Ite, Sample, Seq, Site, Skip, VInstance, contains_site, vlive, vwrites)

ZERO = Fraction(0)
ONE = Fraction(1)


class Abort(Exception):
    pass


# ============================================================================== algebras


class Scalar:
    name = "scalar"
    has_base = False

    def unit(self):
        return ONE

    def add(self, a, b):
        return a + b

    def scale(self, a, p):
        return a * p

    def is_zero(self, a):
        return a == 0

    def size(self, a):
        return 1

    def drop_base(self, a):
        return a

    def combine(self, i, wb, wa):
        raise RuntimeError("Scalar engine runs instantiated programs only")


class Graded:
    """Weights: dict {mask: Fraction}, no zero entries."""
    name = "graded"
    has_base = True

    def __init__(self, allowed: Optional[Callable[[int], bool]] = None, keep_base: bool = False):
        self.allowed = allowed
        self.keep_base = keep_base

    def unit(self):
        return {0: ONE}

    def add(self, a, b):
        if len(a) < len(b):
            a, b = b, a
        out = dict(a)
        for m, v in b.items():
            nv = out.get(m, ZERO) + v
            if nv == 0:
                out.pop(m, None)
            else:
                out[m] = nv
        return out

    def scale(self, a, p):
        return {m: v * p for m, v in a.items()}

    def is_zero(self, a):
        return not a

    def size(self, a):
        return len(a)

    def drop_base(self, a):
        if self.keep_base or 0 not in a:
            return a
        out = dict(a)
        del out[0]
        return out

    def combine(self, i, wb, wa):
        bit = 1 << i
        out = dict(wb) if wb else {}
        for src, sgn in ((wa, 1), (wb, -1)):
            if not src:
                continue
            for m, v in src.items():
                assert not (m & bit), "site executed twice on a run (A1 violated)"
                nm = m | bit
                if self.allowed is not None and not self.allowed(nm):
                    continue
                nv = out.get(nm, ZERO) + (v if sgn > 0 else -v)
                if nv == 0:
                    out.pop(nm, None)
                else:
                    out[nm] = nv
        return out


def _lift(R: int, tab: Dict[int, Fraction], R2: int) -> Dict[int, Fraction]:
    """Lift a dense table over sites R to sites R2 (superset)."""
    extra = R2 & ~R
    out = dict(tab)
    b = 0
    while extra >> b:
        if (extra >> b) & 1:
            bit = 1 << b
            nxt = {}
            for v, w in out.items():
                nxt[v] = w
                nxt[v | bit] = w
            out = nxt
        b += 1
    return out


def _reduce(R: int, tab: Dict[int, Fraction]) -> Tuple[int, Dict[int, Fraction]]:
    b = 0
    while R >> b:
        bit = 1 << b
        if (R >> b) & 1:
            if all(tab.get(v, ZERO) == tab.get(v | bit, ZERO) for v in tab if not v & bit) and \
                    all(tab.get(v, ZERO) == tab.get(v & ~bit, ZERO) for v in tab if v & bit):
                tab = {v: w for v, w in tab.items() if not v & bit}
                R &= ~bit
        b += 1
    return R, tab


class Family:
    """Weights: (R mask, dense table {assignment mask within R: Fraction}). Zero function = table all zero."""
    name = "family"
    has_base = False

    def unit(self):
        return (0, {0: ONE})

    def add(self, a, b):
        R = a[0] | b[0]
        ta, tb = _lift(a[0], a[1], R), _lift(b[0], b[1], R)
        tab = {v: ta.get(v, ZERO) + tb.get(v, ZERO) for v in set(ta) | set(tb)}
        return _reduce(R, tab)

    def scale(self, a, p):
        return (a[0], {v: w * p for v, w in a[1].items()})

    def is_zero(self, a):
        return all(w == 0 for w in a[1].values())

    def size(self, a):
        return len(a[1])

    def drop_base(self, a):
        return a

    def combine(self, i, wb, wa):
        bit = 1 << i
        zero = (0, {0: ZERO})
        wb = wb or zero
        wa = wa or zero
        R = (wb[0] | wa[0]) & ~bit
        tb, ta = _lift(wb[0], wb[1], R), _lift(wa[0], wa[1], R)
        tab = {}
        for v in set(tb) | set(ta):
            tab[v] = tb.get(v, ZERO)
            tab[v | bit] = ta.get(v, ZERO)
        return _reduce(R | bit, tab)

    @staticmethod
    def evaluate(a, tau: int) -> Fraction:
        R, tab = a
        return tab.get(tau & R, ZERO)


class Pair:
    """(mu_empty(s), mu_tau(s)); after the last site of tau a state keeps (0, mu_tau - mu_empty)."""
    name = "pair"
    has_base = True

    def unit(self):
        return (ONE, ONE)

    def add(self, a, b):
        return (a[0] + b[0], a[1] + b[1])

    def scale(self, a, p):
        return (a[0] * p, a[1] * p)

    def is_zero(self, a):
        return a[0] == 0 and a[1] == 0

    def size(self, a):
        return 1

    def drop_base(self, a):
        if a[0] == 0:
            return a
        return (ZERO, a[1] - a[0])

    def combine(self, i, wb, wa):
        b0 = wb[0] if wb else ZERO
        a1 = wa[1] if wa else ZERO
        return (b0, a1)


# ============================================================================== runner


class Engine:
    def __init__(self, vi: VInstance, alg, entry_proj: bool = True, max_steps: Optional[int] = None):
        self.vi = vi
        self.names = vi.variables()
        self.idx = {n: i for i, n in enumerate(self.names)}
        self.prims = vi.prims
        self.alg = alg
        self.entry_proj = entry_proj
        self.max_steps = max_steps
        self.steps = 0
        self.maxsup = 0
        self.site_combines = 0
        self.branches_skipped = 0
        self._keep: Dict[frozenset, Tuple[bool, ...]] = {}
        self._cs: Dict[int, bool] = {}

    # ---------------------------------------------------------------- helpers
    def keep(self, L: frozenset):
        k = self._keep.get(L)
        if k is None:
            k = tuple(n in L for n in self.names)
            self._keep[L] = k
        return k

    def has_site(self, c) -> bool:
        hit = self._cs.get(id(c))
        if hit is not None and hit[0] is c:
            return hit[1]
        r = contains_site(c)
        self._cs[id(c)] = (c, r)
        return r

    def charge(self, mu):
        alg = self.alg
        n = 0
        for w in mu.values():
            n += alg.size(w)
        self.steps += n
        if self.max_steps is not None and self.steps > self.max_steps:
            raise Abort(f"steps > {self.max_steps}")
        return n

    def note(self, mu):
        n = sum(self.alg.size(w) for w in mu.values())
        if n > self.maxsup:
            self.maxsup = n

    def put(self, out, t, w):
        alg = self.alg
        if t in out:
            nw = alg.add(out[t], w)
            if alg.is_zero(nw):
                del out[t]
            else:
                out[t] = nw
        elif not alg.is_zero(w):
            out[t] = w

    def project(self, mu, L):
        kp = self.keep(L)
        out = {}
        for s, w in mu.items():
            t = tuple(v if k else None for v, k in zip(s, kp))
            self.put(out, t, w)
        return out

    def drop_base(self, mu):
        alg = self.alg
        out = {}
        for s, w in mu.items():
            nw = alg.drop_base(w)
            if not alg.is_zero(nw):
                out[s] = nw
        return out

    # ---------------------------------------------------------------- runner
    def run(self, c, mu, L: frozenset, sa: bool):
        """Run c on mu; the result is projected onto L (live after c). sa: a site may execute after c."""
        if not mu:
            return {}
        alg = self.alg
        if alg.has_base and not sa and not self.has_site(c):
            mu = self.drop_base(mu)
            if not mu:
                return {}
        if isinstance(c, Skip):
            return self.project(mu, L)
        if not isinstance(c, Seq) and not (vwrites(c) & L):
            # strongly dead statement (all its writes are dead): total kernels leave the live marginal unchanged,
            # and a dead Site creates no component (both alternatives have the same live effect: none)
            return self.project(mu, L)
        if isinstance(c, Assign):
            self.charge(mu)
            kp = self.keep(L)
            i = self.idx[c.x]
            rd = [self.idx[r] for r in c.reads]
            out = {}
            for s, w in mu.items():
                v = c.fn(*(s[j] for j in rd))
                t = s[:i] + (v,) + s[i + 1:]
                t = tuple(x if k else None for x, k in zip(t, kp))
                self.put(out, t, w)
            self.note(out)
            return out
        if isinstance(c, Sample):
            self.charge(mu)
            kp = self.keep(L)
            i = self.idx[c.x]
            ar = [self.idx[a] for a in c.args]
            fn = self.prims[c.prim].fn
            out = {}
            for s, w in mu.items():
                for v, p in fn(*(s[j] for j in ar)).items():
                    if p == 0:
                        continue
                    t = s[:i] + (v,) + s[i + 1:]
                    t = tuple(x if k else None for x, k in zip(t, kp))
                    self.put(out, t, alg.scale(w, p))
            self.note(out)
            return out
        if isinstance(c, Seq):
            cmds = c.cmds
            n = len(cmds)
            Ls = [None] * n
            cur = L
            for j in range(n - 1, -1, -1):
                Ls[j] = cur
                cur = vlive(cmds[j], cur)
            sas = [False] * n
            flag = sa
            for j in range(n - 1, -1, -1):
                sas[j] = flag
                flag = flag or self.has_site(cmds[j])
            for j in range(n):
                mu = self.run(cmds[j], mu, Ls[j], sas[j])
                if not mu:
                    return {}
            return mu
        if isinstance(c, Ite):
            self.charge(mu)
            rd = [self.idx[r] for r in c.reads]
            mt, mf = {}, {}
            for s, w in mu.items():
                (mt if c.guard(*(s[j] for j in rd)) else mf)[s] = w
            out = {}
            for arm, m in ((c.then, mt), (c.else_, mf)):
                if not m:
                    continue
                if self.entry_proj:
                    m = self.project(m, vlive(arm, L))
                    if alg.has_base and not sa and not self.has_site(arm):
                        m = self.drop_base(m)
                    if not m:
                        self.branches_skipped += 1
                        continue
                r = self.run(arm, m, L, sa)
                for t, w in r.items():
                    self.put(out, t, w)
            self.note(out)
            return out
        if isinstance(c, Site):
            ob = self.run(c.base, mu, L, True)
            oa = self.run(c.alt, mu, L, True)
            out = {}
            for t in set(ob) | set(oa):
                w = alg.combine(c.i, ob.get(t), oa.get(t))
                self.site_combines += 1
                if not alg.is_zero(w):
                    out[t] = w
            self.note(out)
            return out
        raise TypeError(c)

    def total(self, prog=None):
        vi = self.vi
        prog = vi.prog if prog is None else prog
        Lend = frozenset(vi.event.reads)
        L0 = vlive(prog, Lend)
        s0 = tuple(vi.init[n] for n in self.names)
        mu = self.project({s0: self.alg.unit()}, L0)
        out = self.run(prog, mu, Lend, False)
        E = vi.event
        rd = [self.idx[r] for r in E.reads]
        acc = None
        for s, w in out.items():
            if E.fn(*(s[j] for j in rd)):
                acc = w if acc is None else self.alg.add(acc, w)
        return acc


# ============================================================================== front ends


def graded_coeffs(vi: VInstance, allowed=None, keep_base=False, max_steps=None):
    """Our method: all Moebius coefficients fhat(sigma), sigma != 0 (and sigma = 0 if keep_base)."""
    eng = Engine(vi, Graded(allowed, keep_base), max_steps=max_steps)
    acc = dict(eng.total() or {})
    if not keep_base:
        acc.pop(0, None)      # present only when the last site is the last statement (no extra work was done)
    return acc, eng


def family_all(vi: VInstance, max_steps=None):
    eng = Engine(vi, Family(), max_steps=max_steps)
    acc = eng.total()
    if acc is None:
        acc = (0, {0: ZERO})
    return {tau: Family.evaluate(acc, tau) for tau in range(1 << vi.k)}, eng


def scalar_F(vi: VInstance, tau: int, max_steps=None):
    from vprog import instantiate
    eng = Engine(vi, Scalar(), max_steps=max_steps)
    acc = eng.total(instantiate(vi.prog, tau))
    return (acc if acc is not None else ZERO), eng


def pair_delta(vi: VInstance, tau: int, max_steps=None):
    """Per-plan differential inference: Delta(tau) = F(empty) - F(tau)."""
    from vprog import restrict
    eng = Engine(vi, Pair(), max_steps=max_steps)
    acc = eng.total(restrict(vi.prog, tau))
    if acc is None:
        return ZERO, eng
    return acc[0] - acc[1], eng
