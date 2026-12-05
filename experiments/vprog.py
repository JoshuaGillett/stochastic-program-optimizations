"""
vprog.py -- variational programs: a base program with k transformation SITES.

A site is `Site(i, base, alt)`: plan tau applies transformation t_i iff i in tau (bit i of an int mask).
Programs are built from lang nodes (read-only import) plus Site.  Assumption (A1): every run executes each
site at most once (a site may occur several times, but only on mutually exclusive branches).

Exact reference: F(tau) = Pr_{P_tau}[E] by whole-state enumeration (lang.reference_prob) of the
instantiated program; Moebius coefficients fhat(sigma) = sum_{tau <= sigma} (-1)^{|sigma - tau|} F(tau).
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Callable, Dict, Iterable, List, Tuple

from lang import (Assign, Cmd, Event, Instance, Ite, Prim, Sample, Seq, Skip,  # noqa: E402
                          reference_prob)
import lang  # noqa: E402,F401


@dataclass(frozen=True)
class Site:
    i: int
    base: object
    alt: object
    name: str = "site"


VCmd = object  # Cmd | Site


def vseq(*cmds) -> VCmd:
    out = []
    for c in cmds:
        if isinstance(c, Seq):
            out.extend(c.cmds)
        elif isinstance(c, Skip) or c is None:
            continue
        else:
            out.append(c)
    if not out:
        return Skip()
    if len(out) == 1:
        return out[0]
    return Seq(tuple(out))


def vwrites(c) -> frozenset:
    if isinstance(c, Skip):
        return frozenset()
    if isinstance(c, (Assign, Sample)):
        return frozenset([c.x])
    if isinstance(c, Seq):
        w = frozenset()
        for d in c.cmds:
            w |= vwrites(d)
        return w
    if isinstance(c, Ite):
        return vwrites(c.then) | vwrites(c.else_)
    if isinstance(c, Site):
        return vwrites(c.base) | vwrites(c.alt)
    raise TypeError(c)


def vreads(c) -> frozenset:
    if isinstance(c, Skip):
        return frozenset()
    if isinstance(c, Assign):
        return frozenset(c.reads)
    if isinstance(c, Sample):
        return frozenset(c.args)
    if isinstance(c, Seq):
        r = frozenset()
        for d in c.cmds:
            r |= vreads(d)
        return r
    if isinstance(c, Ite):
        return frozenset(c.reads) | vreads(c.then) | vreads(c.else_)
    if isinstance(c, Site):
        return vreads(c.base) | vreads(c.alt)
    raise TypeError(c)


def sites_in(c) -> frozenset:
    if isinstance(c, (Skip, Assign, Sample)):
        return frozenset()
    if isinstance(c, Seq):
        s = frozenset()
        for d in c.cmds:
            s |= sites_in(d)
        return s
    if isinstance(c, Ite):
        return sites_in(c.then) | sites_in(c.else_)
    if isinstance(c, Site):
        return frozenset([c.i]) | sites_in(c.base) | sites_in(c.alt)
    raise TypeError(c)


def contains_site(c) -> bool:
    return bool(sites_in(c))


_live_cache: Dict[Tuple[int, frozenset], tuple] = {}


def vlive(c, L: frozenset) -> frozenset:
    """Strong liveness on the variational program: a Site needs what either alternative needs."""
    if isinstance(c, Skip):
        return L
    if isinstance(c, Assign):
        return (L - {c.x}) | frozenset(c.reads) if c.x in L else L
    if isinstance(c, Sample):
        return (L - {c.x}) | frozenset(c.args) if c.x in L else L
    if isinstance(c, Seq):
        key = (id(c), L)
        hit = _live_cache.get(key)
        if hit is not None and hit[0] is c:      # the cache keeps c alive, so id(c) cannot be reused
            return hit[1]
        r = L
        for d in reversed(c.cmds):
            r = vlive(d, r)
        _live_cache[key] = (c, r)
        return r
    if isinstance(c, Ite):
        if vwrites(c) & L:
            return frozenset(c.reads) | vlive(c.then, L) | vlive(c.else_, L)
        return L
    if isinstance(c, Site):
        return vlive(c.base, L) | vlive(c.alt, L)
    raise TypeError(c)


def instantiate(c, tau: int):
    """Plan tau (bit mask): Site i -> alt if bit i set else base."""
    if isinstance(c, (Skip, Assign, Sample)):
        return c
    if isinstance(c, Seq):
        return vseq(*[instantiate(d, tau) for d in c.cmds])
    if isinstance(c, Ite):
        return Ite(c.reads, c.guard, instantiate(c.then, tau), instantiate(c.else_, tau), c.name)
    if isinstance(c, Site):
        return instantiate(c.alt if (tau >> c.i) & 1 else c.base, tau)
    raise TypeError(c)


def restrict(c, keep: int):
    """Keep only the sites in mask `keep` as Sites; the others are replaced by their base command."""
    if isinstance(c, (Skip, Assign, Sample)):
        return c
    if isinstance(c, Seq):
        return vseq(*[restrict(d, keep) for d in c.cmds])
    if isinstance(c, Ite):
        return Ite(c.reads, c.guard, restrict(c.then, keep), restrict(c.else_, keep), c.name)
    if isinstance(c, Site):
        if (keep >> c.i) & 1:
            return Site(c.i, restrict(c.base, keep), restrict(c.alt, keep), c.name)
        return restrict(c.base, keep)
    raise TypeError(c)


def vsize(c) -> int:
    if isinstance(c, Skip):
        return 0
    if isinstance(c, (Assign, Sample)):
        return 1
    if isinstance(c, Seq):
        return sum(vsize(d) for d in c.cmds)
    if isinstance(c, Ite):
        return 1 + vsize(c.then) + vsize(c.else_)
    if isinstance(c, Site):
        return 1 + vsize(c.base) + vsize(c.alt)
    raise TypeError(c)


@dataclass
class VInstance:
    name: str
    domains: Dict[str, Tuple[int, ...]]
    prims: Dict[str, Prim]
    prog: object
    event: Event
    init: Dict[str, int]
    k: int
    meta: dict = field(default_factory=dict)

    def variables(self) -> Tuple[str, ...]:
        return tuple(sorted(self.domains))

    def as_instance(self, prog) -> Instance:
        return Instance(self.name, self.domains, self.prims, Skip(), Skip(), Skip(), prog, self.event, self.init)


def reference_F(vi: VInstance, tau: int) -> Fraction:
    inst = vi.as_instance(instantiate(vi.prog, tau))
    return reference_prob(inst, inst.S)


def reference_all(vi: VInstance) -> Dict[int, Fraction]:
    return {tau: reference_F(vi, tau) for tau in range(1 << vi.k)}


def mobius(Fd: Dict[int, Fraction], k: int) -> Dict[int, Fraction]:
    """Yates / fast Moebius transform on the Boolean lattice: fhat(sigma) = sum_{tau<=sigma} (-1)^{|sigma-tau|} F."""
    a = [Fd[t] for t in range(1 << k)]
    for i in range(k):
        b = 1 << i
        for t in range(1 << k):
            if t & b:
                a[t] = a[t] - a[t ^ b]
    return {t: a[t] for t in range(1 << k)}


def zeta(fh: Dict[int, Fraction], k: int) -> Dict[int, Fraction]:
    """Inverse: F(tau) = sum_{sigma <= tau} fhat(sigma)."""
    a = [fh.get(t, Fraction(0)) for t in range(1 << k)]
    for i in range(k):
        b = 1 << i
        for t in range(1 << k):
            if t & b:
                a[t] = a[t] + a[t ^ b]
    return {t: a[t] for t in range(1 << k)}


def price_from_coeffs(coeffs: Dict[int, Fraction], tau: int) -> Fraction:
    """Delta(tau) = F(empty) - F(tau) = - sum_{nonempty sigma <= tau} fhat(sigma)."""
    return -sum((v for s, v in coeffs.items() if s and (s & tau) == s), Fraction(0))


def bits(m: int) -> List[int]:
    out, i = [], 0
    while m:
        if m & 1:
            out.append(i)
        m >>= 1
        i += 1
    return out


def mask(it: Iterable[int]) -> int:
    m = 0
    for i in it:
        m |= 1 << i
    return m


# ---------------------------------------------------------------- primitive helpers


def dist(*ws) -> Dict[int, Fraction]:
    tot = sum(Fraction(w) for w in ws)
    return {v: Fraction(w) / tot for v, w in enumerate(ws) if w}


def const_prim(name: str, d: Dict[int, Fraction]) -> Prim:
    return Prim(name, lambda *a, _d=d: _d)


def table_prim(name: str, tab: Dict[tuple, Dict[int, Fraction]]) -> Prim:
    return Prim(name, lambda *a, _t=tab: _t[tuple(a)])


COIN = dist(1, 1)
