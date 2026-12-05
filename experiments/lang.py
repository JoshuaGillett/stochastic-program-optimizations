"""
lang -- the program representation shared by every script in this repository.

Finite, loop-free, discrete probabilistic programs without conditioning:

    c ::= skip | x := e | x ~ f(y1..yk) | c ; c | if e then c else c

Every variable has a finite declared domain, so every expression can be tabulated (needed to translate programs to
factor graphs, ProbLog or BDDs). Every variable has an initial value (no "undefined").

A change instance is P = C ; A ; S and Q = C ; B ; S with an event E. The cut is the point after A / B.

Semantics (the reference, `reference_prob`): fresh semantics -- every sample draws independently from
prim.fn(*argument values). Weights are exact Fractions.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Callable, Dict, Iterable, Tuple, Union

Val = int
Dist = Dict[Val, Fraction]


@dataclass(frozen=True)
class Skip:
    pass


@dataclass(frozen=True)
class Assign:
    x: str
    reads: Tuple[str, ...]
    fn: Callable[..., Val]          # fn(*values of reads, in order) -> value in domain of x
    name: str = "e"


@dataclass(frozen=True)
class Sample:
    x: str
    prim: str
    args: Tuple[str, ...] = ()


@dataclass(frozen=True)
class Seq:
    cmds: Tuple["Cmd", ...]


@dataclass(frozen=True)
class Ite:
    reads: Tuple[str, ...]
    guard: Callable[..., bool]      # guard(*values of reads) -> bool
    then: "Cmd"
    else_: "Cmd"
    name: str = "g"


Cmd = Union[Skip, Assign, Sample, Seq, Ite]


@dataclass(frozen=True)
class Prim:
    name: str
    fn: Callable[..., Dist]         # fn(*argument values) -> normalized nonnegative Dist


@dataclass(frozen=True)
class Event:
    reads: Tuple[str, ...]
    fn: Callable[..., bool]


@dataclass
class Instance:
    name: str
    domains: Dict[str, Tuple[Val, ...]]
    prims: Dict[str, Prim]
    C: Cmd
    A: Cmd
    B: Cmd
    S: Cmd
    event: Event
    init: Dict[str, Val]            # every variable must have an initial value
    meta: dict = field(default_factory=dict)

    @property
    def P(self) -> Cmd:
        return seq(self.C, self.A, self.S)

    @property
    def Q(self) -> Cmd:
        return seq(self.C, self.B, self.S)

    def variables(self) -> Tuple[str, ...]:
        return tuple(sorted(self.domains))


# ---------------------------------------------------------------- builders


def seq(*cmds: Cmd) -> Cmd:
    """Flattening sequence builder."""
    out = []
    for c in cmds:
        if isinstance(c, Seq):
            out.extend(c.cmds)
        elif isinstance(c, Skip):
            continue
        else:
            out.append(c)
    if not out:
        return Skip()
    if len(out) == 1:
        return out[0]
    return Seq(tuple(out))


def assign(x: str, reads: Iterable[str], fn: Callable[..., Val], name: str = "e") -> Assign:
    return Assign(x, tuple(reads), fn, name)


def const(x: str, v: Val) -> Assign:
    return Assign(x, (), (lambda: v), f"const{v}")


def copy(x: str, y: str) -> Assign:
    return Assign(x, (y,), (lambda a: a), "copy")


def sample(x: str, prim: str, *args: str) -> Sample:
    return Sample(x, prim, tuple(args))


def ite(reads: Iterable[str], guard: Callable[..., bool], then: Cmd, else_: Cmd, name: str = "g") -> Ite:
    return Ite(tuple(reads), guard, then, else_, name)


# ---------------------------------------------------------------- syntactic helpers


def reads_of(c: Cmd) -> frozenset:
    if isinstance(c, Skip):
        return frozenset()
    if isinstance(c, Assign):
        return frozenset(c.reads)
    if isinstance(c, Sample):
        return frozenset(c.args)
    if isinstance(c, Seq):
        r = frozenset()
        for d in c.cmds:
            r |= reads_of(d)
        return r
    if isinstance(c, Ite):
        return frozenset(c.reads) | reads_of(c.then) | reads_of(c.else_)
    raise TypeError(c)


def writes_of(c: Cmd) -> frozenset:
    if isinstance(c, Skip):
        return frozenset()
    if isinstance(c, (Assign, Sample)):
        return frozenset([c.x])
    if isinstance(c, Seq):
        w = frozenset()
        for d in c.cmds:
            w |= writes_of(d)
        return w
    if isinstance(c, Ite):
        return writes_of(c.then) | writes_of(c.else_)
    raise TypeError(c)


def live(c: Cmd, L: frozenset) -> frozenset:
    """Strong liveness (as in lean/ChangeBounds/Core/Lang.lean): variables c may need on entry, given live-out L.
    A statement whose writes are all dead keeps nothing alive."""
    if isinstance(c, Skip):
        return L
    if isinstance(c, Assign):
        return (L - {c.x}) | frozenset(c.reads) if c.x in L else L
    if isinstance(c, Sample):
        return (L - {c.x}) | frozenset(c.args) if c.x in L else L
    if isinstance(c, Seq):
        for d in reversed(c.cmds):
            L = live(d, L)
        return L
    if isinstance(c, Ite):
        if writes_of(c) & L:
            return frozenset(c.reads) | live(c.then, L) | live(c.else_, L)
        return L
    raise TypeError(c)


def size(c: Cmd) -> int:
    if isinstance(c, Skip):
        return 0
    if isinstance(c, (Assign, Sample)):
        return 1
    if isinstance(c, Seq):
        return sum(size(d) for d in c.cmds)
    if isinstance(c, Ite):
        return 1 + size(c.then) + size(c.else_)
    raise TypeError(c)


# ---------------------------------------------------------------- reference semantics (whole-state enumeration)

State = Tuple[Val, ...]


def _run(c: Cmd, mu: Dict[State, Fraction], idx: Dict[str, int], prims: Dict[str, Prim]) -> Dict[State, Fraction]:
    if isinstance(c, Skip):
        return mu
    if isinstance(c, Assign):
        out: Dict[State, Fraction] = {}
        i = idx[c.x]
        for s, w in mu.items():
            v = c.fn(*(s[idx[r]] for r in c.reads))
            t = s[:i] + (v,) + s[i + 1:]
            out[t] = out.get(t, 0) + w
        return out
    if isinstance(c, Sample):
        out = {}
        i = idx[c.x]
        p = prims[c.prim]
        for s, w in mu.items():
            for v, pv in p.fn(*(s[idx[a]] for a in c.args)).items():
                if pv == 0:
                    continue
                t = s[:i] + (v,) + s[i + 1:]
                out[t] = out.get(t, 0) + w * pv
        return out
    if isinstance(c, Seq):
        for d in c.cmds:
            mu = _run(d, mu, idx, prims)
        return mu
    if isinstance(c, Ite):
        mt = {s: w for s, w in mu.items() if c.guard(*(s[idx[r]] for r in c.reads))}
        mf = {s: w for s, w in mu.items() if not c.guard(*(s[idx[r]] for r in c.reads))}
        out = _run(c.then, mt, idx, prims)
        for s, w in _run(c.else_, mf, idx, prims).items():
            out[s] = out.get(s, 0) + w
        return out
    raise TypeError(c)


def reference_prob(inst: Instance, prog: Cmd) -> Fraction:
    """Pr_prog[E] by whole-state forward enumeration (no projection). Exponential; the ground truth for tests."""
    names = inst.variables()
    idx = {n: i for i, n in enumerate(names)}
    s0 = tuple(inst.init[n] for n in names)
    mu = _run(prog, {s0: Fraction(1)}, idx, inst.prims)
    E = inst.event
    return sum((w for s, w in mu.items() if E.fn(*(s[idx[r]] for r in E.reads))), Fraction(0))


def reference_delta(inst: Instance) -> Fraction:
    return reference_prob(inst, inst.P) - reference_prob(inst, inst.Q)
