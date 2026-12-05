import Interactions.Converse
import Interactions.Soundness

/-!
# The witness run of a path and its alternating sum

This file is the combinatorial part of the completeness theorem (Theorem 6.6 of the proofs
document). It plays the role of Lemma 6.3, Lemma 6.4 (iii), Lemma 6.5 and part (i) of the
theorem, for a witness family with values `start/bad/good` in place of free terms and with
reference bit one on every slice draw. The polynomial statements of those results are not proved
here.

A path `π` through a scheme and a demand set `D` determine a family of deterministic runs, the
*witness runs*, indexed by a set `T` of *switches*: the relevant tests of `π` and the relevant
replacement sites of `π`.

* Values are `vStart` (never written), `vBad`, and `vGood s` for a statement symbol `s`.
* A statement on `π` writes `vGood` of its symbol if it reads exactly the values it reads on the
  reference run, and `vBad` otherwise. A draw also needs its bit `b c`.
* A relevant test of `π` takes the arm of `π` if it is in `T` and reads its reference values;
  otherwise it takes the other arm. A relevant replacement site takes the choice of `π` if and
  only if membership in `T` says so.
* The other arm is run with every statement writing `vBad`, along a path that writes a demanded
  variable if the arm contains such a write (`steer`).

`mobius_wrun`: the alternating sum over `T` of the indicator "the witness run ends with the
reference values on `D`" is `± [the start state has the reference values on the demand at the
start] · [every slice draw has bit one]`.
-/

namespace Interactions

/-- Symbols of statements and tests. -/
abbrev Symb (Fn Pd Sym : Type) : Type := Fn ⊕ Pd ⊕ Sym

/-- Values of the witness interpretations: never written, bad, or good with a statement symbol. -/
abbrev WVal (Fn Pd Sym : Type) : Type := Option (Option (Symb Fn Pd Sym))

/-- Switches: tests, reuse sites, replacement sites. -/
abbrev Sw (n : ℕ) (Pd Rep : Type) : Type := Pd ⊕ (Fin n ⊕ Rep)

/-- Equality of values is decidable. Stated as an instance so that instance search for function
types into `WVal` stays short. -/
instance instDecidableEqWVal {Fn Pd Sym : Type} [DecidableEq Fn] [DecidableEq Pd]
    [DecidableEq Sym] : DecidableEq (WVal Fn Pd Sym) :=
  inferInstanceAs (DecidableEq (Option (Option (Fn ⊕ Pd ⊕ Sym))))

variable {n : ℕ} {Var Fn Pd Sym Rep : Type}

/-- The symbol of an assignment. -/
abbrev fnS (e : Fn) : Symb Fn Pd Sym := Sum.inl e
/-- The symbol of a test. -/
abbrev pdS (p : Pd) : Symb Fn Pd Sym := Sum.inr (Sum.inl p)
/-- The symbol of a draw. -/
abbrev kS (f : Sym) : Symb Fn Pd Sym := Sum.inr (Sum.inr f)

/-- The value of a variable that was never written. -/
abbrev vStart : WVal Fn Pd Sym := none
abbrev vBad : WVal Fn Pd Sym := some none
abbrev vGood (s : Symb Fn Pd Sym) : WVal Fn Pd Sym := some (some s)

/-- The switch of a test. -/
abbrev gS (p : Pd) : Sw n Pd Rep := Sum.inl p
/-- The switch of a reuse site. -/
abbrev mS (c : Fin n) : Sw n Pd Rep := Sum.inr (Sum.inl c)
/-- The switch of a replacement site. -/
abbrev rS (i : Rep) : Sw n Pd Rep := Sum.inr (Sum.inr i)

/-! ## Paths -/

/-- A path through a command: at a sequential composition a path for each part, at a compound a
side and a path through that side. `side = true` is the first arm of a test and the alternative
of a replacement site. -/
inductive Pth : Type
  | leaf : Pth
  | seq (a b : Pth) : Pth
  | pick (side : Bool) (on : Pth) : Pth

namespace Pth

def fst : Pth → Pth
  | .seq a _ => a
  | _ => .leaf

def snd : Pth → Pth
  | .seq _ b => b
  | _ => .leaf

def side : Pth → Bool
  | .pick s _ => s
  | _ => true

def on : Pth → Pth
  | .pick _ a => a
  | _ => .leaf

end Pth

/-! ## Symbols and switches of a command -/

section Syntax

variable [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep]

/-- Symbols of the statements of a command (anything that can be written). -/
def syms (sym : Fin n → Sym) : Cmd n Var Fn Pd Rep → Finset (Symb Fn Pd Sym)
  | .skip => ∅
  | .assign _ e _ => {fnS e}
  | .draw c _ _ => {kS (sym c)}
  | .msite c _ _ _ => {kS (sym c)}
  | .seq c₁ c₂ => syms sym c₁ ∪ syms sym c₂
  | .ite _ _ c₁ c₂ => syms sym c₁ ∪ syms sym c₂
  | .rsite _ c c' => syms sym c ∪ syms sym c'

/-- Symbols of the statements that lie inside a compound of the command. -/
def csyms (sym : Fin n → Sym) : Cmd n Var Fn Pd Rep → Finset (Symb Fn Pd Sym)
  | .seq c₁ c₂ => csyms sym c₁ ∪ csyms sym c₂
  | .ite _ _ c₁ c₂ => syms sym c₁ ∪ syms sym c₂
  | .rsite _ c c' => syms sym c ∪ syms sym c'
  | _ => ∅

/-- Plain symbols: assignments, plain draws and tests. A reuse site has no symbol of its own. -/
def psyms (sym : Fin n → Sym) : Cmd n Var Fn Pd Rep → Finset (Symb Fn Pd Sym)
  | .skip => ∅
  | .assign _ e _ => {fnS e}
  | .draw c _ _ => {kS (sym c)}
  | .msite _ _ _ _ => ∅
  | .seq c₁ c₂ => psyms sym c₁ ∪ psyms sym c₂
  | .ite p _ c₁ c₂ => insert (pdS p) (psyms sym c₁ ∪ psyms sym c₂)
  | .rsite _ c c' => psyms sym c ∪ psyms sym c'

/-- The tests and replacement sites of a command, as switches. -/
def swAll : Cmd n Var Fn Pd Rep → Finset (Sw n Pd Rep)
  | .seq c₁ c₂ => swAll c₁ ∪ swAll c₂
  | .ite p _ c₁ c₂ => insert (gS p) (swAll c₁ ∪ swAll c₂)
  | .rsite i c c' => insert (rS i) (swAll c ∪ swAll c')
  | _ => ∅

/-- The symbol discipline of the class `𝒞`.
* Two parts of a sequence share no plain symbol, no test and no site index, and a symbol that
  occurs inside a compound of the second part does not occur in the first part.
* The two arms of a compound share no symbol, no test and no site index, and the test of an
  `if` (the index of a site) does not occur inside it. -/
def Lin (sym : Fin n → Sym) : Cmd n Var Fn Pd Rep → Prop
  | .seq c₁ c₂ => Lin sym c₁ ∧ Lin sym c₂ ∧ Disjoint (psyms sym c₁) (psyms sym c₂) ∧
      Disjoint (syms sym c₁) (csyms sym c₂) ∧ Disjoint (swAll c₁) (swAll c₂)
  | .ite p _ c₁ c₂ => Lin sym c₁ ∧ Lin sym c₂ ∧ Disjoint (psyms sym c₁) (psyms sym c₂) ∧
      pdS p ∉ psyms sym c₁ ∧ pdS p ∉ psyms sym c₂ ∧
      gS p ∉ swAll c₁ ∧ gS p ∉ swAll c₂ ∧ Disjoint (swAll c₁) (swAll c₂)
  | .rsite i c c' => Lin sym c ∧ Lin sym c' ∧ Disjoint (psyms sym c) (psyms sym c') ∧
      rS i ∉ swAll c ∧ rS i ∉ swAll c' ∧ Disjoint (swAll c) (swAll c')
  | _ => True

end Syntax

/-! ## Reference run, demand, slice, switches of a path -/

section Path

variable [DecidableEq Var]

/-- The reference run along `π`: every statement writes the good value of its symbol. -/
def ref (sym : Fin n → Sym) :
    Cmd n Var Fn Pd Rep → Pth → (Var → WVal Fn Pd Sym) → Var → WVal Fn Pd Sym
  | .skip, _, st => st
  | .assign x e _, _, st => Function.update st x (vGood (fnS e))
  | .draw c x _, _, st => Function.update st x (vGood (kS (sym c)))
  | .msite c y _ _, _, st => Function.update st y (vGood (kS (sym c)))
  | .seq c₁ c₂, π, st => ref sym c₂ π.snd (ref sym c₁ π.fst st)
  | .ite _ _ c₁ c₂, π, st => if π.side then ref sym c₁ π.on st else ref sym c₂ π.on st
  | .rsite _ c c', π, st => if π.side then ref sym c' π.on st else ref sym c π.on st

/-- The demand set at the start of `π`, for demand `D` at its end (backward lineage). -/
def dem : Cmd n Var Fn Pd Rep → Pth → Finset Var → Finset Var
  | .skip, _, D => D
  | .assign x _ r, _, D => if x ∈ D then D.erase x ∪ r.toFinset else D
  | .draw _ x a, _, D => if x ∈ D then D.erase x ∪ a.toFinset else D
  | .msite _ y _ a, _, D => if y ∈ D then D.erase y ∪ a.toFinset else D
  | .seq c₁ c₂, π, D => dem c₁ π.fst (dem c₂ π.snd D)
  | .ite _ r c₁ c₂, π, D =>
      if Disjoint (writes c₁ ∪ writes c₂) D then D
      else (if π.side then dem c₁ π.on D else dem c₂ π.on D) ∪ r.toFinset
  | .rsite _ c c', π, D =>
      if Disjoint (writes c ∪ writes c') D then D
      else if π.side then dem c' π.on D else dem c π.on D

/-- The cells of the slice draws of `π`. -/
def slice : Cmd n Var Fn Pd Rep → Pth → Finset Var → Finset (Fin n)
  | .skip, _, _ => ∅
  | .assign _ _ _, _, _ => ∅
  | .draw c x _, _, D => if x ∈ D then {c} else ∅
  | .msite c y _ _, _, D => if y ∈ D then {c} else ∅
  | .seq c₁ c₂, π, D => slice c₁ π.fst (dem c₂ π.snd D) ∪ slice c₂ π.snd D
  | .ite _ _ c₁ c₂, π, D =>
      if Disjoint (writes c₁ ∪ writes c₂) D then ∅
      else if π.side then slice c₁ π.on D else slice c₂ π.on D
  | .rsite _ c c', π, D =>
      if Disjoint (writes c ∪ writes c') D then ∅
      else if π.side then slice c' π.on D else slice c π.on D

variable [DecidableEq Pd] [DecidableEq Rep]

/-- The switches of `π`: its relevant tests and its relevant replacement sites. -/
def sw : Cmd n Var Fn Pd Rep → Pth → Finset Var → Finset (Sw n Pd Rep)
  | .skip, _, _ => ∅
  | .assign _ _ _, _, _ => ∅
  | .draw _ _ _, _, _ => ∅
  | .msite _ _ _ _, _, _ => ∅
  | .seq c₁ c₂, π, D => sw c₁ π.fst (dem c₂ π.snd D) ∪ sw c₂ π.snd D
  | .ite p _ c₁ c₂, π, D =>
      if Disjoint (writes c₁ ∪ writes c₂) D then ∅
      else insert (gS p) (if π.side then sw c₁ π.on D else sw c₂ π.on D)
  | .rsite i c c', π, D =>
      if Disjoint (writes c ∪ writes c') D then ∅
      else insert (rS i) (if π.side then sw c' π.on D else sw c π.on D)

/-- The sign of `π`: `-1` for every relevant replacement site at which `π` takes the base. -/
def sgn : Cmd n Var Fn Pd Rep → Pth → Finset Var → ℚ
  | .skip, _, _ => 1
  | .assign _ _ _, _, _ => 1
  | .draw _ _ _, _, _ => 1
  | .msite _ _ _ _, _, _ => 1
  | .seq c₁ c₂, π, D => sgn c₁ π.fst (dem c₂ π.snd D) * sgn c₂ π.snd D
  | .ite _ _ c₁ c₂, π, D =>
      if Disjoint (writes c₁ ∪ writes c₂) D then 1
      else if π.side then sgn c₁ π.on D else sgn c₂ π.on D
  | .rsite _ c c', π, D =>
      if Disjoint (writes c ∪ writes c') D then 1
      else if π.side then sgn c' π.on D else -sgn c π.on D

/-- A path that executes a write to a variable of `W` whenever the command contains one. -/
def steer : Cmd n Var Fn Pd Rep → Finset Var → Pth
  | .seq c₁ c₂, W => .seq (steer c₁ W) (steer c₂ W)
  | .ite _ _ c₁ c₂, W =>
      if Disjoint (writes c₁) W then .pick false (steer c₂ W) else .pick true (steer c₁ W)
  | .rsite _ c c', W =>
      if Disjoint (writes c') W then .pick false (steer c W) else .pick true (steer c' W)
  | _, _ => .leaf

/-- The run of a part that `π` does not enter: every statement writes `vBad`. -/
def offrun : Cmd n Var Fn Pd Rep → Pth → (Var → WVal Fn Pd Sym) → Var → WVal Fn Pd Sym
  | .skip, _, st => st
  | .assign x _ _, _, st => Function.update st x vBad
  | .draw _ x _, _, st => Function.update st x vBad
  | .msite _ y _ _, _, st => Function.update st y vBad
  | .seq c₁ c₂, π, st => offrun c₂ π.snd (offrun c₁ π.fst st)
  | .ite _ _ c₁ c₂, π, st => if π.side then offrun c₁ π.on st else offrun c₂ π.on st
  | .rsite _ c c', π, st => if π.side then offrun c' π.on st else offrun c π.on st

variable [DecidableEq Fn] [DecidableEq Sym]

/-- The witness run. `T` is the set of switches that are on, `b` the bits of the cells, `st'`
the reference state at the start of the command, `D` the demand at its end. -/
def wrun (sym : Fin n → Sym) (T : Finset (Sw n Pd Rep)) (b : Fin n → Bool) :
    Cmd n Var Fn Pd Rep → Pth → (Var → WVal Fn Pd Sym) → Finset Var →
      (Var → WVal Fn Pd Sym) → Var → WVal Fn Pd Sym
  | .skip, _, _, _, st => st
  | .assign x e r, _, st', _, st =>
      Function.update st x (if r.map st = r.map st' then vGood (fnS e) else vBad)
  | .draw c x a, _, st', _, st =>
      Function.update st x
        (if a.map st = a.map st' ∧ b c = true then vGood (kS (sym c)) else vBad)
  | .msite c y _ a, _, st', _, st =>
      Function.update st y
        (if a.map st = a.map st' ∧ b c = true then vGood (kS (sym c)) else vBad)
  | .seq c₁ c₂, π, st', D, st =>
      wrun sym T b c₂ π.snd (ref sym c₁ π.fst st') D
        (wrun sym T b c₁ π.fst st' (dem c₂ π.snd D) st)
  | .ite p r c₁ c₂, π, st', D, st =>
      if Disjoint (writes c₁ ∪ writes c₂) D ∨ (gS p ∈ T ∧ r.map st = r.map st') then
        (if π.side then wrun sym T b c₁ π.on st' D st else wrun sym T b c₂ π.on st' D st)
      else
        (if π.side then offrun c₂ (steer c₂ D) st else offrun c₁ (steer c₁ D) st)
  | .rsite i c c', π, st', D, st =>
      if Disjoint (writes c ∪ writes c') D ∨ decide (rS i ∈ T) = π.side then
        (if π.side then wrun sym T b c' π.on st' D st else wrun sym T b c π.on st' D st)
      else
        (if π.side then offrun c (steer c D) st else offrun c' (steer c' D) st)

end Path

/-! ## Indicators -/

section Core

variable [DecidableEq Var] [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep]

/-- `1` if the state `st` has the values of the reference state `st'` on `D`, and `0` otherwise. -/
def ind (D : Finset Var) (st' st : Var → WVal Fn Pd Sym) : ℚ :=
  if ∀ v ∈ D, st v = st' v then 1 else 0

omit [DecidableEq Var] [DecidableEq Rep] in
theorem ind_eq_zero {D : Finset Var} {st' st : Var → WVal Fn Pd Sym} {v : Var} (hv : v ∈ D)
    (hne : st v ≠ st' v) : ind D st' st = 0 := by
  unfold ind
  rw [ite_eq_right fun h => hne (h v hv)]

omit [DecidableEq Var] [DecidableEq Rep] in
theorem ind_congr {D : Finset Var} {st₁' st₁ st₂' st₂ : Var → WVal Fn Pd Sym}
    (h : ∀ v ∈ D, st₁ v = st₂ v) (h' : ∀ v ∈ D, st₁' v = st₂' v) :
    ind D st₁' st₁ = ind D st₂' st₂ := by
  unfold ind
  refine if_congr ⟨fun H v hv => ?_, fun H v hv => ?_⟩ rfl rfl
  · rw [← h v hv, ← h' v hv]; exact H v hv
  · rw [h v hv, h' v hv]; exact H v hv

omit [DecidableEq Rep] in
theorem ind_union (A B : Finset Var) (st' st : Var → WVal Fn Pd Sym) :
    ind (A ∪ B) st' st = ind A st' st * ind B st' st := by
  unfold ind
  by_cases hA : ∀ v ∈ A, st v = st' v
  · by_cases hB : ∀ v ∈ B, st v = st' v
    · have hAB : ∀ v ∈ A ∪ B, st v = st' v := fun v hv =>
        (Finset.mem_union.mp hv).elim (hA v) (hB v)
      rw [ite_eq_left hAB, ite_eq_left hA, ite_eq_left hB, mul_one]
    · have hAB : ¬∀ v ∈ A ∪ B, st v = st' v := fun H =>
        hB fun v hv => H v (Finset.mem_union_right _ hv)
      rw [ite_eq_right hAB, ite_eq_right hB, mul_zero]
  · have hAB : ¬∀ v ∈ A ∪ B, st v = st' v := fun H =>
      hA fun v hv => H v (Finset.mem_union_left _ hv)
    rw [ite_eq_right hAB, ite_eq_right hA, zero_mul]

omit [DecidableEq Rep] in
theorem ind_toFinset (r : List Var) (st' st : Var → WVal Fn Pd Sym) :
    ind r.toFinset st' st = if r.map st = r.map st' then 1 else 0 := by
  unfold ind
  refine if_congr ?_ rfl rfl
  rw [List.map_inj_left]
  simp only [List.mem_toFinset]

omit [DecidableEq Rep] in
/-- A statement that writes a demanded variable `x`: good if a condition holds, else bad. -/
theorem ind_update_hit {D : Finset Var} {x : Var} (hx : x ∈ D) (st' st : Var → WVal Fn Pd Sym)
    (g : WVal Fn Pd Sym) (hg : g ≠ vBad) (cond : Prop) [Decidable cond] :
    ind D (Function.update st' x g) (Function.update st x (if cond then g else vBad))
      = (if cond then 1 else 0) * ind (D.erase x) st' st := by
  by_cases hc : cond
  · rw [ite_eq_left hc, ite_eq_left hc, one_mul]
    unfold ind
    refine if_congr ⟨fun H v hv => ?_, fun H v hv => ?_⟩ rfl rfl
    · have hvx : v ≠ x := Finset.ne_of_mem_erase hv
      have hH := H v (Finset.mem_of_mem_erase hv)
      rwa [Function.update_of_ne hvx, Function.update_of_ne hvx] at hH
    · by_cases hvx : v = x
      · rw [hvx, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hvx, Function.update_of_ne hvx]
        exact H v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
  · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
    refine ind_eq_zero hx ?_
    rw [Function.update_self, Function.update_self]
    exact fun h => hg h.symm

omit [DecidableEq Rep] in
/-- A statement that writes a variable outside the demand set. -/
theorem ind_update_miss {D : Finset Var} {x : Var} (hx : x ∉ D) (st' st : Var → WVal Fn Pd Sym)
    (g g' : WVal Fn Pd Sym) :
    ind D (Function.update st' x g) (Function.update st x g') = ind D st' st := by
  refine ind_congr (fun v hv => ?_) (fun v hv => ?_)
  · have hvx : v ≠ x := fun e => hx (e ▸ hv)
    exact Function.update_of_ne hvx _ _
  · have hvx : v ≠ x := fun e => hx (e ▸ hv)
    exact Function.update_of_ne hvx _ _

omit [DecidableEq Var] [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
theorem unanimity_empty (b : Fin n → Bool) : unanimity ∅ b = 1 := by
  simp [unanimity]

omit [DecidableEq Var] [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
theorem unanimity_singleton (c : Fin n) (b : Fin n → Bool) :
    unanimity {c} b = if b c = true then 1 else 0 := by
  simp [unanimity]

omit [DecidableEq Var] [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
theorem unanimity_union (A B : Finset (Fin n)) (b : Fin n → Bool) :
    unanimity (A ∪ B) b = unanimity A b * unanimity B b := by
  unfold unanimity
  by_cases hA : ∀ c ∈ A, b c = true
  · by_cases hB : ∀ c ∈ B, b c = true
    · have hAB : ∀ c ∈ A ∪ B, b c = true := fun c hc =>
        (Finset.mem_union.mp hc).elim (hA c) (hB c)
      rw [ite_eq_left hAB, ite_eq_left hA, ite_eq_left hB, mul_one]
    · have hAB : ¬∀ c ∈ A ∪ B, b c = true := fun H =>
        hB fun c hc => H c (Finset.mem_union_right _ hc)
      rw [ite_eq_right hAB, ite_eq_right hB, mul_zero]
  · have hAB : ¬∀ c ∈ A ∪ B, b c = true := fun H =>
      hA fun c hc => H c (Finset.mem_union_left _ hc)
    rw [ite_eq_right hAB, ite_eq_right hA, zero_mul]

/-! ## Frames and values -/

omit [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
theorem ref_of_notMem_writes (sym : Fin n → Sym) (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (st : Var → WVal Fn Pd Sym) (v : Var), v ∉ writes c →
      ref sym c π st v = st v := by
  induction c with
  | skip => intro π st v _; rfl
  | assign x e r =>
    intro π st v hv
    have hvx : v ≠ x := by simpa [writes] using hv
    simp only [ref]
    exact Function.update_of_ne hvx _ _
  | draw c x a =>
    intro π st v hv
    have hvx : v ≠ x := by simpa [writes] using hv
    simp only [ref]
    exact Function.update_of_ne hvx _ _
  | msite c y x a =>
    intro π st v hv
    have hvy : v ≠ y := by simpa [writes] using hv
    simp only [ref]
    exact Function.update_of_ne hvy _ _
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π st v hv
    simp only [writes, Finset.mem_union, not_or] at hv
    simp only [ref]
    rw [ih₂ _ _ v hv.2, ih₁ _ _ v hv.1]
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π st v hv
    simp only [writes, Finset.mem_union, not_or] at hv
    simp only [ref]
    split
    · exact ih₁ _ _ v hv.1
    · exact ih₂ _ _ v hv.2
  | rsite i c c' ih ih' =>
    intro π st v hv
    simp only [writes, Finset.mem_union, not_or] at hv
    simp only [ref]
    split
    · exact ih' _ _ v hv.2
    · exact ih _ _ v hv.1

omit [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
theorem offrun_of_notMem_writes (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (st : Var → WVal Fn Pd Sym) (v : Var), v ∉ writes c →
      offrun c π st v = st v := by
  induction c with
  | skip => intro π st v _; rfl
  | assign x e r =>
    intro π st v hv
    have hvx : v ≠ x := by simpa [writes] using hv
    simp only [offrun]
    exact Function.update_of_ne hvx _ _
  | draw c x a =>
    intro π st v hv
    have hvx : v ≠ x := by simpa [writes] using hv
    simp only [offrun]
    exact Function.update_of_ne hvx _ _
  | msite c y x a =>
    intro π st v hv
    have hvy : v ≠ y := by simpa [writes] using hv
    simp only [offrun]
    exact Function.update_of_ne hvy _ _
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π st v hv
    simp only [writes, Finset.mem_union, not_or] at hv
    simp only [offrun]
    rw [ih₂ _ _ v hv.2, ih₁ _ _ v hv.1]
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π st v hv
    simp only [writes, Finset.mem_union, not_or] at hv
    simp only [offrun]
    split
    · exact ih₁ _ _ v hv.1
    · exact ih₂ _ _ v hv.2
  | rsite i c c' ih ih' =>
    intro π st v hv
    simp only [writes, Finset.mem_union, not_or] at hv
    simp only [offrun]
    split
    · exact ih' _ _ v hv.2
    · exact ih _ _ v hv.1

theorem wrun_of_notMem_writes (sym : Fin n → Sym) (T : Finset (Sw n Pd Rep)) (b : Fin n → Bool)
    (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (st' : Var → WVal Fn Pd Sym) (D : Finset Var) (st : Var → WVal Fn Pd Sym)
      (v : Var), v ∉ writes c → wrun sym T b c π st' D st v = st v := by
  induction c with
  | skip => intro π st' D st v _; rfl
  | assign x e r =>
    intro π st' D st v hv
    have hvx : v ≠ x := by simpa [writes] using hv
    simp only [wrun]
    exact Function.update_of_ne hvx _ _
  | draw c x a =>
    intro π st' D st v hv
    have hvx : v ≠ x := by simpa [writes] using hv
    simp only [wrun]
    exact Function.update_of_ne hvx _ _
  | msite c y x a =>
    intro π st' D st v hv
    have hvy : v ≠ y := by simpa [writes] using hv
    simp only [wrun]
    exact Function.update_of_ne hvy _ _
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π st' D st v hv
    simp only [writes, Finset.mem_union, not_or] at hv
    simp only [wrun]
    rw [ih₂ _ _ _ _ v hv.2, ih₁ _ _ _ _ v hv.1]
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π st' D st v hv
    simp only [writes, Finset.mem_union, not_or] at hv
    simp only [wrun]
    split
    · split
      · exact ih₁ _ _ _ _ v hv.1
      · exact ih₂ _ _ _ _ v hv.2
    · split
      · exact offrun_of_notMem_writes c₂ _ st v hv.2
      · exact offrun_of_notMem_writes c₁ _ st v hv.1
  | rsite i c c' ih ih' =>
    intro π st' D st v hv
    simp only [writes, Finset.mem_union, not_or] at hv
    simp only [wrun]
    split
    · split
      · exact ih' _ _ _ _ v hv.2
      · exact ih _ _ _ _ v hv.1
    · split
      · exact offrun_of_notMem_writes c _ st v hv.1
      · exact offrun_of_notMem_writes c' _ st v hv.2

omit [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
/-- A part that `π` does not enter leaves a variable unchanged or makes it bad. -/
theorem offrun_val (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (st : Var → WVal Fn Pd Sym) (v : Var),
      offrun c π st v = st v ∨ offrun c π st v = vBad := by
  induction c with
  | skip => intro π st v; exact Or.inl rfl
  | assign x e r =>
    intro π st v
    simp only [offrun]
    by_cases hvx : v = x
    · right; rw [hvx, Function.update_self]
    · left; exact Function.update_of_ne hvx _ _
  | draw c x a =>
    intro π st v
    simp only [offrun]
    by_cases hvx : v = x
    · right; rw [hvx, Function.update_self]
    · left; exact Function.update_of_ne hvx _ _
  | msite c y x a =>
    intro π st v
    simp only [offrun]
    by_cases hvy : v = y
    · right; rw [hvy, Function.update_self]
    · left; exact Function.update_of_ne hvy _ _
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π st v
    simp only [offrun]
    rcases ih₂ π.snd (offrun c₁ π.fst st) v with h | h
    · rw [h]; exact ih₁ π.fst st v
    · exact Or.inr h
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π st v
    simp only [offrun]
    split
    · exact ih₁ _ _ _
    · exact ih₂ _ _ _
  | rsite i c c' ih ih' =>
    intro π st v
    simp only [offrun]
    split
    · exact ih' _ _ _
    · exact ih _ _ _

/-- The witness run leaves a variable unchanged, makes it bad, or writes the good value of a
statement of the command. -/
theorem wrun_val (sym : Fin n → Sym) (T : Finset (Sw n Pd Rep)) (b : Fin n → Bool)
    (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (st' : Var → WVal Fn Pd Sym) (D : Finset Var) (st : Var → WVal Fn Pd Sym)
      (v : Var), wrun sym T b c π st' D st v = st v ∨ wrun sym T b c π st' D st v = vBad ∨
        ∃ s ∈ syms sym c, wrun sym T b c π st' D st v = vGood s := by
  induction c with
  | skip => intro π st' D st v; exact Or.inl rfl
  | assign x e r =>
    intro π st' D st v
    simp only [wrun, syms]
    by_cases hvx : v = x
    · rw [hvx, Function.update_self]
      by_cases hc : r.map st = r.map st'
      · rw [ite_eq_left hc]
        exact Or.inr (Or.inr ⟨fnS e, Finset.mem_singleton_self _, rfl⟩)
      · rw [ite_eq_right hc]
        exact Or.inr (Or.inl rfl)
    · left; exact Function.update_of_ne hvx _ _
  | draw c x a =>
    intro π st' D st v
    simp only [wrun, syms]
    by_cases hvx : v = x
    · rw [hvx, Function.update_self]
      by_cases hc : a.map st = a.map st' ∧ b c = true
      · rw [ite_eq_left hc]
        exact Or.inr (Or.inr ⟨kS (sym c), Finset.mem_singleton_self _, rfl⟩)
      · rw [ite_eq_right hc]
        exact Or.inr (Or.inl rfl)
    · left; exact Function.update_of_ne hvx _ _
  | msite c y x a =>
    intro π st' D st v
    simp only [wrun, syms]
    by_cases hvy : v = y
    · rw [hvy, Function.update_self]
      by_cases hc : a.map st = a.map st' ∧ b c = true
      · rw [ite_eq_left hc]
        exact Or.inr (Or.inr ⟨kS (sym c), Finset.mem_singleton_self _, rfl⟩)
      · rw [ite_eq_right hc]
        exact Or.inr (Or.inl rfl)
    · left; exact Function.update_of_ne hvy _ _
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π st' D st v
    simp only [wrun, syms]
    rcases ih₂ π.snd (ref sym c₁ π.fst st') D (wrun sym T b c₁ π.fst st' (dem c₂ π.snd D) st) v
      with h | h | ⟨s, hs, h⟩
    · rw [h]
      rcases ih₁ π.fst st' (dem c₂ π.snd D) st v with h' | h' | ⟨s, hs, h'⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨s, Finset.mem_union_left _ hs, h'⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨s, Finset.mem_union_right _ hs, h⟩)
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π st' D st v
    simp only [wrun, syms]
    split
    · split
      · rcases ih₁ π.on st' D st v with h | h | ⟨s, hs, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨s, Finset.mem_union_left _ hs, h⟩)
      · rcases ih₂ π.on st' D st v with h | h | ⟨s, hs, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨s, Finset.mem_union_right _ hs, h⟩)
    · split
      · rcases offrun_val c₂ (steer c₂ D) st v with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases offrun_val c₁ (steer c₁ D) st v with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
  | rsite i c c' ih ih' =>
    intro π st' D st v
    simp only [wrun, syms]
    split
    · split
      · rcases ih' π.on st' D st v with h | h | ⟨s, hs, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨s, Finset.mem_union_right _ hs, h⟩)
      · rcases ih π.on st' D st v with h | h | ⟨s, hs, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨s, Finset.mem_union_left _ hs, h⟩)
    · split
      · rcases offrun_val c (steer c D) st v with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases offrun_val c' (steer c' D) st v with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)

omit [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
/-- The reference run writes no bad value. -/
theorem ref_ne_bad (sym : Fin n → Sym) (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (st : Var → WVal Fn Pd Sym), (∀ v, st v ≠ vBad) →
      ∀ v, ref sym c π st v ≠ vBad := by
  induction c with
  | skip => intro π st h v; exact h v
  | assign x e r =>
    intro π st h v
    simp only [ref]
    by_cases hvx : v = x
    · rw [hvx, Function.update_self]; simp
    · rw [Function.update_of_ne hvx]; exact h v
  | draw c x a =>
    intro π st h v
    simp only [ref]
    by_cases hvx : v = x
    · rw [hvx, Function.update_self]; simp
    · rw [Function.update_of_ne hvx]; exact h v
  | msite c y x a =>
    intro π st h v
    simp only [ref]
    by_cases hvy : v = y
    · rw [hvy, Function.update_self]; simp
    · rw [Function.update_of_ne hvy]; exact h v
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π st h
    simp only [ref]
    exact ih₂ _ _ (ih₁ _ _ h)
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π st h v
    simp only [ref]
    split
    · exact ih₁ _ _ h v
    · exact ih₂ _ _ h v
  | rsite i c c' ih ih' =>
    intro π st h v
    simp only [ref]
    split
    · exact ih' _ _ h v
    · exact ih _ _ h v

omit [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
theorem dem_of_disjoint (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (D : Finset Var), Disjoint (writes c) D → dem c π D = D := by
  induction c with
  | skip => intro π D _; rfl
  | assign x e r =>
    intro π D h
    have hx : x ∉ D := by simpa [writes] using h
    simp only [dem]
    rw [ite_eq_right hx]
  | draw c x a =>
    intro π D h
    have hx : x ∉ D := by simpa [writes] using h
    simp only [dem]
    rw [ite_eq_right hx]
  | msite c y x a =>
    intro π D h
    have hy : y ∉ D := by simpa [writes] using h
    simp only [dem]
    rw [ite_eq_right hy]
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π D h
    simp only [writes, Finset.disjoint_union_left] at h
    simp only [dem]
    rw [ih₂ _ _ h.2, ih₁ _ _ h.1]
  | ite p r c₁ c₂ _ _ =>
    intro π D h
    simp only [writes] at h
    simp only [dem]
    rw [ite_eq_left h]
  | rsite i c c' _ _ =>
    intro π D h
    simp only [writes] at h
    simp only [dem]
    rw [ite_eq_left h]

omit [DecidableEq Fn] [DecidableEq Sym] in
theorem sw_subset_swAll (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (D : Finset Var), sw c π D ⊆ swAll c := by
  induction c with
  | skip => intro π D; simp [sw]
  | assign x e r => intro π D; simp [sw]
  | draw c x a => intro π D; simp [sw]
  | msite c y x a => intro π D; simp [sw]
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π D
    simp only [sw, swAll]
    exact Finset.union_subset_union (ih₁ _ _) (ih₂ _ _)
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π D
    simp only [sw, swAll]
    split
    · exact Finset.empty_subset _
    · refine Finset.insert_subset_insert _ ?_
      split
      · exact (ih₁ _ _).trans Finset.subset_union_left
      · exact (ih₂ _ _).trans Finset.subset_union_right
  | rsite i c c' ih ih' =>
    intro π D
    simp only [sw, swAll]
    split
    · exact Finset.empty_subset _
    · refine Finset.insert_subset_insert _ ?_
      split
      · exact (ih' _ _).trans Finset.subset_union_right
      · exact (ih _ _).trans Finset.subset_union_left

omit [DecidableEq Var] [DecidableEq Rep] in
theorem csyms_subset_syms (sym : Fin n → Sym) (c : Cmd n Var Fn Pd Rep) :
    csyms sym c ⊆ syms sym c := by
  induction c with
  | skip => simp [csyms]
  | assign x e r => simp [csyms]
  | draw c x a => simp [csyms]
  | msite c y x a => simp [csyms]
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [csyms, syms]
    exact Finset.union_subset_union ih₁ ih₂
  | ite p r c₁ c₂ _ _ => simp only [csyms, syms]; exact subset_refl _
  | rsite i c c' _ _ => simp only [csyms, syms]; exact subset_refl _

/-- The witness run depends on `T` only through the switches of the command. -/
theorem wrun_congr_T (sym : Fin n → Sym) (b : Fin n → Bool) {T T' : Finset (Sw n Pd Rep)}
    (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (st' : Var → WVal Fn Pd Sym) (D : Finset Var) (st : Var → WVal Fn Pd Sym),
      (∀ s ∈ swAll c, s ∈ T ↔ s ∈ T') →
      wrun sym T b c π st' D st = wrun sym T' b c π st' D st := by
  induction c with
  | skip => intro π st' D st _; rfl
  | assign x e r => intro π st' D st _; rfl
  | draw c x a => intro π st' D st _; rfl
  | msite c y x a => intro π st' D st _; rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π st' D st h
    simp only [wrun]
    rw [ih₁ _ _ _ _ fun s hs => h s (by simp [swAll, hs]),
      ih₂ _ _ _ _ fun s hs => h s (by simp [swAll, hs])]
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π st' D st h
    simp only [wrun]
    rw [ih₁ π.on st' D st fun s hs => h s (by simp [swAll, hs]),
      ih₂ π.on st' D st fun s hs => h s (by simp [swAll, hs])]
    simp only [h (gS p) (by simp [swAll])]
  | rsite i c c' ih ih' =>
    intro π st' D st h
    simp only [wrun]
    rw [ih π.on st' D st fun s hs => h s (by simp [swAll, hs]),
      ih' π.on st' D st fun s hs => h s (by simp [swAll, hs])]
    simp only [h (rS i) (by simp [swAll])]

/-! ## Innermost relevant compounds are direct; steering -/

/-- Lemma 6.3. If no relevant compound lies on `π` inside the command, then either the reference
run ends with a good value of a statement of the command in a demanded variable, or the command
writes no demanded variable. -/
theorem innermost (sym : Fin n → Sym) (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (D : Finset Var) (st' : Var → WVal Fn Pd Sym), sw c π D = ∅ →
      (∃ v ∈ D, ∃ s ∈ syms sym c, ref sym c π st' v = vGood s) ∨ Disjoint (writes c) D := by
  classical
  induction c with
  | skip => intro π D st' _; right; simp [writes]
  | assign x e r =>
    intro π D st' _
    by_cases hx : x ∈ D
    · left; exact ⟨x, hx, fnS e, by simp [syms], by simp [ref]⟩
    · right; simpa [writes] using hx
  | draw c x a =>
    intro π D st' _
    by_cases hx : x ∈ D
    · left; exact ⟨x, hx, kS (sym c), by simp [syms], by simp [ref]⟩
    · right; simpa [writes] using hx
  | msite c y x a =>
    intro π D st' _
    by_cases hy : y ∈ D
    · left; exact ⟨y, hy, kS (sym c), by simp [syms], by simp [ref]⟩
    · right; simpa [writes] using hy
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π D st' h
    simp only [sw, Finset.union_eq_empty] at h
    rcases ih₂ π.snd D (ref sym c₁ π.fst st') h.2 with ⟨v, hv, s, hs, hr⟩ | hd₂
    · left
      exact ⟨v, hv, s, by simp [syms, hs], by simp only [ref]; exact hr⟩
    · have h₁ := h.1
      rw [dem_of_disjoint c₂ π.snd D hd₂] at h₁
      rcases ih₁ π.fst D st' h₁ with ⟨v, hv, s, hs, hr⟩ | hd₁
      · left
        refine ⟨v, hv, s, by simp [syms, hs], ?_⟩
        simp only [ref]
        rw [ref_of_notMem_writes sym c₂ π.snd _ v (Finset.disjoint_right.mp hd₂ hv)]
        exact hr
      · right
        simp only [writes]
        exact Finset.disjoint_union_left.mpr ⟨hd₁, hd₂⟩
  | ite p r c₁ c₂ _ _ =>
    intro π D st' h
    right
    by_contra hd
    simp only [writes] at hd
    simp only [sw] at h
    rw [ite_eq_right hd] at h
    exact (Finset.insert_nonempty _ _).ne_empty h
  | rsite i c c' _ _ =>
    intro π D st' h
    right
    by_contra hd
    simp only [writes] at hd
    simp only [sw] at h
    rw [ite_eq_right hd] at h
    exact (Finset.insert_nonempty _ _).ne_empty h

omit [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
/-- Steering: if a part writes a variable of `W`, its steered run makes a variable of `W` bad. -/
theorem offrun_steer (c : Cmd n Var Fn Pd Rep) :
    ∀ (W : Finset Var) (st : Var → WVal Fn Pd Sym), ¬Disjoint (writes c) W →
      ∃ v ∈ W, offrun c (steer c W) st v = vBad := by
  induction c with
  | skip => intro W st h; exact absurd (by simp [writes]) h
  | assign x e r =>
    intro W st h
    have hx : x ∈ W := by simpa [writes] using h
    exact ⟨x, hx, by simp [offrun]⟩
  | draw c x a =>
    intro W st h
    have hx : x ∈ W := by simpa [writes] using h
    exact ⟨x, hx, by simp [offrun]⟩
  | msite c y x a =>
    intro W st h
    have hy : y ∈ W := by simpa [writes] using h
    exact ⟨y, hy, by simp [offrun]⟩
  | seq c₁ c₂ ih₁ ih₂ =>
    intro W st h
    simp only [steer, offrun, Pth.fst, Pth.snd]
    by_cases h₂ : Disjoint (writes c₂) W
    · have h₁ : ¬Disjoint (writes c₁) W := fun h₁ =>
        h (by simp only [writes]; exact Finset.disjoint_union_left.mpr ⟨h₁, h₂⟩)
      obtain ⟨v, hv, hb⟩ := ih₁ W st h₁
      refine ⟨v, hv, ?_⟩
      rw [offrun_of_notMem_writes c₂ _ _ v (Finset.disjoint_right.mp h₂ hv)]
      exact hb
    · exact ih₂ W _ h₂
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro W st h
    simp only [steer]
    by_cases h₁ : Disjoint (writes c₁) W
    · have h₂ : ¬Disjoint (writes c₂) W := fun h₂ =>
        h (by simp only [writes]; exact Finset.disjoint_union_left.mpr ⟨h₁, h₂⟩)
      rw [ite_eq_left h₁]
      simp only [offrun, Pth.side, Pth.on, Bool.false_eq_true]
      exact ih₂ W st h₂
    · rw [ite_eq_right h₁]
      simp only [offrun, Pth.side, Pth.on]
      exact ih₁ W st h₁
  | rsite i c c' ih ih' =>
    intro W st h
    simp only [steer]
    by_cases h₁ : Disjoint (writes c') W
    · have h₂ : ¬Disjoint (writes c) W := fun h₂ =>
        h (by simp only [writes]; exact Finset.disjoint_union_left.mpr ⟨h₂, h₁⟩)
      rw [ite_eq_left h₁]
      simp only [offrun, Pth.side, Pth.on, Bool.false_eq_true]
      exact ih W st h₂
    · rw [ite_eq_right h₁]
      simp only [offrun, Pth.side, Pth.on]
      exact ih' W st h₁

/-- No variable holds the good value of a symbol of `S`. -/
def NoGood (S : Finset (Symb Fn Pd Sym)) (st : Var → WVal Fn Pd Sym) : Prop :=
  ∀ v, ∀ s ∈ S, st v ≠ vGood s

/-- Step 4 of Lemma 6.5. Leaving `π` at an innermost relevant compound is seen at the end of
the compound: some demanded variable does not hold its reference value. -/
theorem ind_offrun_eq_zero (sym : Fin n → Sym) (cOn cOff : Cmd n Var Fn Pd Rep) (π : Pth)
    (D : Finset Var) (st' st : Var → WVal Fn Pd Sym) (hS : sw cOn π D = ∅)
    (hrel : ¬Disjoint (writes cOn ∪ writes cOff) D) (hng : NoGood (syms sym cOn) st)
    (hnb : ∀ v, st' v ≠ vBad) :
    ind D (ref sym cOn π st') (offrun cOff (steer cOff D) st) = 0 := by
  rcases innermost sym cOn π D st' hS with ⟨v, hv, s, hs, hr⟩ | hd
  · refine ind_eq_zero hv ?_
    rw [hr]
    rcases offrun_val cOff (steer cOff D) st v with h | h
    · rw [h]; exact hng v s hs
    · rw [h]; simp
  · have hoff : ¬Disjoint (writes cOff) D := fun h =>
      hrel (Finset.disjoint_union_left.mpr ⟨hd, h⟩)
    obtain ⟨v, hv, hb⟩ := offrun_steer cOff D st hoff
    refine ind_eq_zero hv ?_
    rw [hb, ref_of_notMem_writes sym cOn π st' v (Finset.disjoint_right.mp hd hv)]
    exact fun h => hnb v h.symm

omit [DecidableEq Var] [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
theorem NoGood.mono {S S' : Finset (Symb Fn Pd Sym)} {st : Var → WVal Fn Pd Sym}
    (h : NoGood S st) (hS : S' ⊆ S) : NoGood S' st :=
  fun v s hs => h v s (hS hs)

/-! ## The alternating sum of the witness runs -/

/-- **Lemma 6.5 and Theorem 6.6 (i), as one statement about the witness runs.** Let the command
satisfy the symbol discipline, let `st` hold no good value of a symbol inside a compound of the
command, and let the reference state `st'` hold no bad value. Then the alternating sum, over the
sets `T` of switches of `π`, of the indicator that the witness run ends with the reference values
on `D`, equals `sgn` times the indicator that `st` has the reference values on the demand at the
start, times the indicator that every slice draw of `π` has bit one. -/
theorem mobius_wrun (sym : Fin n → Sym) (b : Fin n → Bool) (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (D : Finset Var) (st' st : Var → WVal Fn Pd Sym),
      Lin sym c → NoGood (csyms sym c) st → (∀ v, st' v ≠ vBad) →
      mobius (fun T => ind D (ref sym c π st') (wrun sym T b c π st' D st)) (sw c π D)
        = sgn c π D * ind (dem c π D) st' st * unanimity (slice c π D) b := by
  induction c with
  | skip =>
    intro π D st' st _ _ _
    simp only [sw, sgn, dem, slice, ref, wrun]
    rw [mobius_empty, unanimity_empty]
    ring
  | assign x e r =>
    intro π D st' st _ _ _
    simp only [sw, sgn, dem, slice, ref, wrun]
    rw [mobius_empty, unanimity_empty]
    by_cases hx : x ∈ D
    · rw [ite_eq_left hx, ind_update_hit hx st' st _ (by simp) _, ind_union, ind_toFinset]
      ring
    · rw [ite_eq_right hx, ind_update_miss hx]
      ring
  | draw c x a =>
    intro π D st' st _ _ _
    simp only [sw, sgn, dem, slice, ref, wrun]
    rw [mobius_empty]
    by_cases hx : x ∈ D
    · rw [ite_eq_left hx, ite_eq_left hx, ind_update_hit hx st' st _ (by simp) _, ind_union,
        ind_toFinset, unanimity_singleton]
      by_cases h1 : a.map st = a.map st' <;> by_cases h2 : b c = true <;> simp [h1, h2]
    · rw [ite_eq_right hx, ite_eq_right hx, ind_update_miss hx, unanimity_empty]
      ring
  | msite c y x a =>
    intro π D st' st _ _ _
    simp only [sw, sgn, dem, slice, ref, wrun]
    rw [mobius_empty]
    by_cases hy : y ∈ D
    · rw [ite_eq_left hy, ite_eq_left hy, ind_update_hit hy st' st _ (by simp) _, ind_union,
        ind_toFinset, unanimity_singleton]
      by_cases h1 : a.map st = a.map st' <;> by_cases h2 : b c = true <;> simp [h1, h2]
    · rw [ite_eq_right hy, ite_eq_right hy, ind_update_miss hy, unanimity_empty]
      ring
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π D st' st hlin hng hnb
    obtain ⟨l₁, l₂, -, hsc, hsw⟩ := hlin
    have hS₁ := sw_subset_swAll c₁ π.fst (dem c₂ π.snd D)
    have hS₂ := sw_subset_swAll c₂ π.snd D
    have hdisj : Disjoint (sw c₁ π.fst (dem c₂ π.snd D)) (sw c₂ π.snd D) :=
      Finset.disjoint_of_subset_left hS₁ (Finset.disjoint_of_subset_right hS₂ hsw)
    have hng₁ : NoGood (csyms sym c₁) st := hng.mono (by simp [csyms])
    have hinner : ∀ A, A ⊆ sw c₁ π.fst (dem c₂ π.snd D) →
        mobius (fun B => ind D (ref sym c₂ π.snd (ref sym c₁ π.fst st'))
            (wrun sym (A ∪ B) b c₂ π.snd (ref sym c₁ π.fst st') D
              (wrun sym (A ∪ B) b c₁ π.fst st' (dem c₂ π.snd D) st))) (sw c₂ π.snd D)
          = sgn c₂ π.snd D * ind (dem c₂ π.snd D) (ref sym c₁ π.fst st')
              (wrun sym A b c₁ π.fst st' (dem c₂ π.snd D) st)
            * unanimity (slice c₂ π.snd D) b := by
      intro A hA
      have hng₂ : NoGood (csyms sym c₂)
          (wrun sym A b c₁ π.fst st' (dem c₂ π.snd D) st) := by
        intro v s hs
        rcases wrun_val sym A b c₁ π.fst st' (dem c₂ π.snd D) st v with h | h | ⟨s', hs', h⟩
        · rw [h]; exact hng v s (by simp [csyms, hs])
        · rw [h]; simp
        · rw [h]
          intro he
          have hss : s' = s := by simpa using he
          exact Finset.disjoint_left.mp hsc hs' (hss ▸ hs)
      rw [← ih₂ π.snd D (ref sym c₁ π.fst st')
        (wrun sym A b c₁ π.fst st' (dem c₂ π.snd D) st) l₂ hng₂ (ref_ne_bad sym c₁ π.fst st' hnb)]
      refine mobius_congr fun B hB => ?_
      have e₁ : wrun sym (A ∪ B) b c₁ π.fst st' (dem c₂ π.snd D) st
          = wrun sym A b c₁ π.fst st' (dem c₂ π.snd D) st := by
        refine wrun_congr_T sym b c₁ _ _ _ _ fun s hs => ?_
        have hsB : s ∉ B := fun h => Finset.disjoint_left.mp hsw hs (hS₂ (hB h))
        simp [hsB]
      have e₂ : ∀ st₀, wrun sym (A ∪ B) b c₂ π.snd (ref sym c₁ π.fst st') D st₀
          = wrun sym B b c₂ π.snd (ref sym c₁ π.fst st') D st₀ := by
        intro st₀
        refine wrun_congr_T sym b c₂ _ _ _ _ fun s hs => ?_
        have hsA : s ∉ A := fun h => Finset.disjoint_right.mp hsw hs (hS₁ (hA h))
        simp [hsA]
      rw [e₁, e₂]
    simp only [sw, sgn, dem, slice, ref, wrun]
    rw [mobius_union hdisj]
    refine (mobius_congr hinner).trans ?_
    rw [mobius_mul_right, mobius_mul_left, ih₁ π.fst (dem c₂ π.snd D) st' st l₁ hng₁ hnb,
      unanimity_union]
    ring
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π D st' st hlin hng hnb
    obtain ⟨l₁, l₂, -, -, -, hp₁, hp₂, -⟩ := hlin
    have hng₁ : NoGood (syms sym c₁) st := hng.mono (by simp [csyms])
    have hng₂ : NoGood (syms sym c₂) st := hng.mono (by simp [csyms])
    by_cases hd : Disjoint (writes c₁ ∪ writes c₂) D
    · -- the compound is not relevant: both runs stay on `π` and change no demanded variable
      have hw : ∀ v ∈ D, v ∉ writes c₁ ∧ v ∉ writes c₂ := fun v hv => by
        have := Finset.disjoint_right.mp hd hv
        simpa [Finset.mem_union, not_or] using this
      simp only [sw, sgn, dem, slice, ref, wrun, hd, true_or, ite_true]
      rw [mobius_empty, unanimity_empty, one_mul, mul_one]
      by_cases hs : π.side = true
      · simp only [hs, ite_true]
        exact ind_congr (fun v hv => wrun_of_notMem_writes sym ∅ b c₁ π.on st' D st v (hw v hv).1)
          (fun v hv => ref_of_notMem_writes sym c₁ π.on st' v (hw v hv).1)
      · have hs' : π.side = false := by simpa using hs
        simp only [hs', Bool.false_eq_true, ite_false]
        exact ind_congr (fun v hv => wrun_of_notMem_writes sym ∅ b c₂ π.on st' D st v (hw v hv).2)
          (fun v hv => ref_of_notMem_writes sym c₂ π.on st' v (hw v hv).2)
    · by_cases hs : π.side = true
      · -- `π` takes the first arm
        have ha : gS p ∉ sw c₁ π.on D := fun h => hp₁ (sw_subset_swAll c₁ π.on D h)
        have E1 : sw (Cmd.ite p r c₁ c₂) π D = insert (gS p) (sw c₁ π.on D) := by
          simp only [sw, hd, hs, ite_true, ite_false]
        have E2 : dem (Cmd.ite p r c₁ c₂) π D = dem c₁ π.on D ∪ r.toFinset := by
          simp only [dem, hd, hs, ite_true, ite_false]
        have E3 : slice (Cmd.ite p r c₁ c₂) π D = slice c₁ π.on D := by
          simp only [slice, hd, hs, ite_true, ite_false]
        have E4 : sgn (Cmd.ite p r c₁ c₂) π D = sgn c₁ π.on D := by
          simp only [sgn, hd, hs, ite_true, ite_false]
        have E5 : ref sym (Cmd.ite p r c₁ c₂) π st' = ref sym c₁ π.on st' := by
          simp only [ref, hs, ite_true]
        have E6 : ∀ T : Finset (Sw n Pd Rep), wrun sym T b (Cmd.ite p r c₁ c₂) π st' D st
            = if gS p ∈ T ∧ r.map st = r.map st' then wrun sym T b c₁ π.on st' D st
              else offrun c₂ (steer c₂ D) st := by
          intro T
          simp only [wrun, hd, false_or, hs, ite_true]
        have hY : sw c₁ π.on D = ∅ →
            ind D (ref sym c₁ π.on st') (offrun c₂ (steer c₂ D) st) = 0 := fun hS =>
          ind_offrun_eq_zero sym c₁ c₂ π.on D st' st hS hd hng₁ hnb
        rw [E1, E2, E3, E4, E5, ind_union, ind_toFinset]
        by_cases hok : r.map st = r.map st'
        · rw [mobius_switch_on ha _
            (fun T => ind D (ref sym c₁ π.on st') (wrun sym T b c₁ π.on st' D st))
            (ind D (ref sym c₁ π.on st') (offrun c₂ (steer c₂ D) st)) ?_ ?_ hY,
            ih₁ π.on D st' st l₁ (hng₁.mono (csyms_subset_syms sym c₁)) hnb, ite_eq_left hok]
          · ring
          · intro T hT
            show ind D (ref sym c₁ π.on st')
                (wrun sym (insert (gS p) T) b (Cmd.ite p r c₁ c₂) π st' D st) = _
            rw [E6, ite_eq_left ⟨Finset.mem_insert_self _ _, hok⟩]
            congr 1
            refine wrun_congr_T sym b c₁ _ _ _ _ fun s hs' => ?_
            have hne : s ≠ gS p := fun e => hp₁ (e ▸ hs')
            simp [hne]
          · intro T hT
            show ind D (ref sym c₁ π.on st') (wrun sym T b (Cmd.ite p r c₁ c₂) π st' D st) = _
            rw [E6, ite_eq_right fun h => ha (hT h.1)]
        · rw [mobius_switch_const ha _
            (ind D (ref sym c₁ π.on st') (offrun c₂ (steer c₂ D) st)) ?_ ?_, ite_eq_right hok]
          · ring
          · intro T hT
            show ind D (ref sym c₁ π.on st')
                (wrun sym (insert (gS p) T) b (Cmd.ite p r c₁ c₂) π st' D st) = _
            rw [E6, ite_eq_right fun h => hok h.2]
          · intro T hT
            show ind D (ref sym c₁ π.on st') (wrun sym T b (Cmd.ite p r c₁ c₂) π st' D st) = _
            rw [E6, ite_eq_right fun h => hok h.2]
      · -- `π` takes the second arm
        have hs' : π.side = false := by simpa using hs
        have hd' : ¬Disjoint (writes c₂ ∪ writes c₁) D := by rwa [Finset.union_comm]
        have ha : gS p ∉ sw c₂ π.on D := fun h => hp₂ (sw_subset_swAll c₂ π.on D h)
        have E1 : sw (Cmd.ite p r c₁ c₂) π D = insert (gS p) (sw c₂ π.on D) := by
          simp only [sw, hd, hs', Bool.false_eq_true, ite_false]
        have E2 : dem (Cmd.ite p r c₁ c₂) π D = dem c₂ π.on D ∪ r.toFinset := by
          simp only [dem, hd, hs', Bool.false_eq_true, ite_false]
        have E3 : slice (Cmd.ite p r c₁ c₂) π D = slice c₂ π.on D := by
          simp only [slice, hd, hs', Bool.false_eq_true, ite_false]
        have E4 : sgn (Cmd.ite p r c₁ c₂) π D = sgn c₂ π.on D := by
          simp only [sgn, hd, hs', Bool.false_eq_true, ite_false]
        have E5 : ref sym (Cmd.ite p r c₁ c₂) π st' = ref sym c₂ π.on st' := by
          simp only [ref, hs', Bool.false_eq_true, ite_false]
        have E6 : ∀ T : Finset (Sw n Pd Rep), wrun sym T b (Cmd.ite p r c₁ c₂) π st' D st
            = if gS p ∈ T ∧ r.map st = r.map st' then wrun sym T b c₂ π.on st' D st
              else offrun c₁ (steer c₁ D) st := by
          intro T
          simp only [wrun, hd, false_or, hs', Bool.false_eq_true, ite_false]
        have hY : sw c₂ π.on D = ∅ →
            ind D (ref sym c₂ π.on st') (offrun c₁ (steer c₁ D) st) = 0 := fun hS =>
          ind_offrun_eq_zero sym c₂ c₁ π.on D st' st hS hd' hng₂ hnb
        rw [E1, E2, E3, E4, E5, ind_union, ind_toFinset]
        by_cases hok : r.map st = r.map st'
        · rw [mobius_switch_on ha _
            (fun T => ind D (ref sym c₂ π.on st') (wrun sym T b c₂ π.on st' D st))
            (ind D (ref sym c₂ π.on st') (offrun c₁ (steer c₁ D) st)) ?_ ?_ hY,
            ih₂ π.on D st' st l₂ (hng₂.mono (csyms_subset_syms sym c₂)) hnb, ite_eq_left hok]
          · ring
          · intro T hT
            show ind D (ref sym c₂ π.on st')
                (wrun sym (insert (gS p) T) b (Cmd.ite p r c₁ c₂) π st' D st) = _
            rw [E6, ite_eq_left ⟨Finset.mem_insert_self _ _, hok⟩]
            congr 1
            refine wrun_congr_T sym b c₂ _ _ _ _ fun s hs'' => ?_
            have hne : s ≠ gS p := fun e => hp₂ (e ▸ hs'')
            simp [hne]
          · intro T hT
            show ind D (ref sym c₂ π.on st') (wrun sym T b (Cmd.ite p r c₁ c₂) π st' D st) = _
            rw [E6, ite_eq_right fun h => ha (hT h.1)]
        · rw [mobius_switch_const ha _
            (ind D (ref sym c₂ π.on st') (offrun c₁ (steer c₁ D) st)) ?_ ?_, ite_eq_right hok]
          · ring
          · intro T hT
            show ind D (ref sym c₂ π.on st')
                (wrun sym (insert (gS p) T) b (Cmd.ite p r c₁ c₂) π st' D st) = _
            rw [E6, ite_eq_right fun h => hok h.2]
          · intro T hT
            show ind D (ref sym c₂ π.on st') (wrun sym T b (Cmd.ite p r c₁ c₂) π st' D st) = _
            rw [E6, ite_eq_right fun h => hok h.2]
  | rsite i c c' ih ih' =>
    intro π D st' st hlin hng hnb
    obtain ⟨l, l', -, hi, hi', -⟩ := hlin
    have hngc : NoGood (syms sym c) st := hng.mono (by simp [csyms])
    have hngc' : NoGood (syms sym c') st := hng.mono (by simp [csyms])
    by_cases hd : Disjoint (writes c ∪ writes c') D
    · have hw : ∀ v ∈ D, v ∉ writes c ∧ v ∉ writes c' := fun v hv => by
        have := Finset.disjoint_right.mp hd hv
        simpa [Finset.mem_union, not_or] using this
      simp only [sw, sgn, dem, slice, ref, wrun, hd, true_or, ite_true]
      rw [mobius_empty, unanimity_empty, one_mul, mul_one]
      by_cases hs : π.side = true
      · simp only [hs, ite_true]
        exact ind_congr
          (fun v hv => wrun_of_notMem_writes sym ∅ b c' π.on st' D st v (hw v hv).2)
          (fun v hv => ref_of_notMem_writes sym c' π.on st' v (hw v hv).2)
      · have hs' : π.side = false := by simpa using hs
        simp only [hs', Bool.false_eq_true, ite_false]
        exact ind_congr
          (fun v hv => wrun_of_notMem_writes sym ∅ b c π.on st' D st v (hw v hv).1)
          (fun v hv => ref_of_notMem_writes sym c π.on st' v (hw v hv).1)
    · by_cases hs : π.side = true
      · -- `π` takes the alternative: the site is on `π` exactly when it is in `T`
        have hd' : ¬Disjoint (writes c' ∪ writes c) D := by rwa [Finset.union_comm]
        have ha : rS i ∉ sw c' π.on D := fun h => hi' (sw_subset_swAll c' π.on D h)
        have E1 : sw (Cmd.rsite i c c') π D = insert (rS i) (sw c' π.on D) := by
          simp only [sw, hd, hs, ite_true, ite_false]
        have E2 : dem (Cmd.rsite i c c') π D = dem c' π.on D := by
          simp only [dem, hd, hs, ite_true, ite_false]
        have E3 : slice (Cmd.rsite i c c') π D = slice c' π.on D := by
          simp only [slice, hd, hs, ite_true, ite_false]
        have E4 : sgn (Cmd.rsite i c c') π D = sgn c' π.on D := by
          simp only [sgn, hd, hs, ite_true, ite_false]
        have E5 : ref sym (Cmd.rsite i c c') π st' = ref sym c' π.on st' := by
          simp only [ref, hs, ite_true]
        have E6 : ∀ T : Finset (Sw n Pd Rep), wrun sym T b (Cmd.rsite i c c') π st' D st
            = if rS i ∈ T then wrun sym T b c' π.on st' D st
              else offrun c (steer c D) st := by
          intro T
          simp only [wrun, hd, false_or, hs, ite_true, decide_eq_true_eq]
        have hY : sw c' π.on D = ∅ →
            ind D (ref sym c' π.on st') (offrun c (steer c D) st) = 0 := fun hS =>
          ind_offrun_eq_zero sym c' c π.on D st' st hS hd' hngc' hnb
        rw [E1, E2, E3, E4, E5,
          mobius_switch_on ha _
            (fun T => ind D (ref sym c' π.on st') (wrun sym T b c' π.on st' D st))
            (ind D (ref sym c' π.on st') (offrun c (steer c D) st)) ?_ ?_ hY,
          ih' π.on D st' st l' (hngc'.mono (csyms_subset_syms sym c')) hnb]
        · intro T hT
          show ind D (ref sym c' π.on st')
              (wrun sym (insert (rS i) T) b (Cmd.rsite i c c') π st' D st) = _
          rw [E6, ite_eq_left (Finset.mem_insert_self _ _)]
          congr 1
          refine wrun_congr_T sym b c' _ _ _ _ fun s hs' => ?_
          have hne : s ≠ rS i := fun e => hi' (e ▸ hs')
          simp [hne]
        · intro T hT
          show ind D (ref sym c' π.on st') (wrun sym T b (Cmd.rsite i c c') π st' D st) = _
          rw [E6, ite_eq_right fun h => ha (hT h)]
      · -- `π` takes the base: the site is on `π` exactly when it is not in `T`
        have hs' : π.side = false := by simpa using hs
        have ha : rS i ∉ sw c π.on D := fun h => hi (sw_subset_swAll c π.on D h)
        have E1 : sw (Cmd.rsite i c c') π D = insert (rS i) (sw c π.on D) := by
          simp only [sw, hd, hs', Bool.false_eq_true, ite_false]
        have E2 : dem (Cmd.rsite i c c') π D = dem c π.on D := by
          simp only [dem, hd, hs', Bool.false_eq_true, ite_false]
        have E3 : slice (Cmd.rsite i c c') π D = slice c π.on D := by
          simp only [slice, hd, hs', Bool.false_eq_true, ite_false]
        have E4 : sgn (Cmd.rsite i c c') π D = -sgn c π.on D := by
          simp only [sgn, hd, hs', Bool.false_eq_true, ite_false]
        have E5 : ref sym (Cmd.rsite i c c') π st' = ref sym c π.on st' := by
          simp only [ref, hs', Bool.false_eq_true, ite_false]
        have E6 : ∀ T : Finset (Sw n Pd Rep), wrun sym T b (Cmd.rsite i c c') π st' D st
            = if rS i ∈ T then offrun c' (steer c' D) st
              else wrun sym T b c π.on st' D st := by
          intro T
          by_cases hT : rS i ∈ T
          · simp only [wrun, hd, false_or, hs', hT, decide_true, Bool.true_eq_false,
              Bool.false_eq_true, ite_false, ite_true]
          · simp only [wrun, hd, false_or, hs', hT, decide_false, Bool.false_eq_true,
              ite_false, ite_true]
        have hY : sw c π.on D = ∅ →
            ind D (ref sym c π.on st') (offrun c' (steer c' D) st) = 0 := fun hS =>
          ind_offrun_eq_zero sym c c' π.on D st' st hS hd hngc hnb
        rw [E1, E2, E3, E4, E5,
          mobius_switch_off ha _
            (fun T => ind D (ref sym c π.on st') (wrun sym T b c π.on st' D st))
            (ind D (ref sym c π.on st') (offrun c' (steer c' D) st)) ?_ ?_ hY,
          ih π.on D st' st l (hngc.mono (csyms_subset_syms sym c)) hnb]
        · ring
        · intro T hT
          show ind D (ref sym c π.on st') (wrun sym T b (Cmd.rsite i c c') π st' D st) = _
          rw [E6, ite_eq_right fun h => ha (hT h)]
        · intro T hT
          show ind D (ref sym c π.on st')
              (wrun sym (insert (rS i) T) b (Cmd.rsite i c c') π st' D st) = _
          rw [E6, ite_eq_left (Finset.mem_insert_self _ _)]

end Core

end Interactions
