import Interactions.Merge
import Mathlib.Tactic

/-!
# Schemes: syntax, runs on a tape, validity of reuse sites, the tape lemma

* `Cmd`: loop-free commands with reuse sites (`msite`) and replacement sites (`rsite`).
* `Interp`: an interpretation of the symbols.
* `run I ω cp sel c st`: the deterministic run of `c` from state `st` on the tape `ω`. The reuse
  site of cell `c` copies when `cp c` holds; the replacement site `i` takes its alternative when
  `sel i` holds. With `cp = fun _ => false` this is the run of the base program.
* `restrict σ c`: the scheme `P|σ` (sites outside `σ` replaced by their base).
* `Valid par S c A`: every reuse site of `c` copies a variable that holds the draw of its root.
* `run_eq_run_root` (tape lemma): the run under a plan is the run of the base program on the tape
  redirected by `root`.
-/

namespace Interactions

/-- Commands of a scheme with `n` cells. A cell is a draw occurrence; `draw c x a` is
`x ~ f(a)` where `f` is the kernel symbol of cell `c`. `msite c y x a` is the reuse site
`Site(y ~ f(a), y := x)` with child cell `c`. `rsite i c c'` is the replacement site
`Site_i(c, c')` with base `c` and alternative `c'`. -/
inductive Cmd (n : ℕ) (Var Fn Pd Rep : Type) : Type
  | skip : Cmd n Var Fn Pd Rep
  | assign (x : Var) (e : Fn) (r : List Var) : Cmd n Var Fn Pd Rep
  | draw (c : Fin n) (x : Var) (a : List Var) : Cmd n Var Fn Pd Rep
  | msite (c : Fin n) (y x : Var) (a : List Var) : Cmd n Var Fn Pd Rep
  | seq (c₁ c₂ : Cmd n Var Fn Pd Rep) : Cmd n Var Fn Pd Rep
  | ite (p : Pd) (r : List Var) (c₁ c₂ : Cmd n Var Fn Pd Rep) : Cmd n Var Fn Pd Rep
  | rsite (i : Rep) (c c' : Cmd n Var Fn Pd Rep) : Cmd n Var Fn Pd Rep

/-- An interpretation: initial values, a function for every function symbol, a test for every
predicate symbol, a kernel (as a weight function) for every kernel symbol. A kernel reads at most
`m` arguments, presented by `key`. -/
structure Interp (m : ℕ) (Var Val Fn Pd Sym : Type) (K : Type*) where
  init : Var → Val
  fn : Fn → List Val → Val
  tst : Pd → List Val → Bool
  kern : Sym → (Fin m → Option Val) → Val → K

/-- The first `m` entries of a list of argument values. -/
def key (m : ℕ) {Val : Type} (l : List Val) : Fin m → Option Val := fun j => l[j.val]?

/-- A tape: for every cell, the value that its draw returns on each tuple of argument values. -/
abbrev Tape (n m : ℕ) (Val : Type) : Type := Fin n → (Fin m → Option Val) → Val

variable {n m : ℕ} {Var Val Fn Pd Sym Rep : Type} {K : Type*}

section Run

variable [DecidableEq Var]

/-- The run of a command on a tape. -/
def run (I : Interp m Var Val Fn Pd Sym K) (ω : Tape n m Val) (cp : Fin n → Bool)
    (sel : Rep → Bool) : Cmd n Var Fn Pd Rep → (Var → Val) → Var → Val
  | .skip, st => st
  | .assign x e r, st => Function.update st x (I.fn e (r.map st))
  | .draw c x a, st => Function.update st x (ω c (key m (a.map st)))
  | .msite c y x a, st =>
      if cp c then Function.update st y (st x)
      else Function.update st y (ω c (key m (a.map st)))
  | .seq c₁ c₂, st => run I ω cp sel c₂ (run I ω cp sel c₁ st)
  | .ite p r c₁ c₂, st =>
      if I.tst p (r.map st) then run I ω cp sel c₁ st else run I ω cp sel c₂ st
  | .rsite i c c', st => if sel i then run I ω cp sel c' st else run I ω cp sel c st

/-- The variables written by a command, in any arm or alternative at any depth. -/
def writes : Cmd n Var Fn Pd Rep → Finset Var
  | .skip => ∅
  | .assign x _ _ => {x}
  | .draw _ x _ => {x}
  | .msite _ y _ _ => {y}
  | .seq c₁ c₂ => writes c₁ ∪ writes c₂
  | .ite _ _ c₁ c₂ => writes c₁ ∪ writes c₂
  | .rsite _ c c' => writes c ∪ writes c'

/-- A run changes only the variables that the command writes. -/
theorem run_of_notMem_writes (I : Interp m Var Val Fn Pd Sym K) (ω : Tape n m Val)
    (cp : Fin n → Bool) (sel : Rep → Bool) (c : Cmd n Var Fn Pd Rep) :
    ∀ (st : Var → Val) (v : Var), v ∉ writes c → run I ω cp sel c st v = st v := by
  induction c with
  | skip => intro st v _; rfl
  | assign x e r =>
    intro st v hv
    have hvx : v ≠ x := by simpa [writes] using hv
    simp only [run]
    exact Function.update_of_ne hvx _ _
  | draw c x a =>
    intro st v hv
    have hvx : v ≠ x := by simpa [writes] using hv
    simp only [run]
    exact Function.update_of_ne hvx _ _
  | msite c y x a =>
    intro st v hv
    have hvy : v ≠ y := by simpa [writes] using hv
    simp only [run]
    split
    · exact Function.update_of_ne hvy _ _
    · exact Function.update_of_ne hvy _ _
  | seq c₁ c₂ ih₁ ih₂ =>
    intro st v hv
    simp only [writes, Finset.mem_union, not_or] at hv
    simp only [run]
    rw [ih₂ _ v hv.2, ih₁ _ v hv.1]
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro st v hv
    simp only [writes, Finset.mem_union, not_or] at hv
    simp only [run]
    split
    · exact ih₁ _ v hv.1
    · exact ih₂ _ v hv.2
  | rsite i c c' ih ih' =>
    intro st v hv
    simp only [writes, Finset.mem_union, not_or] at hv
    simp only [run]
    split
    · exact ih' _ v hv.2
    · exact ih _ v hv.1

end Run

/-! ## The scheme `P|σ` -/

section Restrict

variable [DecidableEq Rep]

/-- `P|σ`: a reuse site outside `σ` becomes its base draw, a replacement site outside `σ` becomes
its base. Reuse sites are indexed by their child cell (`Sum.inl c`), replacement sites by their
index (`Sum.inr i`). -/
def restrict (σ : Finset (Fin n ⊕ Rep)) : Cmd n Var Fn Pd Rep → Cmd n Var Fn Pd Rep
  | .skip => .skip
  | .assign x e r => .assign x e r
  | .draw c x a => .draw c x a
  | .msite c y x a => if Sum.inl c ∈ σ then .msite c y x a else .draw c y a
  | .seq c₁ c₂ => .seq (restrict σ c₁) (restrict σ c₂)
  | .ite p r c₁ c₂ => .ite p r (restrict σ c₁) (restrict σ c₂)
  | .rsite i c c' =>
      if Sum.inr i ∈ σ then .rsite i (restrict σ c) (restrict σ c') else restrict σ c

/-- A plan inside `σ` runs `P` and `P|σ` in the same way. -/
theorem run_restrict [DecidableEq Var] (I : Interp m Var Val Fn Pd Sym K) (ω : Tape n m Val)
    (σ : Finset (Fin n ⊕ Rep)) (cp : Fin n → Bool) (sel : Rep → Bool)
    (hcp : ∀ c, cp c = true → Sum.inl c ∈ σ) (hsel : ∀ i, sel i = true → Sum.inr i ∈ σ)
    (P : Cmd n Var Fn Pd Rep) :
    ∀ st : Var → Val, run I ω cp sel P st = run I ω cp sel (restrict σ P) st := by
  induction P with
  | skip => intro st; rfl
  | assign x e r => intro st; rfl
  | draw c x a => intro st; rfl
  | msite c y x a =>
    intro st
    by_cases h : Sum.inl c ∈ σ
    · simp [restrict, h]
    · have hc : cp c = false := by
        cases hcc : cp c with
        | false => rfl
        | true => exact absurd (hcp c hcc) h
      simp [restrict, h, run, hc]
  | seq c₁ c₂ ih₁ ih₂ =>
    intro st
    simp only [restrict, run]
    rw [ih₁, ih₂]
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro st
    simp only [restrict, run]
    rw [ih₁, ih₂]
  | rsite i c c' ih ih' =>
    intro st
    by_cases h : Sum.inr i ∈ σ
    · simp only [restrict, h, ite_true, run]
      rw [ih, ih']
    · have hs : sel i = false := by
        cases hss : sel i with
        | false => rfl
        | true => exact absurd (hsel i hss) h
      simp only [restrict, h, ite_false, run, hs]
      exact ih st

end Restrict

/-! ## Validity of reuse sites -/

section Valid

variable [DecidableEq Var]

/-- Availability facts. `A x d a` means: the variable `x` holds the value that the draw of cell
`d` returned on the current values of the argument tuple `a`. -/
abbrev Avail (n : ℕ) (Var : Type) : Type := Var → Fin n → List Var → Prop

/-- The facts that survive writes to the variables of `W`. -/
def kill (W : Finset Var) (A : Avail n Var) : Avail n Var :=
  fun x d a => A x d a ∧ x ∉ W ∧ ∀ v ∈ a, v ∉ W

/-- The facts after the draw `x ~ f(a)` of cell `c`. -/
def gen (c : Fin n) (x : Var) (a : List Var) (A : Avail n Var) : Avail n Var :=
  fun x' d a' => (x' = x ∧ d = c ∧ a' = a ∧ x ∉ a) ∨ kill {x} A x' d a'

/-- The facts available after a command. A compound kills every fact that mentions a variable
written in either of its arms and exports no fact. -/
def post : Cmd n Var Fn Pd Rep → Avail n Var → Avail n Var
  | .skip, A => A
  | .assign x _ _, A => kill {x} A
  | .draw c x a, A => gen c x a A
  | .msite c y _ a, A => gen c y a A
  | .seq c₁ c₂, A => post c₂ (post c₁ A)
  | .ite _ _ c₁ c₂, A => kill (writes c₁ ∪ writes c₂) A
  | .rsite _ c c', A => kill (writes c ∪ writes c') A

/-- Validity. `par c` is the root cell of the reuse site with child cell `c`, and `S` is the set
of child cells of reuse sites. A plain draw is not a cell of `S`; at the reuse site
`Site(y ~ f(a), y := x)` of cell `c`, the variable `x` holds the draw of cell `par c` on the same
argument tuple `a`. -/
def Valid (par : Fin n → Fin n) (S : Finset (Fin n)) :
    Cmd n Var Fn Pd Rep → Avail n Var → Prop
  | .skip, _ => True
  | .assign _ _ _, _ => True
  | .draw c _ _, _ => c ∉ S
  | .msite c _ x a, A => A x (par c) a
  | .seq c₁ c₂, A => Valid par S c₁ A ∧ Valid par S c₂ (post c₁ A)
  | .ite _ _ c₁ c₂, A => Valid par S c₁ A ∧ Valid par S c₂ A
  | .rsite _ c c', A => Valid par S c A ∧ Valid par S c' A

/-- The meaning of the availability facts on a tape and a state. -/
def Inv (A : Avail n Var) (ω : Tape n m Val) (st : Var → Val) : Prop :=
  ∀ x d a, A x d a → st x = ω d (key m (a.map st))

omit [DecidableEq Var] in
theorem Inv.kill {A : Avail n Var} {ω : Tape n m Val} {st st' : Var → Val} {W : Finset Var}
    (h : Inv A ω st) (hag : ∀ v, v ∉ W → st' v = st v) : Inv (kill W A) ω st' := by
  rintro x d a ⟨hA, hx, ha⟩
  rw [hag x hx, List.map_congr_left fun v hv => hag v (ha v hv)]
  exact h x d a hA

theorem Inv.gen {A : Avail n Var} {ω : Tape n m Val} {st : Var → Val} (h : Inv A ω st)
    (c : Fin n) (x : Var) (a : List Var) :
    Inv (gen c x a A) ω (Function.update st x (ω c (key m (a.map st)))) := by
  rintro x' d a' (⟨hx', hd, ha', hx⟩ | hk)
  · have hmap : a.map (Function.update st x (ω c (key m (a.map st)))) = a.map st := by
      refine List.map_congr_left fun v hv => ?_
      have hvx : v ≠ x := fun e => hx (e ▸ hv)
      exact Function.update_of_ne hvx _ _
    rw [hx', hd, ha', Function.update_self, hmap]
  · refine (h.kill (W := {x}) fun v hv => ?_) x' d a' hk
    exact Function.update_of_ne (by simpa using hv) _ _

/-- **Tape lemma.** Let `ρ ⊆ S` be a set of reuse sites whose roots have smaller indices, and let
every reuse site of `c` be valid. Then the run of `c` on `ω` in which exactly the reuse sites of
`ρ` copy equals the run of the base program on the tape `ω ∘ root par ρ`. The second component
is the invariant of the induction. -/
theorem run_eq_run_root (I : Interp m Var Val Fn Pd Sym K) (par : Fin n → Fin n)
    (S : Finset (Fin n)) (hpar : ∀ c ∈ S, par c < c) (ρ : Finset (Fin n)) (hρ : ρ ⊆ S)
    (ω : Tape n m Val) (sel : Rep → Bool) (c : Cmd n Var Fn Pd Rep) :
    ∀ (A : Avail n Var) (st : Var → Val), Valid par S c A →
      Inv A (fun d => ω (root par ρ d)) st →
      run I ω (fun d => decide (d ∈ ρ)) sel c st
          = run I (fun d => ω (root par ρ d)) (fun _ => false) sel c st ∧
        Inv (post c A) (fun d => ω (root par ρ d))
          (run I (fun d => ω (root par ρ d)) (fun _ => false) sel c st) := by
  induction c with
  | skip => intro A st _ hinv; exact ⟨rfl, hinv⟩
  | assign x e r =>
    intro A st _ hinv
    refine ⟨rfl, ?_⟩
    simp only [run, post]
    exact hinv.kill fun v hv => Function.update_of_ne (by simpa using hv) _ _
  | draw c x a =>
    intro A st hval hinv
    have hc : c ∉ ρ := fun h => hval (hρ h)
    have hroot : root par ρ c = c := root_of_notMem hc
    constructor
    · simp only [run, hroot]
    · simp only [run, post]
      exact hinv.gen c x a
  | msite c y x a =>
    intro A st hval hinv
    have hx : st x = ω (root par ρ (par c)) (key m (a.map st)) := hinv x (par c) a hval
    constructor
    · by_cases hc : c ∈ ρ
      · simp only [run, hc, decide_true, ite_true, Bool.false_eq_true, ite_false]
        rw [hx, root_of_mem hc (hpar c (hρ hc))]
      · simp only [run, hc, decide_false, Bool.false_eq_true, ite_false]
        rw [root_of_notMem hc]
    · simp only [run, post, Bool.false_eq_true, ite_false]
      exact hinv.gen c y a
  | seq c₁ c₂ ih₁ ih₂ =>
    intro A st hval hinv
    obtain ⟨h₁, h₂⟩ := hval
    obtain ⟨e₁, i₁⟩ := ih₁ A st h₁ hinv
    obtain ⟨e₂, i₂⟩ := ih₂ (post c₁ A) _ h₂ i₁
    refine ⟨?_, i₂⟩
    simp only [run]
    rw [e₁, e₂]
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro A st hval hinv
    obtain ⟨h₁, h₂⟩ := hval
    by_cases ht : I.tst p (r.map st) = true
    · refine ⟨?_, ?_⟩
      · simp only [run, ht, ite_true]
        exact (ih₁ A st h₁ hinv).1
      · simp only [run, post, ht, ite_true]
        exact hinv.kill fun v hv => run_of_notMem_writes I _ _ sel c₁ st v
          fun h => hv (Finset.mem_union_left _ h)
    · refine ⟨?_, ?_⟩
      · simp only [run, ht]
        exact (ih₂ A st h₂ hinv).1
      · simp only [run, post, ht]
        exact hinv.kill fun v hv => run_of_notMem_writes I _ _ sel c₂ st v
          fun h => hv (Finset.mem_union_right _ h)
  | rsite i c c' ih ih' =>
    intro A st hval hinv
    obtain ⟨h₁, h₂⟩ := hval
    by_cases hs : sel i = true
    · refine ⟨?_, ?_⟩
      · simp only [run, hs, ite_true]
        exact (ih' A st h₂ hinv).1
      · simp only [run, post, hs, ite_true]
        exact hinv.kill fun v hv => run_of_notMem_writes I _ _ sel c' st v
          fun h => hv (Finset.mem_union_right _ h)
    · refine ⟨?_, ?_⟩
      · simp only [run, hs]
        exact (ih A st h₁ hinv).1
      · simp only [run, post, hs]
        exact hinv.kill fun v hv => run_of_notMem_writes I _ _ sel c st v
          fun h => hv (Finset.mem_union_left _ h)

end Valid

/-! ## `P|σ` with the reuse sites kept -/

section RestrictR

variable [DecidableEq Rep]

/-- `P|σ` in which only the replacement sites outside `σ` are removed. A reuse site outside `σ`
stays in the text. Under a plan inside `σ` it never copies, so it runs as its base draw, as in
`restrict σ P`; but the text still records that this draw is the base of a reuse site and
carries the symbol of its root. -/
def restrictR (σ : Finset (Fin n ⊕ Rep)) : Cmd n Var Fn Pd Rep → Cmd n Var Fn Pd Rep
  | .skip => .skip
  | .assign x e r => .assign x e r
  | .draw c x a => .draw c x a
  | .msite c y x a => .msite c y x a
  | .seq c₁ c₂ => .seq (restrictR σ c₁) (restrictR σ c₂)
  | .ite p r c₁ c₂ => .ite p r (restrictR σ c₁) (restrictR σ c₂)
  | .rsite i c c' =>
      if Sum.inr i ∈ σ then .rsite i (restrictR σ c) (restrictR σ c') else restrictR σ c

variable [DecidableEq Var]

/-- A plan whose replacement sites are in `σ` runs `P` and `restrictR σ P` in the same way. -/
theorem run_restrictR (I : Interp m Var Val Fn Pd Sym K) (ω : Tape n m Val)
    (σ : Finset (Fin n ⊕ Rep)) (cp : Fin n → Bool) (sel : Rep → Bool)
    (hsel : ∀ i, sel i = true → Sum.inr i ∈ σ) (P : Cmd n Var Fn Pd Rep) :
    ∀ st : Var → Val, run I ω cp sel P st = run I ω cp sel (restrictR σ P) st := by
  induction P with
  | skip => intro st; rfl
  | assign x e r => intro st; rfl
  | draw c x a => intro st; rfl
  | msite c y x a => intro st; rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    intro st
    simp only [restrictR, run]
    rw [ih₁, ih₂]
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro st
    simp only [restrictR, run]
    rw [ih₁, ih₂]
  | rsite i c c' ih ih' =>
    intro st
    by_cases h : Sum.inr i ∈ σ
    · simp only [restrictR, h, ite_true, run]
      rw [ih, ih']
    · have hs : sel i = false := by
        cases hss : sel i with
        | false => rfl
        | true => exact absurd (hsel i hss) h
      simp only [restrictR, h, ite_false, run, hs]
      exact ih st

/-- The two forms of `P|σ` write the same variables. -/
theorem writes_restrict (σ : Finset (Fin n ⊕ Rep)) (P : Cmd n Var Fn Pd Rep) :
    writes (restrict σ P) = writes (restrictR σ P) := by
  induction P with
  | skip => rfl
  | assign x e r => rfl
  | draw c x a => rfl
  | msite c y x a =>
    by_cases h : Sum.inl c ∈ σ <;> simp [restrict, restrictR, h, writes]
  | seq c₁ c₂ ih₁ ih₂ => simp only [restrict, restrictR, writes, ih₁, ih₂]
  | ite p r c₁ c₂ ih₁ ih₂ => simp only [restrict, restrictR, writes, ih₁, ih₂]
  | rsite i c c' ih ih' =>
    by_cases h : Sum.inr i ∈ σ
    · simp only [restrict, restrictR, h, ite_true, writes, ih, ih']
    · simp only [restrict, restrictR, h, ite_false, ih]

/-- The two forms of `P|σ` make the same facts available. -/
theorem post_restrict (σ : Finset (Fin n ⊕ Rep)) (P : Cmd n Var Fn Pd Rep) :
    ∀ A : Avail n Var, post (restrict σ P) A = post (restrictR σ P) A := by
  induction P with
  | skip => intro A; rfl
  | assign x e r => intro A; rfl
  | draw c x a => intro A; rfl
  | msite c y x a =>
    intro A
    by_cases h : Sum.inl c ∈ σ <;> simp [restrict, restrictR, h, post]
  | seq c₁ c₂ ih₁ ih₂ =>
    intro A
    simp only [restrict, restrictR, post, ih₁, ih₂]
  | ite p r c₁ c₂ _ _ =>
    intro A
    simp only [restrict, restrictR, post, writes_restrict]
  | rsite i c c' ih _ =>
    intro A
    by_cases h : Sum.inr i ∈ σ
    · simp only [restrict, restrictR, h, ite_true, post, writes_restrict]
    · simp only [restrict, restrictR, h, ite_false, ih]

/-- If every reuse site of `restrictR σ P` is valid, then so is every reuse site of
`restrict σ P`: a reuse site outside `σ` has become a plain draw whose cell is not a site of
`σ`. -/
theorem Valid.restrict_of_restrictR (par : Fin n → Fin n) (σ : Finset (Fin n ⊕ Rep))
    (S : Finset (Fin n)) (hS : ∀ c ∈ S, Sum.inl c ∈ σ) (P : Cmd n Var Fn Pd Rep) :
    ∀ A : Avail n Var, Valid par S (restrictR σ P) A → Valid par S (restrict σ P) A := by
  induction P with
  | skip => intro A h; exact h
  | assign x e r => intro A h; exact h
  | draw c x a => intro A h; exact h
  | msite c y x a =>
    intro A h
    by_cases hc : Sum.inl c ∈ σ
    · simpa [restrict, restrictR, hc] using h
    · simp only [restrict, hc, ite_false, Valid]
      exact fun hcS => hc (hS c hcS)
  | seq c₁ c₂ ih₁ ih₂ =>
    intro A h
    obtain ⟨h₁, h₂⟩ := h
    refine ⟨ih₁ A h₁, ?_⟩
    rw [post_restrict]
    exact ih₂ _ h₂
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro A h
    exact ⟨ih₁ A h.1, ih₂ A h.2⟩
  | rsite i c c' ih ih' =>
    intro A h
    by_cases hi : Sum.inr i ∈ σ
    · simp only [restrictR, hi, ite_true] at h
      simp only [restrict, hi, ite_true]
      exact ⟨ih A h.1, ih' A h.2⟩
    · simp only [restrictR, hi, ite_false] at h
      simp only [restrict, hi, ite_false]
      exact ih A h

end RestrictR

end Interactions
