import Interactions.Adequacy

/-!
# Two schemes: the hypotheses of the soundness theorem are met, and plans change the value

## Chain

`x ~ f(); Site₁(y ~ f(), y := x); Site₂(z ~ f(), z := y); E(x, z)`

Cells `0, 1, 2` for the draws of `x, y, z`; `par 1 = 0`, `par 2 = 1`.

* `chain_interaction_one`: the interaction of `{1}` is zero for every interpretation with
  normalized kernels and every observable of `(x, z)`, by `soundness`. The hypotheses are
  `chain_once` (distinct draws have distinct cells), `chain_valid_one` (the reuse site of `P|{1}`
  is valid) and `chain_not_supported_one` (no path supports `{1}`: the leaf `y` is not read).
* `chain_not_supported_two`: no path supports `{2}` either.
* `chain_supported_pair`: `{1, 2}` is supported, so the theorem does not apply to it. These three
  statements are the memberships of Example 4.6 of the proofs document.
* `#guard` lines: with `Pr[true] = 1/3` and the observable `x ∧ z`, the four plans have values
  `1/9, 1/9, 1/9, 1/3` and the interaction of `{1, 2}` is `2/9`, in both semantics. These lines
  are evaluated by the compiler when the file is built. They are tests, not theorems.

## Dead code

`x ~ f(); Site_r(u := e(x), skip); if p(x) then y ~ g() else skip; E(y)`

* `dead_interaction`: the interaction of `{r}` is zero for every interpretation with normalized
  kernels, by `soundness`: the replacement site is not relevant on any path.
-/

namespace Interactions.SchemeExample

open Interactions

/-! ## Chain -/

/-- The variables `x, y, z`. -/
abbrev x : Fin 3 := 0
abbrev y : Fin 3 := 1
abbrev z : Fin 3 := 2

/-- `x ~ f(); Site₁(y ~ f(), y := x); Site₂(z ~ f(), z := y)`. -/
def chain : Cmd 3 (Fin 3) Empty Empty Empty :=
  .seq (.draw 0 x []) (.seq (.msite 1 y x []) (.msite 2 z y []))

/-- Roots: `par 1 = 0`, `par 2 = 1`. -/
def par : Fin 3 → Fin 3 := fun c => if c = 2 then 1 else 0

/-- One kernel symbol. -/
def sym : Fin 3 → Unit := fun _ => ()

/-- The observable reads `x` and `z`. -/
def rE : List (Fin 3) := [x, z]

theorem chain_restrict_one :
    restrict ({Sum.inl 1} : Finset (Fin 3 ⊕ Empty)) chain
      = .seq (.draw 0 x []) (.seq (.msite 1 y x []) (.draw 2 z [])) := by
  simp [chain, restrict]

theorem chain_restrict_two :
    restrict ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) chain
      = .seq (.draw 0 x []) (.seq (.draw 1 y []) (.msite 2 z y [])) := by
  simp [chain, restrict]

theorem chain_restrict_pair :
    restrict ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) chain = chain := by
  simp [chain, restrict]

theorem chain_valid_one :
    Valid par (mcells ({Sum.inl 1} : Finset (Fin 3 ⊕ Empty)))
      (restrict {Sum.inl 1} chain) (fun _ _ _ => False) := by
  rw [chain_restrict_one]
  simp [Valid, post, gen, mem_mcells, par]

theorem chain_valid_pair :
    Valid par (mcells ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Empty)))
      (restrict {Sum.inl 1, Sum.inl 2} chain) (fun _ _ _ => False) := by
  rw [chain_restrict_pair]
  simp [chain, Valid, post, gen, kill, mem_mcells, par]

theorem chain_not_supported_one :
    ¬Supported par rE chain ({Sum.inl 1} : Finset (Fin 3 ⊕ Empty)) := by
  rintro ⟨R, Z, D', hb, -, hL⟩
  rw [chain_restrict_one] at hb
  have h1 : (1 : Fin 3) ∈ R := hL 1 (by decide)
  cases hb with
  | seq h₂ h₁ =>
    cases h₂ with
    | seq h₂₂ h₂₁ =>
      cases h₂₂ with
      | draw_miss hz => exact absurd (by decide) hz
      | draw_hit hz =>
        cases h₂₁ with
        | msite_hit hy => exact absurd hy (by decide)
        | msite_miss hy =>
          cases h₁ with
          | draw_hit hx => exact absurd h1 (by decide)
          | draw_miss hx => exact absurd h1 (by decide)

/-- No path supports `{2}`: in `P|{2}` the forest is the edge from `z` to `y`, and the leaf `y` is
not read. -/
theorem chain_not_supported_two :
    ¬Supported par rE chain ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) := by
  rintro ⟨R, Z, D', hb, -, hL⟩
  rw [chain_restrict_two] at hb
  have h1 : (1 : Fin 3) ∈ R := hL 1 (by decide)
  cases hb with
  | seq h₂ h₁ =>
    cases h₂ with
    | seq h₂₂ h₂₁ =>
      cases h₂₂ with
      | msite_miss hz => exact absurd (by decide) hz
      | msite_hit hz =>
        cases h₂₁ with
        | draw_hit hy => exact absurd hy (by decide)
        | draw_miss hy =>
          cases h₁ with
          | draw_hit hx => exact absurd h1 (by decide)
          | draw_miss hx => exact absurd h1 (by decide)

theorem chain_supported_pair :
    Supported par rE chain ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) := by
  have hb : Back chain rE.toFinset _ _ _ :=
    Back.seq (Back.seq (Back.msite_hit (by decide)) (Back.msite_miss (by decide)))
      (Back.draw_hit (by decide))
  unfold Supported
  rw [chain_restrict_pair]
  exact ⟨_, _, _, hb, fun i => i.elim, by decide⟩

theorem chain_once : Once chain := by
  simp [chain, Once, cells]

/-- The interaction of `{1}` in the chain is zero, for every interpretation with normalized
kernels and every observable. -/
theorem chain_interaction_one {K : Type*} [CommRing K]
    (I : Interp 0 (Fin 3) Bool Empty Empty Unit K) (hnorm : ∀ f u, ∑ v, I.kern f u v = 1)
    (obs : List Bool → K) :
    mobius (fun τ => wp I sym (cpOf τ) (selOf τ) chain (fun st => obs (rE.map st)) I.init)
      ({Sum.inl 1} : Finset (Fin 3 ⊕ Empty)) = 0 :=
  soundness I sym par hnorm obs rE chain chain_once _ (by decide) (fun _ _ => rfl)
    chain_valid_one chain_not_supported_one

/-! ### Values of the four plans (tests) -/

/-- Bits with `Pr[true] = 1/3`. -/
def coinInterp : Interp 0 (Fin 3) Bool Empty Empty Unit ℚ where
  init := fun _ => false
  fn := fun e => e.elim
  tst := fun p => p.elim
  kern := fun _ _ b => if b then 1 / 3 else 2 / 3

/-- The observable `x ∧ z`. -/
def bothTrue : List Bool → ℚ := fun l => if l = [true, true] then 1 else 0

#guard value coinInterp sym bothTrue rE chain (∅ : Finset (Fin 3 ⊕ Empty)) = 1 / 9
#guard value coinInterp sym bothTrue rE chain ({Sum.inl 1} : Finset (Fin 3 ⊕ Empty)) = 1 / 9
#guard value coinInterp sym bothTrue rE chain ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) = 1 / 9
#guard value coinInterp sym bothTrue rE chain
  ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) = 1 / 3
#guard mobius (value coinInterp sym bothTrue rE chain)
  ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) = 2 / 9
#guard mobius (value coinInterp sym bothTrue rE chain)
  ({Sum.inl 1} : Finset (Fin 3 ⊕ Empty)) = 0

/-- The expectation semantics of the chain under a plan. -/
def chainWp (τ : Finset (Fin 3 ⊕ Empty)) : ℚ :=
  wp coinInterp sym (cpOf τ) (selOf τ) chain (fun st => bothTrue (rE.map st)) coinInterp.init

#guard chainWp ∅ = 1 / 9
#guard chainWp {Sum.inl 1} = 1 / 9
#guard chainWp {Sum.inl 2} = 1 / 9
#guard chainWp {Sum.inl 1, Sum.inl 2} = 1 / 3

/-! ## Dead code -/

/-- Variables `x, u, y` are `0, 1, 2`; cells `0` (draw of `x`) and `1` (draw of `y`). The scheme
is `x ~ f(); Site_r(u := e(x), skip); if p(x) then y ~ g() else skip`, observed at `y`. -/
def dead : Cmd 2 (Fin 3) Unit Unit Unit :=
  .seq (.draw 0 0 []) (.seq (.rsite () (.assign 1 () [0]) .skip) (.ite () [0] (.draw 1 2 []) .skip))

theorem dead_restrict : restrict ({Sum.inr ()} : Finset (Fin 2 ⊕ Unit)) dead = dead := by
  simp [dead, restrict]

theorem dead_valid :
    Valid (id : Fin 2 → Fin 2) (mcells ({Sum.inr ()} : Finset (Fin 2 ⊕ Unit)))
      (restrict {Sum.inr ()} dead) (fun _ _ _ => False) := by
  rw [dead_restrict]
  simp [dead, Valid, mem_mcells]

theorem dead_not_supported :
    ¬Supported (id : Fin 2 → Fin 2) [2] dead ({Sum.inr ()} : Finset (Fin 2 ⊕ Unit)) := by
  rintro ⟨R, Z, D', hb, hZ, -⟩
  rw [dead_restrict] at hb
  have hr : () ∈ Z := hZ () (by simp)
  cases hb with
  | seq h₂ h₁ =>
    cases h₂ with
    | seq h₂₂ h₂₁ =>
      cases h₁ with
      | draw_hit hx =>
        cases h₂₂ with
        | ite_skip hd => exact absurd hd (by decide)
        | ite_true hd hb₁ =>
          cases hb₁ with
          | draw_miss hy => exact absurd (by decide) hy
          | draw_hit hy =>
            cases h₂₁ with
            | rsite_skip hd' => exact absurd hr (by decide)
            | rsite_base hd' _ => exact absurd (by decide) hd'
            | rsite_alt hd' _ => exact absurd (by decide) hd'
        | ite_false hd hb₂ =>
          cases hb₂ with
          | skip =>
            cases h₂₁ with
            | rsite_skip hd' => exact absurd hr (by decide)
            | rsite_base hd' _ => exact absurd (by decide) hd'
            | rsite_alt hd' _ => exact absurd (by decide) hd'
      | draw_miss hx =>
        cases h₂₂ with
        | ite_skip hd => exact absurd hd (by decide)
        | ite_true hd hb₁ =>
          cases hb₁ with
          | draw_miss hy => exact absurd (by decide) hy
          | draw_hit hy =>
            cases h₂₁ with
            | rsite_skip hd' => exact absurd hr (by decide)
            | rsite_base hd' _ => exact absurd (by decide) hd'
            | rsite_alt hd' _ => exact absurd (by decide) hd'
        | ite_false hd hb₂ =>
          cases hb₂ with
          | skip =>
            cases h₂₁ with
            | rsite_skip hd' => exact absurd hr (by decide)
            | rsite_base hd' _ => exact absurd (by decide) hd'
            | rsite_alt hd' _ => exact absurd (by decide) hd'

theorem dead_once : Once dead := by
  simp [dead, Once, cells]

/-- Skipping the dead assignment has interaction zero, for every interpretation with normalized
kernels. -/
theorem dead_interaction {K : Type*} [CommRing K] (I : Interp 0 (Fin 3) Bool Unit Unit (Fin 2) K)
    (hnorm : ∀ f u, ∑ v, I.kern f u v = 1) (obs : List Bool → K) :
    mobius (fun τ => wp I (id : Fin 2 → Fin 2) (cpOf τ) (selOf τ) dead
      (fun st => obs (([2] : List (Fin 3)).map st)) I.init)
      ({Sum.inr ()} : Finset (Fin 2 ⊕ Unit)) = 0 :=
  soundness I id id hnorm obs [2] dead dead_once _ (by decide) (fun _ _ => rfl) dead_valid
    dead_not_supported

end Interactions.SchemeExample
