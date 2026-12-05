import Interactions.Merge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The headline example: each rewrite alone is exact, the pair is not

Three cells, each a `p`-coin (`p` an arbitrary element of a commutative ring `K`). Two merge
sites: cell `1` may reuse cell `0`, and cell `2` may reuse cell `1`. The observable reads cells
`0` and `2` and is `1` when both are `true`.

* `fhat_one`, `fhat_two`: the coefficients at `{1}` and at `{2}` vanish, by the leaf criterion.
* `fhat_pair`: the coefficient at `{1, 2}` is `p - p ^ 2`, by computation.
* `F_one`, `F_two`, `F_pair`: switching either site on alone leaves the expectation unchanged;
  switching both on changes it by `p - p ^ 2`.
-/

namespace Interactions.Example

variable {K : Type*} [CommRing K]

/-- Every cell is a `p`-coin. -/
def law (p : K) : Fin 3 → Bool → K := fun _ b => if b then p else 1 - p

/-- `par 1 = 0` and `par 2 = 1` (the value `par 0 = 0` is never used: `0` is not a site). -/
def par : Fin 3 → Fin 3 := fun c => if c = 2 then 1 else 0

/-- The merge sites. -/
def S : Finset (Fin 3) := {1, 2}

/-- The cells read by the observable. -/
def R : Finset (Fin 3) := {0, 2}

/-- The observable: cells `0` and `2` are both `true`. -/
def g : (Fin 3 → Bool) → K := fun ω => if ω 0 = true ∧ ω 2 = true then 1 else 0

theorem par_lt : ∀ c ∈ S, par c < c := by decide

theorem law_par (p : K) : ∀ c ∈ S, law p c = law p (par c) := fun _ _ => rfl

theorem g_reads : ∀ ω ω' : Fin 3 → Bool, (∀ c ∈ R, ω c = ω' c) → (g ω : K) = g ω' := by
  intro ω ω' h
  have h0 : ω 0 = ω' 0 := h 0 (by decide)
  have h2 : ω 2 = ω' 2 := h 2 (by decide)
  unfold g
  rw [h0, h2]

/-! ## The two single sites: the leaf criterion applies -/

/-- Site `1` alone: cell `1` is a leaf of `{1}` (it is the child) and is not read. -/
theorem fhat_one (p : K) : fhat (law p) par (g : (Fin 3 → Bool) → K) {1} = 0 :=
  fhat_eq_zero_of_leaf (law p) par S par_lt (law_par p) g R g_reads
    (σ := {1}) (by decide) (ℓ := 1) (by decide) (by decide)

/-- Site `2` alone: cell `1` is a leaf of `{2}` (it is the parent) and is not read. -/
theorem fhat_two (p : K) : fhat (law p) par (g : (Fin 3 → Bool) → K) {2} = 0 :=
  fhat_eq_zero_of_leaf (law p) par S par_lt (law_par p) g R g_reads
    (σ := {2}) (by decide) (ℓ := 1) (by decide) (by decide)

theorem F_one (p : K) :
    F (law p) par (g : (Fin 3 → Bool) → K) {1} = F (law p) par g ∅ := by
  have h := fhat_one p
  rw [fhat_eq_mobius, mobius_singleton] at h
  exact sub_eq_zero.mp h

theorem F_two (p : K) :
    F (law p) par (g : (Fin 3 → Bool) → K) {2} = F (law p) par g ∅ := by
  have h := fhat_two p
  rw [fhat_eq_mobius, mobius_singleton] at h
  exact sub_eq_zero.mp h

/-! ## The pair: computation -/

/-- Outcomes of three coins as triples. -/
def tripleEquiv : Bool × Bool × Bool ≃ (Fin 3 → Bool) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun ω := (ω 0, ω 1, ω 2)
  left_inv t := by rcases t with ⟨a, b, c⟩; rfl
  right_inv ω := by funext i; fin_cases i <;> rfl

theorem sum_bool3 (f : (Fin 3 → Bool) → K) :
    ∑ ω, f ω = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  rw [← Equiv.sum_comp tripleEquiv f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem F_eq (p : K) (ρ : Finset (Fin 3)) :
    F (law p) par (g : (Fin 3 → Bool) → K) ρ
      = ∑ a, ∑ b, ∑ c, law p 0 a * law p 1 b * law p 2 c
          * g (fun i => ![a, b, c] (root par ρ i)) := by
  unfold F
  rw [sum_bool3]
  simp [Fin.prod_univ_three]

theorem root_empty (c : Fin 3) : root par ∅ c = c := root_of_notMem (Finset.notMem_empty c)

theorem root_pair_zero : root par {1, 2} 0 = 0 := root_of_notMem (by decide)

theorem root_pair_two : root par {1, 2} 2 = 0 := by
  rw [root_of_mem (c := 2) (by decide) (by decide), show par 2 = 1 from rfl,
    root_of_mem (c := 1) (by decide) (by decide), show par 1 = 0 from rfl, root_pair_zero]

theorem F_empty (p : K) : F (law p) par (g : (Fin 3 → Bool) → K) ∅ = p ^ 2 := by
  rw [F_eq]
  simp [law, g, root_empty]
  ring

theorem F_both (p : K) : F (law p) par (g : (Fin 3 → Bool) → K) {1, 2} = p := by
  rw [F_eq]
  simp [law, g, root_pair_zero, root_pair_two]
  ring

/-- Sites `1` and `2` together: no leaf criterion applies (the leaves `0` and `2` are both read),
and the coefficient is `p - p ^ 2`. -/
theorem fhat_pair (p : K) :
    fhat (law p) par (g : (Fin 3 → Bool) → K) {1, 2} = p - p ^ 2 := by
  rw [fhat_eq_mobius, mobius_pair _ (by decide), F_both, F_one, F_two, F_empty]
  ring

/-- Switching both sites on changes the expectation by `p - p ^ 2`. -/
theorem F_pair (p : K) :
    F (law p) par (g : (Fin 3 → Bool) → K) {1, 2} - F (law p) par g ∅ = p - p ^ 2 := by
  rw [F_both, F_empty]

end Interactions.Example
