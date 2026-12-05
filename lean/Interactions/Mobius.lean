import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Möbius coefficients of a set function

For `F : Finset ι → K` (`K` a commutative ring) the Möbius (inclusion–exclusion) coefficient at
`σ` is `mobius F σ = ∑ ρ ⊆ σ, (-1) ^ (|σ| - |ρ|) * F ρ`.

* `sum_powerset_mobius` (Theorem 2): `∑ σ ⊆ τ, mobius F σ = F τ`.
* `sub_empty_eq_sum_mobius` (Theorem 2, price form):
  `F τ - F ∅ = ∑ σ ⊆ τ, σ ≠ ∅, mobius F σ`.
* `mobius_eq_zero_of_insert_eq` (Theorem 3): if `e ∈ σ` and `F (insert e ρ) = F ρ` for every
  `ρ ⊆ σ.erase e`, then `mobius F σ = 0`.
* `mobius_congr`, `mobius_zero`, `mobius_add`: locality and additivity.
-/

namespace Interactions

variable {ι K : Type*} [CommRing K]

/-- The Möbius (inclusion–exclusion) coefficient of the set function `F` at `σ`. -/
def mobius (F : Finset ι → K) (σ : Finset ι) : K :=
  ∑ ρ ∈ σ.powerset, (-1 : K) ^ (σ.card - ρ.card) * F ρ

theorem mobius_empty (F : Finset ι → K) : mobius F ∅ = F ∅ := by
  simp [mobius]

/-- The coefficient at `σ` only involves the values of `F` on the subsets of `σ`. -/
theorem mobius_congr {F G : Finset ι → K} {σ : Finset ι} (h : ∀ ρ, ρ ⊆ σ → F ρ = G ρ) :
    mobius F σ = mobius G σ :=
  Finset.sum_congr rfl fun ρ hρ => by rw [h ρ (Finset.mem_powerset.mp hρ)]

theorem mobius_zero (σ : Finset ι) : mobius (fun _ => (0 : K)) σ = 0 := by
  simp [mobius]

/-- The coefficient is additive in the set function. -/
theorem mobius_add (F G : Finset ι → K) (σ : Finset ι) :
    mobius (fun ρ => F ρ + G ρ) σ = mobius F σ + mobius G σ := by
  simp [mobius, mul_add, Finset.sum_add_distrib]

variable [DecidableEq ι]

/-- Splitting the coefficient at a fresh element `a`. -/
theorem mobius_insert (F : Finset ι → K) {a : ι} {σ : Finset ι} (ha : a ∉ σ) :
    mobius F (insert a σ) = mobius (fun ρ => F (insert a ρ)) σ - mobius F σ := by
  have e1 : ∑ t ∈ σ.powerset, (-1 : K) ^ ((insert a σ).card - t.card) * F t
      = - ∑ t ∈ σ.powerset, (-1 : K) ^ (σ.card - t.card) * F t := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hle : t.card ≤ σ.card := Finset.card_le_card (Finset.mem_powerset.mp ht)
    have h1 : (insert a σ).card - t.card = (σ.card - t.card) + 1 := by
      rw [Finset.card_insert_of_notMem ha]; omega
    rw [h1, pow_succ]; ring
  have e2 : ∑ t ∈ σ.powerset,
        (-1 : K) ^ ((insert a σ).card - (insert a t).card) * F (insert a t)
      = ∑ t ∈ σ.powerset, (-1 : K) ^ (σ.card - t.card) * F (insert a t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have hta : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
    have h1 : (insert a σ).card - (insert a t).card = σ.card - t.card := by
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hta]; omega
    rw [h1]
  unfold mobius
  rw [Finset.sum_powerset_insert ha, e1, e2]
  ring

theorem mobius_singleton (F : Finset ι → K) (a : ι) : mobius F {a} = F {a} - F ∅ := by
  simpa [mobius_empty] using mobius_insert F (Finset.notMem_empty a)

theorem mobius_pair (F : Finset ι → K) {a b : ι} (hab : a ≠ b) :
    mobius F {a, b} = F {a, b} - F {a} - F {b} + F ∅ := by
  have h := mobius_insert F (a := a) (σ := {b}) fun hmem => hab (Finset.mem_singleton.mp hmem)
  rw [mobius_singleton, mobius_singleton] at h
  rw [h]
  simp only [Finset.insert_empty]
  ring

/-- **Theorem 2 (Möbius inversion).** A set function is the sum of its Möbius coefficients. -/
theorem sum_powerset_mobius (F : Finset ι → K) (τ : Finset ι) :
    ∑ σ ∈ τ.powerset, mobius F σ = F τ := by
  induction τ using Finset.induction_on generalizing F with
  | empty => simp [mobius_empty]
  | insert a τ ha ih =>
    have hstep : ∀ σ ∈ τ.powerset,
        mobius F (insert a σ) = mobius (fun ρ => F (insert a ρ)) σ - mobius F σ :=
      fun σ hσ => mobius_insert F (fun h => ha (Finset.mem_powerset.mp hσ h))
    rw [Finset.sum_powerset_insert ha, Finset.sum_congr rfl hstep, Finset.sum_sub_distrib,
      ih, ih]
    ring

/-- **Theorem 2 (price decomposition).** The change `F τ - F ∅` is the sum of the Möbius
coefficients over the nonempty subsets of `τ`. -/
theorem sub_empty_eq_sum_mobius (F : Finset ι → K) (τ : Finset ι) :
    F τ - F ∅ = ∑ σ ∈ τ.powerset.filter (· ≠ ∅), mobius F σ := by
  rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.empty_mem_powerset τ),
    sum_powerset_mobius, mobius_empty]

/-- **Theorem 3 (generic cancellation).** If switching `e` on never changes `F` below `σ`, the
Möbius coefficient at `σ` vanishes. -/
theorem mobius_eq_zero_of_insert_eq (F : Finset ι → K) {σ : Finset ι} {e : ι} (he : e ∈ σ)
    (h : ∀ ρ, ρ ⊆ σ.erase e → F (insert e ρ) = F ρ) : mobius F σ = 0 := by
  have hsplit := mobius_insert F (Finset.notMem_erase e σ)
  rw [Finset.insert_erase he] at hsplit
  rw [hsplit, sub_eq_zero]
  unfold mobius
  exact Finset.sum_congr rfl fun ρ hρ =>
    congrArg (fun x => (-1 : K) ^ ((σ.erase e).card - ρ.card) * x)
      (h ρ (Finset.mem_powerset.mp hρ))

/-! ## Iterated coefficients -/

omit [DecidableEq ι] in
theorem mobius_sub (F G : Finset ι → K) (σ : Finset ι) :
    mobius (fun ρ => F ρ - G ρ) σ = mobius F σ - mobius G σ := by
  simp [mobius, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
theorem mobius_mul_left (k : K) (F : Finset ι → K) (σ : Finset ι) :
    mobius (fun ρ => k * F ρ) σ = k * mobius F σ := by
  unfold mobius
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => by ring

omit [DecidableEq ι] in
theorem mobius_mul_right (k : K) (F : Finset ι → K) (σ : Finset ι) :
    mobius (fun ρ => F ρ * k) σ = mobius F σ * k := by
  unfold mobius
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ρ _ => by ring

omit [DecidableEq ι] in
/-- The coefficient of a weighted sum of set functions. -/
theorem mobius_sum {β : Type*} (t : Finset β) (w : β → K) (g : β → Finset ι → K)
    (σ : Finset ι) :
    mobius (fun ρ => ∑ x ∈ t, w x * g x ρ) σ = ∑ x ∈ t, w x * mobius (g x) σ := by
  unfold mobius
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ρ _ => by ring

omit [DecidableEq ι] in
/-- A set function that vanishes below `σ` has coefficient zero at `σ`. -/
theorem exists_ne_zero_of_mobius_ne_zero {F : Finset ι → K} {σ : Finset ι}
    (h : mobius F σ ≠ 0) : ∃ ρ, ρ ⊆ σ ∧ F ρ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  unfold mobius
  exact Finset.sum_eq_zero fun ρ hρ => by rw [hcon ρ (Finset.mem_powerset.mp hρ), mul_zero]

/-- The coefficient of a constant function. -/
theorem mobius_const (Y : K) (σ : Finset ι) :
    mobius (fun _ => Y) σ = if σ = ∅ then Y else 0 := by
  induction σ using Finset.induction_on with
  | empty => rw [mobius_empty, ite_eq_left rfl]
  | insert a s ha _ =>
    rw [mobius_insert _ ha, sub_self, ite_eq_right (Finset.insert_nonempty a s).ne_empty]

/-- The coefficient at a disjoint union is the iterated coefficient. -/
theorem mobius_union {S T : Finset ι} (h : Disjoint S T) (F : Finset ι → K) :
    mobius F (S ∪ T) = mobius (fun A => mobius (fun B => F (A ∪ B)) T) S := by
  induction T using Finset.induction_on generalizing F with
  | empty =>
    rw [Finset.union_empty]
    refine mobius_congr fun A _ => ?_
    rw [mobius_empty, Finset.union_empty]
  | insert b T hb ih =>
    have hbS : b ∉ S := fun hbS =>
      Finset.disjoint_left.mp h hbS (Finset.mem_insert_self b T)
    have hST : Disjoint S T :=
      Finset.disjoint_of_subset_right (Finset.subset_insert b T) h
    have hbu : b ∉ S ∪ T := fun hmem =>
      (Finset.mem_union.mp hmem).elim hbS hb
    rw [Finset.union_insert, mobius_insert F hbu, ih hST, ih hST, ← mobius_sub]
    refine mobius_congr fun A _ => ?_
    rw [mobius_insert _ hb]
    simp only [Finset.union_insert]

/-- The coefficient at an injective image. -/
theorem mobius_image {κ : Type*} [DecidableEq κ] (e : ι → κ) (he : Function.Injective e)
    (F : Finset κ → K) (s : Finset ι) :
    mobius F (s.image e) = mobius (fun A => F (A.image e)) s := by
  induction s using Finset.induction_on generalizing F with
  | empty => rw [Finset.image_empty, mobius_empty, mobius_empty, Finset.image_empty]
  | insert a s ha ih =>
    have hea : e a ∉ s.image e := fun hmem => by
      obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp hmem
      exact ha (he hxa ▸ hx)
    rw [Finset.image_insert, mobius_insert F hea, ih, ih, mobius_insert _ ha]
    simp only [Finset.image_insert]

/-! ## One switch -/

/-- A switch `a` whose "on" position gives `X` and whose "off" position gives a constant `Y`
that vanishes when no other switch is left. -/
theorem mobius_switch_on {a : ι} {S : Finset ι} (ha : a ∉ S) (G X : Finset ι → K) (Y : K)
    (hon : ∀ T, T ⊆ S → G (insert a T) = X T) (hoff : ∀ T, T ⊆ S → G T = Y)
    (hY : S = ∅ → Y = 0) : mobius G (insert a S) = mobius X S := by
  rw [mobius_insert G ha, mobius_congr hon, mobius_congr hoff, mobius_const]
  by_cases hS : S = ∅
  · rw [ite_eq_left hS, hY hS, sub_zero]
  · rw [ite_eq_right hS, sub_zero]

/-- The same with the roles of "on" and "off" exchanged: the sign changes. -/
theorem mobius_switch_off {a : ι} {S : Finset ι} (ha : a ∉ S) (G X : Finset ι → K) (Y : K)
    (hon : ∀ T, T ⊆ S → G T = X T) (hoff : ∀ T, T ⊆ S → G (insert a T) = Y)
    (hY : S = ∅ → Y = 0) : mobius G (insert a S) = -mobius X S := by
  rw [mobius_insert G ha, mobius_congr hoff, mobius_congr hon, mobius_const]
  by_cases hS : S = ∅
  · rw [ite_eq_left hS, hY hS, zero_sub]
  · rw [ite_eq_right hS, zero_sub]

/-- A switch with no effect. -/
theorem mobius_switch_const {a : ι} {S : Finset ι} (ha : a ∉ S) (G : Finset ι → K) (Y : K)
    (h₁ : ∀ T, T ⊆ S → G (insert a T) = Y) (h₂ : ∀ T, T ⊆ S → G T = Y) :
    mobius G (insert a S) = 0 := by
  rw [mobius_insert G ha, mobius_congr h₁, mobius_congr h₂, sub_self]

end Interactions
