import Interactions.Merge

/-!
# Observables that are sums over paths

In a program with branches the indicator of the event is a sum over execution paths,
`g = ∑ π, g π`, where the summand of path `π` reads only the cells `R π` in the lineage of that
path. This file lifts the leaf criterion to such sums: if no path reads every cell of degree one
in the forest of `σ`, the Möbius coefficient at `σ` vanishes.

This is the cancellation step of the soundness theorem for reuse sites. The decomposition of a
program's event into such a sum (the tape view and the reduction to relevant branches) is proved
on paper and is not part of this development.
-/

namespace Interactions

variable {n : ℕ} {V K : Type*} [Fintype V] [CommRing K]

/-- The expectation is additive in the observable. -/
theorem F_sum (law : Fin n → V → K) (par : Fin n → Fin n) {ι : Type*} (paths : Finset ι)
    (g : ι → (Fin n → V) → K) (ρ : Finset (Fin n)) :
    F law par (fun ω => ∑ π ∈ paths, g π ω) ρ = ∑ π ∈ paths, F law par (g π) ρ := by
  unfold F
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- The Möbius coefficient is additive in the observable. -/
theorem fhat_sum (law : Fin n → V → K) (par : Fin n → Fin n) {ι : Type*} (paths : Finset ι)
    (g : ι → (Fin n → V) → K) (σ : Finset (Fin n)) :
    fhat law par (fun ω => ∑ π ∈ paths, g π ω) σ = ∑ π ∈ paths, fhat law par (g π) σ := by
  unfold fhat
  simp_rw [F_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Path criterion, soundness for reuse sites.** Let the observable be a sum over paths in
which the summand of `π` reads only the cells `R π`. If every path misses some cell of degree one
in the forest of `σ`, then the Möbius coefficient at `σ` vanishes, for every law. -/
theorem fhat_eq_zero_of_paths (law : Fin n → V → K) (par : Fin n → Fin n) (S : Finset (Fin n))
    (hpar : ∀ c ∈ S, par c < c) (hlaw : ∀ c ∈ S, law c = law (par c))
    {ι : Type*} (paths : Finset ι) (g : ι → (Fin n → V) → K) (R : ι → Finset (Fin n))
    (hg : ∀ π ∈ paths, ∀ ω ω' : Fin n → V, (∀ c ∈ R π, ω c = ω' c) → g π ω = g π ω')
    {σ : Finset (Fin n)} (hσ : σ ⊆ S)
    (hno : ∀ π ∈ paths, ∃ ℓ, deg par σ ℓ = 1 ∧ ℓ ∉ R π) :
    fhat law par (fun ω => ∑ π ∈ paths, g π ω) σ = 0 := by
  rw [fhat_sum]
  refine Finset.sum_eq_zero fun π hπ => ?_
  obtain ⟨ℓ, hdeg, hℓ⟩ := hno π hπ
  exact fhat_eq_zero_of_leaf law par S hpar hlaw (g π) (R π) (hg π hπ) hσ hdeg hℓ

end Interactions
