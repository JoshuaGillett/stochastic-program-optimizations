import Interactions.Converse
import Interactions.Paths

/-!
# The path criterion for reuse sites, in both directions

A set `paths` of execution paths, where path `π` reads the cells `R π`. The observable of a
program with branches is a sum over paths, `∑ π, g π`, in which `g π` reads only `R π`.

`exists_fhat_ne_zero_iff_paths`: for coin cells, some choice of the per-path observables gives a
nonzero Möbius coefficient at `σ` if and only if some path reads every cell of degree one in the
forest of `σ`. This is the statement "`σ ∈ H` iff the interaction of `σ` can be nonzero", for
reuse sites, at the level of path sums.

What is not in this development: that the event of a program decomposes into such a sum (the tape
view and the reduction to relevant branches), and that every choice of per-path observables used
here is realised by an interpretation of the program's symbols. Both are proved on paper.
-/

namespace Interactions

variable {n : ℕ}

/-- **Path criterion, both directions (reuse sites, coin cells).** -/
theorem exists_fhat_ne_zero_iff_paths {par : Fin n → Fin n} {S σ : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hσ : σ ⊆ S) {ι : Type*} (paths : Finset ι)
    (R : ι → Finset (Fin n)) :
    (∃ t : ℚ, ∃ g : ι → (Fin n → Bool) → ℚ,
        (∀ π ∈ paths, ∀ ω ω' : Fin n → Bool, (∀ c ∈ R π, ω c = ω' c) → g π ω = g π ω') ∧
          fhat (coin t) par (fun ω => ∑ π ∈ paths, g π ω) σ ≠ 0)
      ↔ ∃ π ∈ paths, ∀ ℓ, deg par σ ℓ = 1 → ℓ ∈ R π := by
  classical
  constructor
  · rintro ⟨t, g, hg, hne⟩
    by_contra hcon
    push Not at hcon
    exact hne
      (fhat_eq_zero_of_paths (coin t) par S hpar (fun _ _ => rfl) paths g R hg hσ hcon)
  · rintro ⟨π₀, hπ₀, hleaf⟩
    obtain ⟨t, _, _, hne⟩ := exists_fhat_unanimity_ne_zero (R := R π₀) hpar hσ hleaf
    refine ⟨t, fun π ω => if π = π₀ then unanimity (R π₀) ω else 0, ?_, ?_⟩
    · intro π _ ω ω' h
      show (if π = π₀ then unanimity (R π₀) ω else 0)
        = (if π = π₀ then unanimity (R π₀) ω' else 0)
      by_cases hπ : π = π₀
      · rw [ite_eq_left hπ, ite_eq_left hπ]
        exact unanimity_congr (R π₀) ω ω' (hπ ▸ h)
      · rw [ite_eq_right hπ, ite_eq_right hπ]
    · have hfun : (fun ω : Fin n → Bool =>
          ∑ π ∈ paths, (if π = π₀ then unanimity (R π₀) ω else 0)) = unanimity (R π₀) := by
        funext ω
        rw [Finset.sum_ite_eq' paths π₀ (fun _ => unanimity (R π₀) ω), ite_eq_left hπ₀]
      rw [hfun]
      exact hne

end Interactions
