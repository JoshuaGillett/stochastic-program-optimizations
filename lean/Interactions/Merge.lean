import Interactions.Mobius
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Basic

/-!
# The merge model and the leaf criterion

A program draws `n` cells (`Fin n`) with values in a finite type `V`; cell `c` has weight function
`law c : V → K` (`K` a commutative ring; no positivity or normalization is assumed). A *merge
site* is a cell `c` whose draw may be replaced by a copy of the earlier cell `par c`. A *plan* `ρ`
is the set of sites that are switched on.

* `root par ρ c`: the cell whose draw cell `c` ends up reading under plan `ρ`.
* `F law par g ρ`: the (weighted) expectation of the observable `g` under plan `ρ`.
* `fhat law par g σ`: the Möbius coefficient of `F` at the set of sites `σ`.
* `deg par σ v`: the degree of cell `v` in the forest of merge edges of `σ`.

Main result: `fhat_eq_zero_of_leaf` (Theorem 1, leaf criterion, soundness). If some cell has
degree `1` in `σ` and the observable does not read it, then `fhat law par g σ = 0`.
-/

namespace Interactions

variable {n : ℕ}

/-! ## Roots -/

/-- `root par ρ c`: follow parent pointers from `c` along the sites of `ρ`. The recursion is
guarded by `par c < c`, so the definition is total without any hypothesis on `par`. -/
def root (par : Fin n → Fin n) (ρ : Finset (Fin n)) (c : Fin n) : Fin n :=
  if _ : c ∈ ρ ∧ par c < c then root par ρ (par c) else c
termination_by c.val
decreasing_by omega

/-- The defining equation of `root`. -/
theorem root_eq (par : Fin n → Fin n) (ρ : Finset (Fin n)) (c : Fin n) :
    root par ρ c = if c ∈ ρ ∧ par c < c then root par ρ (par c) else c := by
  conv_lhs => rw [root]
  split_ifs <;> rfl

theorem root_of_notMem {par : Fin n → Fin n} {ρ : Finset (Fin n)} {c : Fin n} (h : c ∉ ρ) :
    root par ρ c = c := by
  rw [root_eq par ρ c, ite_eq_right fun h' => h h'.1]

theorem root_of_mem {par : Fin n → Fin n} {ρ : Finset (Fin n)} {c : Fin n} (h : c ∈ ρ)
    (hlt : par c < c) : root par ρ c = root par ρ (par c) := by
  rw [root_eq par ρ c, ite_eq_left ⟨h, hlt⟩]

/-- For plans made of sites (`ρ ⊆ S` with `par c < c` on `S`) the guard is redundant: `root` is
the recursion `root ρ c = if c ∈ ρ then root ρ (par c) else c`. -/
theorem root_eq_of_subset {par : Fin n → Fin n} {S ρ : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hρ : ρ ⊆ S) (c : Fin n) :
    root par ρ c = if c ∈ ρ then root par ρ (par c) else c := by
  by_cases h : c ∈ ρ
  · rw [ite_eq_left h]
    exact root_of_mem h (hpar c (hρ h))
  · rw [ite_eq_right h]
    exact root_of_notMem h

/-- Strong induction on the cell index. -/
theorem cell_induction {P : Fin n → Prop} (h : ∀ c, (∀ d, d < c → P d) → P c) : ∀ c, P c := by
  have H : ∀ k : ℕ, ∀ c : Fin n, c.val < k → P c := by
    intro k
    induction k with
    | zero => intro c hc; exact absurd hc (Nat.not_lt_zero _)
    | succ k ih =>
      intro c hc
      exact h c fun d hd => ih d (Nat.lt_of_lt_of_le hd (Nat.le_of_lt_succ hc))
  exact fun c => H (c.val + 1) c (Nat.lt_succ_self _)

/-- Case A (roots). If no site of `ρ` has parent `ℓ`, switching the site `ℓ` on changes the root
of no cell other than `ℓ`. -/
theorem root_insert_child (par : Fin n → Fin n) (ρ : Finset (Fin n)) (ℓ : Fin n)
    (hno : ∀ c ∈ ρ, par c ≠ ℓ) :
    ∀ c, c ≠ ℓ → root par (insert ℓ ρ) c = root par ρ c := by
  refine cell_induction fun c ih hc => ?_
  by_cases h : c ∈ ρ ∧ par c < c
  · rw [root_of_mem (Finset.mem_insert_of_mem h.1) h.2, root_of_mem h.1 h.2]
    exact ih (par c) h.2 (hno c h.1)
  · have h' : ¬(c ∈ insert ℓ ρ ∧ par c < c) := by
      rintro ⟨h1, h2⟩
      exact h ⟨(Finset.mem_insert.mp h1).resolve_left hc, h2⟩
    rw [root_eq par (insert ℓ ρ) c, root_eq par ρ c, ite_eq_right h, ite_eq_right h']

/-- Case B (roots). Let `c₀` be a site with parent `ℓ < c₀`, with `c₀, ℓ ∉ ρ` and no site of `ρ`
having parent `ℓ`. Switching `c₀` on composes the root of every cell other than `ℓ` with the
transposition of `c₀` and `ℓ`. -/
theorem root_insert_parent (par : Fin n → Fin n) (ρ : Finset (Fin n)) (c₀ ℓ : Fin n)
    (hpar : par c₀ = ℓ) (hlt : ℓ < c₀) (hc₀ : c₀ ∉ ρ) (hℓρ : ℓ ∉ ρ)
    (hno : ∀ c ∈ ρ, par c ≠ ℓ) :
    ∀ c, c ≠ ℓ → root par (insert c₀ ρ) c = Equiv.swap c₀ ℓ (root par ρ c) := by
  have hℓins : ℓ ∉ insert c₀ ρ := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · exact absurd h (ne_of_lt hlt)
    · exact hℓρ h
  have hlt' : par c₀ < c₀ := by rw [hpar]; exact hlt
  refine cell_induction fun c ih hc => ?_
  by_cases hcc : c = c₀
  · rw [hcc, root_of_mem (Finset.mem_insert_self c₀ ρ) hlt', hpar, root_of_notMem hℓins,
      root_of_notMem hc₀, Equiv.swap_apply_left]
  · by_cases h : c ∈ ρ ∧ par c < c
    · rw [root_of_mem (Finset.mem_insert_of_mem h.1) h.2, root_of_mem h.1 h.2]
      exact ih (par c) h.2 (hno c h.1)
    · have h' : ¬(c ∈ insert c₀ ρ ∧ par c < c) := by
        rintro ⟨h1, h2⟩
        exact h ⟨(Finset.mem_insert.mp h1).resolve_left hcc, h2⟩
      rw [root_eq par (insert c₀ ρ) c, root_eq par ρ c, ite_eq_right h, ite_eq_right h',
        Equiv.swap_apply_of_ne_of_ne hcc hc]

/-! ## Expectations, Möbius coefficients, degrees -/

variable {V K : Type*} [Fintype V] [CommRing K]

/-- The expected observable under plan `ρ`: every cell `c` reads the draw of `root par ρ c`. -/
def F (law : Fin n → V → K) (par : Fin n → Fin n) (g : (Fin n → V) → K)
    (ρ : Finset (Fin n)) : K :=
  ∑ ω : Fin n → V, (∏ c, law c (ω c)) * g (fun c => ω (root par ρ c))

/-- The Möbius (inclusion–exclusion) coefficient of `F` at the set of sites `σ`. -/
def fhat (law : Fin n → V → K) (par : Fin n → Fin n) (g : (Fin n → V) → K)
    (σ : Finset (Fin n)) : K :=
  ∑ ρ ∈ σ.powerset, (-1 : K) ^ (σ.card - ρ.card) * F law par g ρ

theorem fhat_eq_mobius (law : Fin n → V → K) (par : Fin n → Fin n) (g : (Fin n → V) → K)
    (σ : Finset (Fin n)) : fhat law par g σ = mobius (F law par g) σ := rfl

/-- **Theorem 2 in the merge model (Möbius inversion).** -/
theorem F_eq_sum_fhat (law : Fin n → V → K) (par : Fin n → Fin n) (g : (Fin n → V) → K)
    (τ : Finset (Fin n)) : F law par g τ = ∑ σ ∈ τ.powerset, fhat law par g σ :=
  (sum_powerset_mobius (F law par g) τ).symm

/-- **Theorem 2 in the merge model (price decomposition).** The change caused by the plan `τ` is
the sum of the coefficients over the nonempty sets of sites `σ ⊆ τ`. -/
theorem F_sub_empty_eq_sum_fhat (law : Fin n → V → K) (par : Fin n → Fin n)
    (g : (Fin n → V) → K) (τ : Finset (Fin n)) :
    F law par g τ - F law par g ∅ = ∑ σ ∈ τ.powerset.filter (· ≠ ∅), fhat law par g σ :=
  sub_empty_eq_sum_mobius (F law par g) τ

/-- **Theorem 3 in the merge model (generic cancellation).** -/
theorem fhat_eq_zero_of_insert_eq (law : Fin n → V → K) (par : Fin n → Fin n)
    (g : (Fin n → V) → K) {σ : Finset (Fin n)} {e : Fin n} (he : e ∈ σ)
    (h : ∀ ρ, ρ ⊆ σ.erase e → F law par g (insert e ρ) = F law par g ρ) :
    fhat law par g σ = 0 :=
  mobius_eq_zero_of_insert_eq (F law par g) he h

/-- The degree of the cell `v` in the forest of merge edges of `σ`: one for the edge to its own
parent if `v` is a site of `σ`, plus the number of sites of `σ` whose parent is `v`. -/
def deg (par : Fin n → Fin n) (σ : Finset (Fin n)) (v : Fin n) : ℕ :=
  (if v ∈ σ then 1 else 0) + (σ.filter (fun c => par c = v)).card

/-- Reindexing of outcomes by a permutation of the cells. -/
def precomp (s : Equiv.Perm (Fin n)) : (Fin n → V) ≃ (Fin n → V) where
  toFun ω := fun c => ω (s c)
  invFun ω := fun c => ω (s.symm c)
  left_inv ω := by funext c; simp
  right_inv ω := by funext c; simp

/-- Case A. The leaf is the child of its site: switching the site on does not change `F`. -/
theorem F_insert_child (law : Fin n → V → K) (par : Fin n → Fin n) (g : (Fin n → V) → K)
    (R : Finset (Fin n)) (hg : ∀ ω ω' : Fin n → V, (∀ c ∈ R, ω c = ω' c) → g ω = g ω')
    (ρ : Finset (Fin n)) (ℓ : Fin n) (hℓ : ℓ ∉ R) (hno : ∀ c ∈ ρ, par c ≠ ℓ) :
    F law par g (insert ℓ ρ) = F law par g ρ := by
  unfold F
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hgω : g (fun c => ω (root par (insert ℓ ρ) c)) = g (fun c => ω (root par ρ c)) := by
    apply hg
    intro c hc
    have hcℓ : c ≠ ℓ := fun h => hℓ (h ▸ hc)
    show ω (root par (insert ℓ ρ) c) = ω (root par ρ c)
    rw [root_insert_child par ρ ℓ hno c hcℓ]
  rw [hgω]

/-- Case B. The leaf is the parent of its site: switching the site on does not change `F`. -/
theorem F_insert_parent (law : Fin n → V → K) (par : Fin n → Fin n) (g : (Fin n → V) → K)
    (R : Finset (Fin n)) (hg : ∀ ω ω' : Fin n → V, (∀ c ∈ R, ω c = ω' c) → g ω = g ω')
    (ρ : Finset (Fin n)) (c₀ ℓ : Fin n) (hpar : par c₀ = ℓ) (hlt : ℓ < c₀)
    (hlaw : law c₀ = law ℓ) (hc₀ : c₀ ∉ ρ) (hℓρ : ℓ ∉ ρ) (hno : ∀ c ∈ ρ, par c ≠ ℓ)
    (hℓ : ℓ ∉ R) :
    F law par g (insert c₀ ρ) = F law par g ρ := by
  have hlaws : ∀ c, law (Equiv.swap c₀ ℓ c) = law c := by
    intro c
    by_cases h1 : c = c₀
    · rw [h1, Equiv.swap_apply_left, hlaw]
    · by_cases h2 : c = ℓ
      · rw [h2, Equiv.swap_apply_right, hlaw]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  unfold F
  refine Fintype.sum_equiv (precomp (Equiv.swap c₀ ℓ)) _ _ fun ω => ?_
  show (∏ c, law c (ω c)) * g (fun c => ω (root par (insert c₀ ρ) c))
    = (∏ c, law c (ω (Equiv.swap c₀ ℓ c))) * g (fun c => ω (Equiv.swap c₀ ℓ (root par ρ c)))
  have hw : ∏ c, law c (ω (Equiv.swap c₀ ℓ c)) = ∏ c, law c (ω c) := by
    rw [← Equiv.prod_comp (Equiv.swap c₀ ℓ) (fun c => law c (ω c))]
    exact Finset.prod_congr rfl fun c _ => by rw [hlaws c]
  have hgω : g (fun c => ω (root par (insert c₀ ρ) c))
      = g (fun c => ω (Equiv.swap c₀ ℓ (root par ρ c))) := by
    apply hg
    intro c hc
    have hcℓ : c ≠ ℓ := fun h => hℓ (h ▸ hc)
    show ω (root par (insert c₀ ρ) c) = ω (Equiv.swap c₀ ℓ (root par ρ c))
    rw [root_insert_parent par ρ c₀ ℓ hpar hlt hc₀ hℓρ hno c hcℓ]
  rw [hw, hgω]

/-! ## The leaf criterion -/

/-- **Theorem 1 (leaf criterion, soundness).** Let `σ ⊆ S` be a set of merge sites. If some cell
`ℓ` has degree `1` in the forest of merge edges of `σ` and the observable does not read `ℓ`, then
the Möbius coefficient of the expected observable at `σ` vanishes, for every law and every
observable with read set `R`. -/
theorem fhat_eq_zero_of_leaf (law : Fin n → V → K) (par : Fin n → Fin n) (S : Finset (Fin n))
    (hpar : ∀ c ∈ S, par c < c) (hlaw : ∀ c ∈ S, law c = law (par c))
    (g : (Fin n → V) → K) (R : Finset (Fin n))
    (hg : ∀ ω ω' : Fin n → V, (∀ c ∈ R, ω c = ω' c) → g ω = g ω')
    {σ : Finset (Fin n)} (hσ : σ ⊆ S) {ℓ : Fin n} (hdeg : deg par σ ℓ = 1) (hℓ : ℓ ∉ R) :
    fhat law par g σ = 0 := by
  rw [fhat_eq_mobius]
  unfold deg at hdeg
  by_cases hmem : ℓ ∈ σ
  · -- Case A: `ℓ` is a site of `σ` and no site of `σ` has parent `ℓ`.
    rw [ite_eq_left hmem] at hdeg
    have hcard : (σ.filter (fun c => par c = ℓ)).card = 0 := by omega
    have hno : ∀ c ∈ σ, par c ≠ ℓ := by
      intro c hc hpc
      have hcf : c ∈ σ.filter (fun c => par c = ℓ) := Finset.mem_filter.mpr ⟨hc, hpc⟩
      rw [Finset.card_eq_zero.mp hcard] at hcf
      exact Finset.notMem_empty c hcf
    refine mobius_eq_zero_of_insert_eq (F law par g) hmem fun ρ hρ => ?_
    exact F_insert_child law par g R hg ρ ℓ hℓ fun c hc =>
      hno c (Finset.mem_of_mem_erase (hρ hc))
  · -- Case B: `ℓ` is not a site of `σ` and exactly one site `c₀` of `σ` has parent `ℓ`.
    rw [ite_eq_right hmem, zero_add, Finset.card_eq_one] at hdeg
    obtain ⟨c₀, hc₀⟩ := hdeg
    have hc₀f : c₀ ∈ σ.filter (fun c => par c = ℓ) := by
      rw [hc₀]; exact Finset.mem_singleton_self c₀
    obtain ⟨hc₀σ, hc₀par⟩ := Finset.mem_filter.mp hc₀f
    have huniq : ∀ c ∈ σ, par c = ℓ → c = c₀ := by
      intro c hc hpc
      have hcf : c ∈ σ.filter (fun c => par c = ℓ) := Finset.mem_filter.mpr ⟨hc, hpc⟩
      rw [hc₀] at hcf
      exact Finset.mem_singleton.mp hcf
    have hlt : ℓ < c₀ := by rw [← hc₀par]; exact hpar c₀ (hσ hc₀σ)
    have hlaw' : law c₀ = law ℓ := by rw [← hc₀par]; exact hlaw c₀ (hσ hc₀σ)
    refine mobius_eq_zero_of_insert_eq (F law par g) hc₀σ fun ρ hρ => ?_
    refine F_insert_parent law par g R hg ρ c₀ ℓ hc₀par hlt hlaw' ?_ ?_ ?_ hℓ
    · exact fun h => Finset.notMem_erase c₀ σ (hρ h)
    · exact fun h => hmem (Finset.mem_of_mem_erase (hρ h))
    · intro c hc hpc
      exact Finset.ne_of_mem_erase (hρ hc) (huniq c (Finset.mem_of_mem_erase (hρ hc)) hpc)

end Interactions
