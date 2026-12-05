import Interactions.Merge
import Mathlib.Tactic

/-!
# The converse of the leaf criterion

`Interactions.fhat_eq_zero_of_leaf` says: if some cell of degree one in the forest of `σ` is not
read, the Möbius coefficient at `σ` vanishes, for every law and every observable. This file proves
the converse for coins. If every cell of degree one is read, then the *unanimity* observable
("every read cell is `true`") has a nonzero coefficient at `σ` when the cells are coins of small
bias.

* `classes par R ρ`: the number of classes into which the plan `ρ` partitions the read cells.
* `F_unanimity`: under plan `ρ` the unanimity observable has expectation `t ^ classes par R ρ`.
* `classes_lt_of_ssubset`: if every cell of degree one in `σ` is read, a proper subplan of `σ`
  leaves strictly more classes than `σ`.
* `fhat_unanimity_pos`: then the coefficient at `σ` is positive whenever `t * 2 ^ |σ| < 1`.
* `exists_fhat_ne_zero_iff`: both directions together.
-/

namespace Interactions

variable {n : ℕ}

/-! ## More about roots -/

theorem root_le (par : Fin n → Fin n) (ρ : Finset (Fin n)) : ∀ c, root par ρ c ≤ c := by
  refine cell_induction fun c ih => ?_
  by_cases h : c ∈ ρ ∧ par c < c
  · rw [root_of_mem h.1 h.2]
    exact le_trans (ih (par c) h.2) (le_of_lt h.2)
  · rw [root_eq par ρ c, ite_eq_right h]

/-- The root of a cell is not a site of the plan. -/
theorem root_notMem {par : Fin n → Fin n} {S ρ : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hρ : ρ ⊆ S) : ∀ c, root par ρ c ∉ ρ := by
  refine cell_induction fun c ih => ?_
  by_cases h : c ∈ ρ
  · rw [root_of_mem h (hpar c (hρ h))]
    exact ih (par c) (hpar c (hρ h))
  · rw [root_of_notMem h]
    exact h

/-- A larger plan puts a cell and its root under a smaller plan in the same class. -/
theorem root_root_of_subset {par : Fin n → Fin n} {S ρ σ : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hρσ : ρ ⊆ σ) (hσ : σ ⊆ S) :
    ∀ c, root par σ (root par ρ c) = root par σ c := by
  refine cell_induction fun c ih => ?_
  by_cases h : c ∈ ρ
  · have hlt := hpar c (hσ (hρσ h))
    rw [root_of_mem h hlt, root_of_mem (hρσ h) hlt]
    exact ih (par c) hlt
  · rw [root_of_notMem h]

/-- Switching off a site that is not on the way from `b` to its root does not change the root
of `b`. -/
theorem root_erase_of_ne {par : Fin n → Fin n} {S ρ : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hρ : ρ ⊆ S) (e : Fin n) :
    ∀ b, root par ρ e ≠ root par ρ b → root par (ρ.erase e) b = root par ρ b := by
  refine cell_induction fun b ih hne => ?_
  by_cases h : b ∈ ρ
  · have hbe : b ≠ e := fun hb => hne (by rw [hb])
    have hlt := hpar b (hρ h)
    have h' : b ∈ ρ.erase e := Finset.mem_erase.mpr ⟨hbe, h⟩
    rw [root_of_mem h' hlt, root_of_mem h hlt]
    apply ih (par b) hlt
    rw [← root_of_mem h hlt]
    exact hne
  · have h' : b ∉ ρ.erase e := fun hb => h (Finset.mem_of_mem_erase hb)
    rw [root_of_notMem h', root_of_notMem h]

/-- If the root of `x` is not `x` itself, the root is the parent of some site. -/
theorem exists_child_of_root_ne {par : Fin n → Fin n} {S σ : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hσ : σ ⊆ S) :
    ∀ x, root par σ x ≠ x → ∃ c ∈ σ, par c = root par σ x := by
  refine cell_induction fun x ih hne => ?_
  by_cases h : x ∈ σ
  · have hlt := hpar x (hσ h)
    by_cases hp : root par σ (par x) = par x
    · exact ⟨x, h, by rw [root_of_mem h hlt, hp]⟩
    · obtain ⟨c, hc, hcp⟩ := ih (par x) hlt hp
      exact ⟨c, hc, by rw [root_of_mem h hlt, hcp]⟩
  · exact absurd (root_of_notMem h) hne

/-! ## Cells of degree one on both sides of an edge -/

/-- Below every site `e` of `σ` there is a cell of degree one: the cell of largest index in the
class of `e` once `e` is switched off. -/
theorem exists_leaf_below {par : Fin n → Fin n} {S σ : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hσ : σ ⊆ S) {e : Fin n} (he : e ∈ σ) :
    ∃ a, root par (σ.erase e) a = e ∧ deg par σ a = 1 := by
  classical
  have heA : e ∈ Finset.univ.filter (fun x => root par (σ.erase e) x = e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ e, root_of_notMem (Finset.notMem_erase e σ)⟩
  obtain ⟨a, haA, hmax⟩ :=
    (Finset.univ.filter (fun x => root par (σ.erase e) x = e)).exists_max_image (fun x => x)
      ⟨e, heA⟩
  have ha : root par (σ.erase e) a = e := (Finset.mem_filter.mp haA).2
  refine ⟨a, ha, ?_⟩
  have haσ : a ∈ σ := by
    by_cases hae : a = e
    · rw [hae]; exact he
    · by_contra hna
      have hna' : a ∉ σ.erase e := fun h => hna (Finset.mem_of_mem_erase h)
      rw [root_of_notMem hna'] at ha
      exact hae ha
  have hno : σ.filter (fun c => par c = a) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro c hc hpc
    have hlt : par c < c := hpar c (hσ hc)
    by_cases hce : c = e
    · have hae : a < e := by rw [← hpc, ← hce]; exact hlt
      have h1 : e ≤ a := ha ▸ root_le par (σ.erase e) a
      exact absurd hae (not_lt_of_ge h1)
    · have hc' : c ∈ σ.erase e := Finset.mem_erase.mpr ⟨hce, hc⟩
      have hcA : c ∈ Finset.univ.filter (fun x => root par (σ.erase e) x = e) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
        rw [root_of_mem hc' hlt, hpc]
        exact ha
      have hca : c ≤ a := hmax c hcA
      have hac : a < c := hpc ▸ hlt
      exact absurd hac (not_lt_of_ge hca)
  unfold deg
  rw [ite_eq_left haσ, hno]
  rfl

/-- If every cell of degree one in `σ` is read, then for every site `e` of `σ` two read cells lie
in one class of `σ` and in different classes once `e` is switched off. -/
theorem exists_split_pair {par : Fin n → Fin n} {S σ R : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hσ : σ ⊆ S) (hleaf : ∀ ℓ, deg par σ ℓ = 1 → ℓ ∈ R)
    {e : Fin n} (he : e ∈ σ) :
    ∃ a ∈ R, ∃ b ∈ R, root par σ a = root par σ b ∧
      root par (σ.erase e) a ≠ root par (σ.erase e) b := by
  classical
  have hσ'σ : σ.erase e ⊆ σ := Finset.erase_subset e σ
  have hσ'S : σ.erase e ⊆ S := hσ'σ.trans hσ
  obtain ⟨a, ha, hadeg⟩ := exists_leaf_below hpar hσ he
  have haR : a ∈ R := hleaf a hadeg
  obtain ⟨r, hr⟩ : ∃ r, root par σ e = r := ⟨_, rfl⟩
  have hrσ : r ∉ σ := hr ▸ root_notMem hpar hσ e
  have hrσ' : r ∉ σ.erase e := fun h => hrσ (hσ'σ h)
  have hlt : par e < e := hpar e (hσ he)
  have hre : r < e := by
    rw [← hr, root_of_mem he hlt]
    exact lt_of_le_of_lt (root_le par σ (par e)) hlt
  have hroota : root par σ a = r := by
    rw [← root_root_of_subset hpar hσ'σ hσ a, ha, hr]
  by_cases hrR : r ∈ R
  · refine ⟨a, haR, r, hrR, ?_, ?_⟩
    · rw [hroota, root_of_notMem hrσ]
    · rw [ha, root_of_notMem hrσ']
      exact (ne_of_lt hre).symm
  · -- `r` is not read, so its degree is not one: two sites have parent `r`.
    have hdeg : deg par σ r ≠ 1 := fun h => hrR (hleaf r h)
    have hne : root par σ e ≠ e := by rw [hr]; exact ne_of_lt hre
    obtain ⟨c₀, hc₀, hc₀p⟩ := exists_child_of_root_ne hpar hσ e hne
    rw [hr] at hc₀p
    have hcard : 1 < (σ.filter (fun c => par c = r)).card := by
      unfold deg at hdeg
      rw [ite_eq_right hrσ, zero_add] at hdeg
      have hpos : 0 < (σ.filter (fun c => par c = r)).card :=
        Finset.card_pos.mpr ⟨c₀, Finset.mem_filter.mpr ⟨hc₀, hc₀p⟩⟩
      omega
    obtain ⟨c, hc, c', hc', hcc'⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨hcσ, hcp⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc'σ, hc'p⟩ := Finset.mem_filter.mp hc'
    -- One of the two does not lie above `e`.
    have key : ∃ c₂ ∈ σ, par c₂ = r ∧ root par (σ.erase c₂) e ≠ c₂ := by
      by_cases h1 : root par (σ.erase c) e = c
      · refine ⟨c', hc'σ, hc'p, ?_⟩
        have hrc : r ∉ σ.erase c := fun h => hrσ (Finset.mem_of_mem_erase h)
        have hrc' : r ∉ σ.erase c' := fun h => hrσ (Finset.mem_of_mem_erase h)
        have hltc : r < c := by rw [← hcp]; exact hpar c (hσ hcσ)
        have hltc' : r < c' := by rw [← hc'p]; exact hpar c' (hσ hc'σ)
        have hSc : σ.erase c ⊆ S := (Finset.erase_subset c σ).trans hσ
        have hSc' : σ.erase c' ⊆ S := (Finset.erase_subset c' σ).trans hσ
        have h2 : root par (σ.erase c) c' = r := by
          rw [root_of_mem (Finset.mem_erase.mpr ⟨hcc'.symm, hc'σ⟩) (hpar c' (hσ hc'σ)), hc'p,
            root_of_notMem hrc]
        have h3 : root par ((σ.erase c).erase c') e = c := by
          have hne' : root par (σ.erase c) c' ≠ root par (σ.erase c) e := by
            rw [h2, h1]; exact ne_of_lt hltc
          rw [root_erase_of_ne hpar hSc c' e hne', h1]
        have hτ : (σ.erase c).erase c' ⊆ σ.erase c' := fun x hx =>
          Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hx).1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)⟩
        have h4 : root par (σ.erase c') e = r := by
          rw [← root_root_of_subset hpar hτ hSc' e, h3,
            root_of_mem (Finset.mem_erase.mpr ⟨hcc', hcσ⟩) (hpar c (hσ hcσ)), hcp,
            root_of_notMem hrc']
        rw [h4]
        exact ne_of_lt hltc'
      · exact ⟨c, hcσ, hcp, h1⟩
    obtain ⟨c₂, hc₂σ, hc₂p, hc₂e⟩ := key
    obtain ⟨b, hb, hbdeg⟩ := exists_leaf_below hpar hσ hc₂σ
    have hbR : b ∈ R := hleaf b hbdeg
    have hc₂ne : c₂ ≠ e := by
      intro h
      apply hc₂e
      rw [h]
      exact root_of_notMem (Finset.notMem_erase e σ)
    have hb' : root par (σ.erase e) b = r := by
      have hτ : (σ.erase c₂).erase e ⊆ σ.erase e := fun x hx =>
        Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)⟩
      have hne' : root par (σ.erase c₂) e ≠ root par (σ.erase c₂) b := by
        rw [hb]; exact hc₂e
      have h2 : root par ((σ.erase c₂).erase e) b = c₂ := by
        rw [root_erase_of_ne hpar ((Finset.erase_subset c₂ σ).trans hσ) e b hne', hb]
      have hc₂σ' : c₂ ∈ σ.erase e := Finset.mem_erase.mpr ⟨hc₂ne, hc₂σ⟩
      rw [← root_root_of_subset hpar hτ hσ'S b, h2,
        root_of_mem hc₂σ' (hpar c₂ (hσ hc₂σ)), hc₂p, root_of_notMem hrσ']
    refine ⟨a, haR, b, hbR, ?_, ?_⟩
    · rw [hroota, ← root_root_of_subset hpar hσ'σ hσ b, hb', root_of_notMem hrσ]
    · rw [ha, hb']
      exact (ne_of_lt hre).symm

/-! ## Counting classes of read cells -/

/-- The number of classes into which the plan `ρ` partitions the read cells `R`. -/
def classes (par : Fin n → Fin n) (R ρ : Finset (Fin n)) : ℕ :=
  (R.image (root par ρ)).card

theorem classes_mono {par : Fin n → Fin n} {S ρ σ : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hρσ : ρ ⊆ σ) (hσ : σ ⊆ S) (R : Finset (Fin n)) :
    classes par R σ ≤ classes par R ρ := by
  unfold classes
  have him : R.image (root par σ) = (R.image (root par ρ)).image (root par σ) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun c _ => (root_root_of_subset hpar hρσ hσ c).symm
  rw [him]
  exact Finset.card_image_le

theorem classes_erase_lt {par : Fin n → Fin n} {S σ R : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hσ : σ ⊆ S) (hleaf : ∀ ℓ, deg par σ ℓ = 1 → ℓ ∈ R)
    {e : Fin n} (he : e ∈ σ) :
    classes par R σ < classes par R (σ.erase e) := by
  classical
  obtain ⟨a, haR, b, hbR, hab, hne⟩ := exists_split_pair hpar hσ hleaf he
  have hσ'σ : σ.erase e ⊆ σ := Finset.erase_subset e σ
  unfold classes
  have him : R.image (root par σ)
      = ((R.image (root par (σ.erase e))).erase (root par (σ.erase e) a)).image (root par σ) := by
    ext z
    constructor
    · intro hz
      obtain ⟨c, hc, hcz⟩ := Finset.mem_image.mp hz
      by_cases hcx : root par (σ.erase e) c = root par (σ.erase e) a
      · refine Finset.mem_image.mpr ⟨root par (σ.erase e) b,
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_image_of_mem _ hbR⟩, ?_⟩
        rw [root_root_of_subset hpar hσ'σ hσ b, ← hab, ← root_root_of_subset hpar hσ'σ hσ a,
          ← hcx, root_root_of_subset hpar hσ'σ hσ c]
        exact hcz
      · refine Finset.mem_image.mpr ⟨root par (σ.erase e) c,
          Finset.mem_erase.mpr ⟨hcx, Finset.mem_image_of_mem _ hc⟩, ?_⟩
        rw [root_root_of_subset hpar hσ'σ hσ c]
        exact hcz
    · intro hz
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz
      obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hw)
      rw [← hwz, ← hcw, root_root_of_subset hpar hσ'σ hσ c]
      exact Finset.mem_image_of_mem _ hc
  rw [him]
  exact lt_of_le_of_lt Finset.card_image_le
    (Finset.card_erase_lt_of_mem (Finset.mem_image_of_mem _ haR))

/-- If every cell of degree one in `σ` is read, a proper subplan of `σ` leaves strictly more
classes of read cells than `σ`. -/
theorem classes_lt_of_ssubset {par : Fin n → Fin n} {S σ R ρ : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hσ : σ ⊆ S) (hleaf : ∀ ℓ, deg par σ ℓ = 1 → ℓ ∈ R)
    (hρ : ρ ⊆ σ) (hne : ρ ≠ σ) :
    classes par R σ < classes par R ρ := by
  obtain ⟨e, heσ, heρ⟩ : ∃ e ∈ σ, e ∉ ρ := by
    by_contra h
    push Not at h
    exact hne (Finset.Subset.antisymm hρ h)
  have h1 : classes par R σ < classes par R (σ.erase e) := classes_erase_lt hpar hσ hleaf heσ
  have h2 : classes par R (σ.erase e) ≤ classes par R ρ :=
    classes_mono hpar (Finset.subset_erase.mpr ⟨hρ, heρ⟩) ((Finset.erase_subset e σ).trans hσ) R
  exact lt_of_lt_of_le h1 h2

/-! ## Coins and the unanimity observable -/

/-- Every cell is a coin that is `true` with weight `t`. -/
def coin (t : ℚ) : Fin n → Bool → ℚ := fun _ b => if b then t else 1 - t

/-- The unanimity observable: every read cell is `true`. -/
def unanimity (R : Finset (Fin n)) : (Fin n → Bool) → ℚ :=
  fun ω => if ∀ c ∈ R, ω c = true then 1 else 0

/-- The unanimity observable reads only the cells of `R`. -/
theorem unanimity_congr (R : Finset (Fin n)) (ω ω' : Fin n → Bool)
    (h : ∀ c ∈ R, ω c = ω' c) : unanimity R ω = unanimity R ω' := by
  unfold unanimity
  have hiff : (∀ c ∈ R, ω c = true) ↔ (∀ c ∈ R, ω' c = true) :=
    ⟨fun H c hc => (h c hc) ▸ H c hc, fun H c hc => (h c hc).symm ▸ H c hc⟩
  by_cases H : ∀ c ∈ R, ω c = true
  · rw [ite_eq_left H, ite_eq_left (hiff.mp H)]
  · rw [ite_eq_right H, ite_eq_right (fun H' => H (hiff.mpr H'))]

/-- The probability that every cell of `A` is `true`. -/
theorem sum_coin_all_true (t : ℚ) (A : Finset (Fin n)) :
    ∑ ω : Fin n → Bool, (∏ c, coin t c (ω c)) * (if ∀ a ∈ A, ω a = true then 1 else 0)
      = t ^ A.card := by
  classical
  have h : ∀ ω : Fin n → Bool,
      (∏ c, coin t c (ω c)) * (if ∀ a ∈ A, ω a = true then (1 : ℚ) else 0)
        = ∏ c, (coin t c (ω c) * (if c ∈ A then (if ω c = true then 1 else 0) else 1)) := by
    intro ω
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases hA : ∀ a ∈ A, ω a = true
    · rw [ite_eq_left hA]
      symm
      refine Finset.prod_eq_one fun c _ => ?_
      by_cases hc : c ∈ A
      · rw [ite_eq_left hc, ite_eq_left (hA c hc)]
      · rw [ite_eq_right hc]
    · rw [ite_eq_right hA]
      symm
      obtain ⟨a, haA, ha⟩ : ∃ a ∈ A, ¬ω a = true := by
        by_contra hcon
        exact hA fun a haA => by_contra fun hna => hcon ⟨a, haA, hna⟩
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      rw [ite_eq_left haA, ite_eq_right ha]
  have h2 : ∀ c : Fin n,
      ∑ b : Bool, coin t c b * (if c ∈ A then (if b = true then (1 : ℚ) else 0) else 1)
        = if c ∈ A then t else 1 := by
    intro c
    rw [Fintype.sum_bool]
    by_cases hc : c ∈ A
    · simp [coin, hc]
    · simp [coin, hc]
  calc ∑ ω : Fin n → Bool, (∏ c, coin t c (ω c)) * (if ∀ a ∈ A, ω a = true then 1 else 0)
      = ∑ ω : Fin n → Bool,
          ∏ c, (coin t c (ω c) * (if c ∈ A then (if ω c = true then 1 else 0) else 1)) :=
        Finset.sum_congr rfl fun ω _ => h ω
    _ = ∏ c, ∑ b : Bool, coin t c b * (if c ∈ A then (if b = true then (1 : ℚ) else 0) else 1) :=
        (Fintype.prod_sum fun c b =>
          coin t c b * (if c ∈ A then (if b = true then (1 : ℚ) else 0) else 1)).symm
    _ = ∏ c, (if c ∈ A then t else 1) := Finset.prod_congr rfl fun c _ => h2 c
    _ = t ^ A.card := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Under plan `ρ` the unanimity observable has expectation `t ^ (number of classes)`. -/
theorem F_unanimity (t : ℚ) (par : Fin n → Fin n) (R ρ : Finset (Fin n)) :
    F (coin t) par (unanimity R) ρ = t ^ classes par R ρ := by
  classical
  unfold F classes
  rw [← sum_coin_all_true t (R.image (root par ρ))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  have hiff : (∀ c ∈ R, ω (root par ρ c) = true) ↔ ∀ a ∈ R.image (root par ρ), ω a = true := by
    constructor
    · intro H a ha
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
      exact H c hc
    · intro H c hc
      exact H _ (Finset.mem_image_of_mem _ hc)
  show (if ∀ c ∈ R, ω (root par ρ c) = true then (1 : ℚ) else 0) = _
  by_cases H : ∀ c ∈ R, ω (root par ρ c) = true
  · rw [ite_eq_left H, ite_eq_left (hiff.mp H)]
  · rw [ite_eq_right H, ite_eq_right (fun H' => H (hiff.mpr H'))]

/-! ## The converse -/

/-- **Converse of the leaf criterion, quantitative form.** If every cell of degree one in the
forest of `σ` is read, the Möbius coefficient of the unanimity observable at `σ` is positive for
coins of weight `t` with `t * 2 ^ |σ| < 1`. -/
theorem fhat_unanimity_pos {par : Fin n → Fin n} {S σ R : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hσ : σ ⊆ S) (hleaf : ∀ ℓ, deg par σ ℓ = 1 → ℓ ∈ R)
    {t : ℚ} (ht0 : 0 < t) (ht : t * 2 ^ σ.card < 1) :
    0 < fhat (coin t) par (unanimity R) σ := by
  classical
  have h2k : (1 : ℚ) ≤ 2 ^ σ.card := one_le_pow₀ (by norm_num)
  have ht1 : t ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2k ht0.le
    linarith
  obtain ⟨m, hm⟩ : ∃ m, classes par R σ = m := ⟨_, rfl⟩
  have hF : ∀ ρ, F (coin t) par (unanimity R) ρ = t ^ classes par R ρ :=
    fun ρ => F_unanimity t par R ρ
  unfold fhat
  rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self σ), hF σ, hm, Nat.sub_self, pow_zero,
    one_mul]
  have hrest : ∀ ρ ∈ σ.powerset.erase σ,
      -(t ^ (m + 1)) ≤ (-1 : ℚ) ^ (σ.card - ρ.card) * F (coin t) par (unanimity R) ρ := by
    intro ρ hρ
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hρ
    have hlt : m < classes par R ρ := by
      rw [← hm]
      exact classes_lt_of_ssubset hpar hσ hleaf (Finset.mem_powerset.mp hsub) hne
    have hpow : t ^ classes par R ρ ≤ t ^ (m + 1) := pow_le_pow_of_le_one ht0.le ht1 hlt
    have hnn : 0 ≤ t ^ classes par R ρ := pow_nonneg ht0.le _
    rw [hF ρ]
    rcases neg_one_pow_eq_or ℚ (σ.card - ρ.card) with h | h <;> rw [h] <;> linarith
  have hcard : ((σ.powerset.erase σ).card : ℚ) = 2 ^ σ.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_powerset_self σ), Finset.card_powerset,
      Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hsum : -((2 ^ σ.card - 1) * t ^ (m + 1))
      ≤ ∑ ρ ∈ σ.powerset.erase σ,
          (-1 : ℚ) ^ (σ.card - ρ.card) * F (coin t) par (unanimity R) ρ := by
    calc -((2 ^ σ.card - 1) * t ^ (m + 1)) = ∑ _ρ ∈ σ.powerset.erase σ, -(t ^ (m + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          ring
      _ ≤ _ := Finset.sum_le_sum hrest
  have hmpos : 0 < t ^ m := pow_pos ht0 m
  have h3 : (2 ^ σ.card - 1) * t < 1 := by nlinarith
  have h4 : (2 ^ σ.card - 1) * t ^ (m + 1) < t ^ m := by
    calc (2 ^ σ.card - 1) * t ^ (m + 1) = t ^ m * ((2 ^ σ.card - 1) * t) := by ring
      _ < t ^ m * 1 := mul_lt_mul_of_pos_left h3 hmpos
      _ = t ^ m := mul_one _
  linarith

/-- **Converse of the leaf criterion.** If every cell of degree one in the forest of `σ` is read,
some coin makes the Möbius coefficient of the unanimity observable at `σ` nonzero. -/
theorem exists_fhat_unanimity_ne_zero {par : Fin n → Fin n} {S σ R : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hσ : σ ⊆ S) (hleaf : ∀ ℓ, deg par σ ℓ = 1 → ℓ ∈ R) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧ fhat (coin t) par (unanimity R) σ ≠ 0 := by
  have h2 : (0 : ℚ) < 2 ^ (σ.card + 1) := by positivity
  have ht0 : (0 : ℚ) < 1 / 2 ^ (σ.card + 1) := by positivity
  refine ⟨1 / 2 ^ (σ.card + 1), ht0, ?_, ?_⟩
  · rw [div_lt_one h2]
    exact one_lt_pow₀ (by norm_num) (by omega)
  · have ht : (1 / 2 ^ (σ.card + 1) : ℚ) * 2 ^ σ.card < 1 := by
      have h : (1 / 2 ^ (σ.card + 1) : ℚ) * 2 ^ σ.card = 1 / 2 := by
        rw [pow_succ]
        field_simp
      rw [h]
      norm_num
    exact (fhat_unanimity_pos hpar hσ hleaf ht0 ht).ne'

/-- **The leaf criterion in both directions.** For coin cells: some observable that reads only
the cells of `R` has, for some weight of the coins, a nonzero Möbius coefficient at `σ`, if and
only if every cell of degree one in the forest of `σ` belongs to `R`. -/
theorem exists_fhat_ne_zero_iff {par : Fin n → Fin n} {S σ R : Finset (Fin n)}
    (hpar : ∀ c ∈ S, par c < c) (hσ : σ ⊆ S) :
    (∃ t : ℚ, ∃ g : (Fin n → Bool) → ℚ,
        (∀ ω ω' : Fin n → Bool, (∀ c ∈ R, ω c = ω' c) → g ω = g ω') ∧ fhat (coin t) par g σ ≠ 0)
      ↔ ∀ ℓ, deg par σ ℓ = 1 → ℓ ∈ R := by
  constructor
  · rintro ⟨t, g, hg, hne⟩ ℓ hdeg
    by_contra hℓ
    exact hne (fhat_eq_zero_of_leaf (coin t) par S hpar (fun _ _ => rfl) g R hg hσ hdeg hℓ)
  · intro hleaf
    obtain ⟨t, _, _, hne⟩ := exists_fhat_unanimity_ne_zero (R := R) hpar hσ hleaf
    exact ⟨t, unanimity R, unanimity_congr R, hne⟩

end Interactions
