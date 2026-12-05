import Interactions.Lineage

/-!
# Soundness of the family `H` for schemes

Sites are indexed by `Fin n ⊕ Rep`: `Sum.inl c` is the reuse site with child cell `c`,
`Sum.inr i` the replacement site `i`. A plan is a `Finset (Fin n ⊕ Rep)`.

* `value I sym obs rE P τ`: the expectation of the observable `obs` of the variables `rE` at the
  end of `P` under plan `τ`, in the random-tape semantics: every cell carries an independent
  random function from argument values to results, with the law of its kernel symbol.
* `Supported par rE P σ`: some path of `P|σ` supports `σ` (Definition 4.4).
* `InH par rE P σ`: `σ` is nonempty and supported.
* `soundness_tape`: if every reuse site of `P|σ` is valid and `σ` is not supported, then the
  Möbius coefficient of `value` at `σ` is zero, for every interpretation and every observable.

`value` is the semantics of the scheme only if no cell is drawn twice in a run (`Once`, see
`Interactions.Adequacy`). The soundness theorem of the proofs document (Theorem 5.2) is
`Interactions.soundness` in that file, which is stated for the semantics in which every executed
draw samples from its kernel.
-/

namespace Interactions

variable {n m : ℕ} {Var Val Fn Pd Sym Rep : Type} {K : Type*}

/-! ## The leaf criterion as a statement about one site -/

/-- If a cell of degree one in the forest of `σ` is not read, then some site `e` of `σ` is
redundant below `σ`: switching it on does not change the expectation of any observable carried by
`R`. This is the case analysis of `fhat_eq_zero_of_leaf`. -/
theorem exists_site_of_leaf {V : Type*} [Fintype V] [CommRing K] (law : Fin n → V → K)
    (par : Fin n → Fin n) (S : Finset (Fin n)) (hpar : ∀ c ∈ S, par c < c)
    (hlaw : ∀ c ∈ S, law c = law (par c)) (R : Finset (Fin n)) {σ : Finset (Fin n)}
    (hσ : σ ⊆ S) {ℓ : Fin n} (hdeg : deg par σ ℓ = 1) (hℓ : ℓ ∉ R) :
    ∃ e ∈ σ, ∀ ρ, ρ ⊆ σ.erase e → ∀ g : (Fin n → V) → K,
      (∀ ω ω' : Fin n → V, (∀ c ∈ R, ω c = ω' c) → g ω = g ω') →
      F law par g (insert e ρ) = F law par g ρ := by
  unfold deg at hdeg
  by_cases hmem : ℓ ∈ σ
  · rw [ite_eq_left hmem] at hdeg
    have hcard : (σ.filter (fun c => par c = ℓ)).card = 0 := by omega
    have hno : ∀ c ∈ σ, par c ≠ ℓ := by
      intro c hc hpc
      have hcf : c ∈ σ.filter (fun c => par c = ℓ) := Finset.mem_filter.mpr ⟨hc, hpc⟩
      rw [Finset.card_eq_zero.mp hcard] at hcf
      exact Finset.notMem_empty c hcf
    refine ⟨ℓ, hmem, fun ρ hρ g hg => ?_⟩
    exact F_insert_child law par g R hg ρ ℓ hℓ fun c hc =>
      hno c (Finset.mem_of_mem_erase (hρ hc))
  · rw [ite_eq_right hmem, zero_add, Finset.card_eq_one] at hdeg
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
    refine ⟨c₀, hc₀σ, fun ρ hρ g hg => ?_⟩
    refine F_insert_parent law par g R hg ρ c₀ ℓ hc₀par hlt hlaw' ?_ ?_ ?_ hℓ
    · exact fun h => Finset.notMem_erase c₀ σ (hρ h)
    · exact fun h => hmem (Finset.mem_of_mem_erase (hρ h))
    · intro c hc hpc
      exact Finset.ne_of_mem_erase (hρ hc) (huniq c (Finset.mem_of_mem_erase (hρ hc)) hpc)

/-! ## Plans -/

section Plans

variable [DecidableEq Rep]

/-- The reuse sites of a plan, as a set of child cells. -/
def mcells (τ : Finset (Fin n ⊕ Rep)) : Finset (Fin n) :=
  Finset.univ.filter fun c => Sum.inl c ∈ τ

/-- Which reuse sites copy under the plan `τ`. -/
def cpOf (τ : Finset (Fin n ⊕ Rep)) : Fin n → Bool := fun c => decide (Sum.inl c ∈ τ)

/-- Which replacement sites take their alternative under the plan `τ`. -/
def selOf (τ : Finset (Fin n ⊕ Rep)) : Rep → Bool := fun i => decide (Sum.inr i ∈ τ)

theorem mem_mcells {τ : Finset (Fin n ⊕ Rep)} {c : Fin n} : c ∈ mcells τ ↔ Sum.inl c ∈ τ := by
  simp [mcells]

theorem mcells_mono {τ σ : Finset (Fin n ⊕ Rep)} (h : τ ⊆ σ) : mcells τ ⊆ mcells σ :=
  fun _ hc => mem_mcells.mpr (h (mem_mcells.mp hc))

theorem mcells_insert_inl (τ : Finset (Fin n ⊕ Rep)) (c : Fin n) :
    mcells (insert (Sum.inl c) τ) = insert c (mcells τ) := by
  ext d
  simp [mem_mcells]

theorem mcells_insert_inr (τ : Finset (Fin n ⊕ Rep)) (i : Rep) :
    mcells (insert (Sum.inr i) τ) = mcells τ := by
  ext d
  simp [mem_mcells]

theorem selOf_insert_inl (τ : Finset (Fin n ⊕ Rep)) (c : Fin n) :
    selOf (insert (Sum.inl c) τ) = selOf τ := by
  funext i
  simp [selOf]

theorem selOf_insert_inr_of_ne (τ : Finset (Fin n ⊕ Rep)) {i j : Rep} (h : j ≠ i) :
    selOf (insert (Sum.inr i) τ) j = selOf τ j := by
  simp [selOf, h]

end Plans

/-! ## The value of a scheme under a plan -/

section Value

variable [Fintype Val] [DecidableEq Val] [CommRing K]

/-- The weight of the value `w` of one tape cell: the entries `w u` are independent, with the
weights of the kernel `k` on the arguments `u`. -/
def tapeLaw (k : (Fin m → Option Val) → Val → K) (w : (Fin m → Option Val) → Val) : K :=
  ∏ u, k u (w u)

variable [DecidableEq Var] [DecidableEq Rep]

/-- The value of the scheme `(P, obs(rE))` under the plan `τ`: the sum over all tapes of the
weight of the tape times the observable at the end of the run. `sym c` is the kernel symbol of
cell `c`. For an indicator `obs` and normalized kernels this is `Pr[P_τ ⊨ E]`. -/
def value (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym) (obs : List Val → K)
    (rE : List Var) (P : Cmd n Var Fn Pd Rep) (τ : Finset (Fin n ⊕ Rep)) : K :=
  ∑ ω : Tape n m Val, (∏ c, tapeLaw (I.kern (sym c)) (ω c))
    * obs (rE.map (run I ω (cpOf τ) (selOf τ) P I.init))

/-- The value of a function `φ` of the base run under the plan `τ`: the tape is redirected by the
reuse sites of `τ`, and the selector bits are those of `τ`. -/
def planValue (law : Fin n → ((Fin m → Option Val) → Val) → K) (par : Fin n → Fin n)
    (init : Var → Val) (φ : Tape n m Val → (Rep → Bool) → (Var → Val) → K)
    (τ : Finset (Fin n ⊕ Rep)) : K :=
  F law par (fun ω => φ ω (selOf τ) init) (mcells τ)

omit [DecidableEq Var] in
theorem planValue_zero (law : Fin n → ((Fin m → Option Val) → Val) → K) (par : Fin n → Fin n)
    (init : Var → Val) :
    planValue (Rep := Rep) law par init 0 = fun _ => 0 := by
  funext τ
  simp [planValue, F]

omit [DecidableEq Var] in
theorem planValue_add (law : Fin n → ((Fin m → Option Val) → Val) → K) (par : Fin n → Fin n)
    (init : Var → Val) (φ ψ : Tape n m Val → (Rep → Bool) → (Var → Val) → K) :
    planValue law par init (φ + ψ)
      = fun τ => planValue law par init φ τ + planValue law par init ψ τ := by
  funext τ
  simp [planValue, F, mul_add, Finset.sum_add_distrib]

omit [DecidableEq Var] in
/-- A replacement site that is not relevant does not change the value. -/
theorem planValue_insert_inr (law : Fin n → ((Fin m → Option Val) → Val) → K)
    (par : Fin n → Fin n) (init : Var → Val)
    {φ : Tape n m Val → (Rep → Bool) → (Var → Val) → K} {R : Finset (Fin n)} {Z : Finset Rep}
    {D : Finset Var} (hc : Carried R Z D φ) {i : Rep} (hi : i ∉ Z) (τ : Finset (Fin n ⊕ Rep)) :
    planValue law par init φ (insert (Sum.inr i) τ) = planValue law par init φ τ := by
  unfold planValue
  rw [mcells_insert_inr]
  unfold F
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  refine hc _ _ _ _ _ _ (fun _ _ => rfl) (fun j hj => ?_) (fun _ _ => rfl)
  exact selOf_insert_inr_of_ne τ fun e => hi (e ▸ hj)

omit [DecidableEq Var] in
/-- A reuse site that is redundant for every observable carried by `R` does not change the
value. -/
theorem planValue_insert_inl (law : Fin n → ((Fin m → Option Val) → Val) → K)
    (par : Fin n → Fin n) (init : Var → Val)
    {φ : Tape n m Val → (Rep → Bool) → (Var → Val) → K} {R : Finset (Fin n)} {Z : Finset Rep}
    {D : Finset Var} (hc : Carried R Z D φ) {e : Fin n} {ρ : Finset (Fin n)}
    (hdummy : ∀ g : Tape n m Val → K,
      (∀ ω ω' : Tape n m Val, (∀ c ∈ R, ω c = ω' c) → g ω = g ω') →
      F law par g (insert e ρ) = F law par g ρ)
    {τ : Finset (Fin n ⊕ Rep)} (hτ : mcells τ = ρ) :
    planValue law par init φ (insert (Sum.inl e) τ) = planValue law par init φ τ := by
  unfold planValue
  rw [mcells_insert_inl, selOf_insert_inl, hτ]
  exact hdummy _ fun ω ω' hω => hc ω ω' _ _ _ _ hω (fun _ _ => rfl) (fun _ _ => rfl)

/-! ## Support and the family `H` -/

/-- A path with slice draws `R` and relevant replacement sites `Z` supports `σ`: every
replacement site of `σ` is relevant, and every leaf of the forest of the reuse sites of `σ` is a
slice draw. -/
def Supports (par : Fin n → Fin n) (σ : Finset (Fin n ⊕ Rep)) (R : Finset (Fin n))
    (Z : Finset Rep) : Prop :=
  (∀ i, Sum.inr i ∈ σ → i ∈ Z) ∧ ∀ ℓ, deg par (mcells σ) ℓ = 1 → ℓ ∈ R

/-- Some path of `P|σ` supports `σ`. The observable reads the variables `rE`. -/
def Supported (par : Fin n → Fin n) (rE : List Var) (P : Cmd n Var Fn Pd Rep)
    (σ : Finset (Fin n ⊕ Rep)) : Prop :=
  ∃ R Z D', Back (restrict σ P) rE.toFinset R Z D' ∧ Supports par σ R Z

/-- The family `H`. -/
def InH (par : Fin n → Fin n) (rE : List Var) (P : Cmd n Var Fn Pd Rep)
    (σ : Finset (Fin n ⊕ Rep)) : Prop :=
  σ.Nonempty ∧ Supported par rE P σ

/-! ## Soundness -/

/-- The Möbius coefficient of a sum of path terms vanishes when no path supports `σ`. -/
theorem mobius_planValue_eq_zero (law : Fin n → ((Fin m → Option Val) → Val) → K)
    (par : Fin n → Fin n) (init : Var → Val) (σ : Finset (Fin n ⊕ Rep))
    (hpar : ∀ c ∈ mcells σ, par c < c) (hlaw : ∀ c ∈ mcells σ, law c = law (par c))
    (Q : Cmd n Var Fn Pd Rep) (D : Finset Var)
    (hH : ¬∃ R Z D', Back Q D R Z D' ∧ Supports par σ R Z)
    {φ : Tape n m Val → (Rep → Bool) → (Var → Val) → K} (hφ : SumOf (Term Q D ∅ ∅) φ) :
    mobius (planValue law par init φ) σ = 0 := by
  induction hφ with
  | zero => rw [planValue_zero]; exact mobius_zero σ
  | @add x y _ _ ih₁ ih₂ => rw [planValue_add, mobius_add, ih₁, ih₂, add_zero]
  | @of φ hterm =>
    obtain ⟨R, Z, D', hb, hc⟩ := hterm
    have hc' : Carried R Z D' φ :=
      hc.mono (Finset.empty_union R).subset (Finset.empty_union Z).subset (subset_refl _)
    by_cases hZ : ∀ i, Sum.inr i ∈ σ → i ∈ Z
    · have hL : ¬∀ ℓ, deg par (mcells σ) ℓ = 1 → ℓ ∈ R := fun hL => hH ⟨R, Z, D', hb, hZ, hL⟩
      push Not at hL
      obtain ⟨ℓ, hdeg, hℓ⟩ := hL
      obtain ⟨e, he, hdummy⟩ :=
        exists_site_of_leaf law par (mcells σ) hpar hlaw R (subset_refl _) hdeg hℓ
      refine mobius_eq_zero_of_insert_eq _ (mem_mcells.mp he) fun τ hτ => ?_
      refine planValue_insert_inl law par init hc' (hdummy (mcells τ) ?_) rfl
      intro c hc
      have hcτ := hτ (mem_mcells.mp hc)
      exact Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hcτ).1 (congrArg Sum.inl h),
          mem_mcells.mpr (Finset.mem_of_mem_erase hcτ)⟩
    · push Not at hZ
      obtain ⟨i, hi, hiZ⟩ := hZ
      exact mobius_eq_zero_of_insert_eq _ hi fun τ _ =>
        planValue_insert_inr law par init hc' hiZ τ

/-- The value under a plan `τ` is the value of the base run on the tape redirected by the reuse
sites of the plan (tape lemma). `Q` is any command that runs as `P` under `τ` and whose reuse
sites are valid. -/
theorem value_eq_planValue_of_run (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym)
    (par : Fin n → Fin n) (obs : List Val → K) (rE : List Var) (P Q : Cmd n Var Fn Pd Rep)
    (S : Finset (Fin n)) (hpar : ∀ c ∈ S, par c < c)
    (hval : Valid par S Q (fun _ _ _ => False)) {τ : Finset (Fin n ⊕ Rep)}
    (hτ : mcells τ ⊆ S)
    (hrun : ∀ ω : Tape n m Val, run I ω (cpOf τ) (selOf τ) P I.init
      = run I ω (cpOf τ) (selOf τ) Q I.init) :
    value I sym obs rE P τ
      = planValue (fun d => tapeLaw (I.kern (sym d))) par I.init
          (fun ω s st => obs (rE.map (run I ω (fun _ => false) s Q st))) τ := by
  unfold value planValue F
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hcp : cpOf τ = fun d => decide (d ∈ mcells τ) := by
    funext d
    simp [cpOf, mem_mcells]
  have h₂ := (run_eq_run_root I par S hpar (mcells τ) hτ ω (selOf τ)
    Q (fun _ _ _ => False) I.init hval (fun _ _ _ h => h.elim)).1
  rw [hrun ω, hcp, h₂]

/-- The value under a plan inside `σ` is the value of the base run of `P|σ` on the tape
redirected by the reuse sites of the plan. -/
theorem value_eq_planValue (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym)
    (par : Fin n → Fin n) (obs : List Val → K) (rE : List Var) (P : Cmd n Var Fn Pd Rep)
    (σ : Finset (Fin n ⊕ Rep)) (hpar : ∀ c ∈ mcells σ, par c < c)
    (hval : Valid par (mcells σ) (restrict σ P) (fun _ _ _ => False))
    {τ : Finset (Fin n ⊕ Rep)} (hτ : τ ⊆ σ) :
    value I sym obs rE P τ
      = planValue (fun d => tapeLaw (I.kern (sym d))) par I.init
          (fun ω s st => obs (rE.map (run I ω (fun _ => false) s (restrict σ P) st))) τ :=
  value_eq_planValue_of_run I sym par obs rE P (restrict σ P) (mcells σ) hpar hval
    (mcells_mono hτ) fun ω =>
      run_restrict I ω σ (cpOf τ) (selOf τ) (fun c hc => hτ (by simpa [cpOf] using hc))
        (fun i hi => hτ (by simpa [selOf] using hi)) P I.init

/-- **Soundness for the tape value.** Let `σ` be a set of sites of the scheme `(P, obs(rE))`.
Suppose that the root of every reuse site of `σ` has a smaller cell index and the same kernel
symbol, and that every reuse site of `P|σ` is valid. If no path of `P|σ` supports `σ`, then the
Möbius coefficient of the tape value at `σ` is zero, for every interpretation and every
observable. No hypothesis makes the cells of distinct draws distinct, so this is a statement
about `value`; `Interactions.soundness` is the statement about the scheme. -/
theorem soundness_tape (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym) (par : Fin n → Fin n)
    (obs : List Val → K) (rE : List Var) (P : Cmd n Var Fn Pd Rep) (σ : Finset (Fin n ⊕ Rep))
    (hpar : ∀ c, Sum.inl c ∈ σ → par c < c)
    (hsym : ∀ c, Sum.inl c ∈ σ → sym (par c) = sym c)
    (hval : Valid par (mcells σ) (restrict σ P) (fun _ _ _ => False))
    (hH : ¬Supported par rE P σ) :
    mobius (value I sym obs rE P) σ = 0 := by
  have hpar' : ∀ c ∈ mcells σ, par c < c := fun c hc => hpar c (mem_mcells.mp hc)
  have hlaw : ∀ c ∈ mcells σ,
      (fun d => tapeLaw (I.kern (sym d))) c = (fun d => tapeLaw (I.kern (sym d))) (par c) := by
    intro c hc
    show tapeLaw (I.kern (sym c)) = tapeLaw (I.kern (sym (par c)))
    rw [hsym c (mem_mcells.mp hc)]
  have hstep : ∀ τ, τ ⊆ σ → value I sym obs rE P τ
      = planValue (fun d => tapeLaw (I.kern (sym d))) par I.init
          (fun ω s st => obs (rE.map (run I ω (fun _ => false) s (restrict σ P) st))) τ :=
    fun τ hτ => value_eq_planValue I sym par obs rE P σ hpar' hval hτ
  rw [mobius_congr hstep]
  refine mobius_planValue_eq_zero _ par I.init σ hpar' hlaw (restrict σ P) rE.toFinset hH ?_
  refine decompose I (restrict σ P) rE.toFinset ∅ ∅ (fun _ _ st => obs (rE.map st)) ?_
  intro ω ω' s s' st st' _ _ hst
  show obs (rE.map st) = obs (rE.map st')
  rw [List.map_congr_left fun v hv => hst v (List.mem_toFinset.mpr hv)]


end Value

end Interactions
