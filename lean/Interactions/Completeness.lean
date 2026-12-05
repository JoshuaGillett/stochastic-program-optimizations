import Interactions.Realize
import Interactions.Adequacy

/-!
# Completeness of the family `H` for schemes of the class `𝒞`

Theorem 6.6 of the proofs document, existence statement. Let no cell be drawn twice in `P`
(`Once`). Let `P|σ`, with its reuse sites kept in the text (`restrictR σ P`), satisfy the symbol
discipline `Lin` and let its reuse sites be valid under the same-sequence rule (`ValidS`). If
some path of `P|σ` supports `σ`, then there are an interpretation with probability kernels and an
event such that the interaction of `σ` is not zero.

Steps.
* `Back.exists_path`: a derivation of the backward lineage is a path.
* `sum_tape_eq_sum_bits`: under the witness kernels the tape is the image of independent coins.
* `value_union`: the value of a witness interpretation under a plan is a coin average of the
  indicator that the witness run ends with the reference values (tape lemma and `run_eq_wrun`).
* `mobius_value_union`: its alternating sum over the switches of the path (`mobius_wrun`).
* `completeness_tape`: the alternating sum over reuse sites is the coefficient of the unanimity
  observable in the merge model, which is positive for small weight (`fhat_unanimity_pos`);
  hence some member of the family of witness interpretations has a nonzero interaction of the
  tape value.
* `completeness`: the same for the semantics in which every executed draw samples from its
  kernel, for a scheme with `Once P`. This is the statement of the proofs document.
* `supported_iff_exists`: the exact characterization (Corollary 6.7).
-/

namespace Interactions

variable {n m : ℕ} {Var Fn Pd Sym Rep : Type}

/-! ## A derivation of the backward lineage is a path -/

section BackPath

variable [DecidableEq Var] [DecidableEq Pd] [DecidableEq Rep]

theorem Back.exists_path {c : Cmd n Var Fn Pd Rep} {D : Finset Var} {R : Finset (Fin n)}
    {Z : Finset Rep} {D' : Finset Var} (h : Back c D R Z D') :
    ∃ π : Pth, dem c π D = D' ∧ slice c π D = R ∧
      ∀ i ∈ Z, (rS i : Sw n Pd Rep) ∈ sw c π D := by
  induction h with
  | skip D => exact ⟨.leaf, rfl, rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | assign_hit hx =>
    exact ⟨.leaf, by simp [dem, hx], rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | assign_miss hx =>
    exact ⟨.leaf, by simp [dem, hx], rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | draw_hit hx =>
    exact ⟨.leaf, by simp [dem, hx], by simp [slice, hx],
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | draw_miss hx =>
    exact ⟨.leaf, by simp [dem, hx], by simp [slice, hx],
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | msite_hit hy =>
    exact ⟨.leaf, by simp [dem, hy], by simp [slice, hy],
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | msite_miss hy =>
    exact ⟨.leaf, by simp [dem, hy], by simp [slice, hy],
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | seq h₂ h₁ ih₂ ih₁ =>
    obtain ⟨π₂, d₂, s₂, z₂⟩ := ih₂
    obtain ⟨π₁, d₁, s₁, z₁⟩ := ih₁
    refine ⟨.seq π₁ π₂, ?_, ?_, ?_⟩
    · simp only [dem, Pth.fst, Pth.snd]
      rw [d₂, d₁]
    · simp only [slice, Pth.fst, Pth.snd]
      rw [d₂, s₁, s₂]
    · intro i hi
      simp only [sw, Pth.fst, Pth.snd, Finset.mem_union]
      rcases Finset.mem_union.mp hi with hi | hi
      · left; rw [d₂]; exact z₁ i hi
      · right; exact z₂ i hi
  | ite_skip hd =>
    exact ⟨.leaf, by simp [dem, hd], by simp [slice, hd],
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | ite_true hd h₁ ih =>
    obtain ⟨π₁, d₁, s₁, z₁⟩ := ih
    refine ⟨.pick true π₁, ?_, ?_, ?_⟩
    · simp only [dem, hd, Pth.side, Pth.on, ↓reduceIte]
      rw [d₁]
    · simp only [slice, hd, Pth.side, Pth.on, ↓reduceIte]
      exact s₁
    · intro i hi
      simp only [sw, hd, Pth.side, Pth.on, ↓reduceIte]
      exact Finset.mem_insert_of_mem (z₁ i hi)
  | ite_false hd h₂ ih =>
    obtain ⟨π₂, d₂, s₂, z₂⟩ := ih
    refine ⟨.pick false π₂, ?_, ?_, ?_⟩
    · simp only [dem, hd, Pth.side, Pth.on, Bool.false_eq_true, ↓reduceIte]
      rw [d₂]
    · simp only [slice, hd, Pth.side, Pth.on, Bool.false_eq_true, ↓reduceIte]
      exact s₂
    · intro i hi
      simp only [sw, hd, Pth.side, Pth.on, Bool.false_eq_true, ↓reduceIte]
      exact Finset.mem_insert_of_mem (z₂ i hi)
  | rsite_skip hd =>
    exact ⟨.leaf, by simp [dem, hd], by simp [slice, hd],
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | rsite_base hd h₁ ih =>
    obtain ⟨π₁, d₁, s₁, z₁⟩ := ih
    refine ⟨.pick false π₁, ?_, ?_, ?_⟩
    · simp only [dem, hd, Pth.side, Pth.on, Bool.false_eq_true, ↓reduceIte]
      exact d₁
    · simp only [slice, hd, Pth.side, Pth.on, Bool.false_eq_true, ↓reduceIte]
      exact s₁
    · intro j hj
      simp only [sw, hd, Pth.side, Pth.on, Bool.false_eq_true, ↓reduceIte]
      rcases Finset.mem_insert.mp hj with hj | hj
      · rw [hj]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (z₁ j hj)
  | rsite_alt hd h₂ ih =>
    obtain ⟨π₂, d₂, s₂, z₂⟩ := ih
    refine ⟨.pick true π₂, ?_, ?_, ?_⟩
    · simp only [dem, hd, Pth.side, Pth.on, ↓reduceIte]
      exact d₂
    · simp only [slice, hd, Pth.side, Pth.on, ↓reduceIte]
      exact s₂
    · intro j hj
      simp only [sw, hd, Pth.side, Pth.on, ↓reduceIte]
      rcases Finset.mem_insert.mp hj with hj | hj
      · rw [hj]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (z₂ j hj)

end BackPath

/-! ## Sites of `P|σ` -/

section Restrict

variable [DecidableEq Rep]

theorem rsIdx_restrict (σ : Finset (Fin n ⊕ Rep)) (P : Cmd n Var Fn Pd Rep) :
    ∀ i ∈ rsIdx (restrict σ P), Sum.inr i ∈ σ := by
  induction P with
  | skip => intro i hi; simp [restrict, rsIdx] at hi
  | assign x e r => intro i hi; simp [restrict, rsIdx] at hi
  | draw c x a => intro i hi; simp [restrict, rsIdx] at hi
  | msite c y x a =>
    intro i hi
    by_cases h : Sum.inl c ∈ σ <;> simp [restrict, h, rsIdx] at hi
  | seq c₁ c₂ ih₁ ih₂ =>
    intro i hi
    simp only [restrict, rsIdx, Finset.mem_union] at hi
    exact hi.elim (ih₁ i) (ih₂ i)
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro i hi
    simp only [restrict, rsIdx, Finset.mem_union] at hi
    exact hi.elim (ih₁ i) (ih₂ i)
  | rsite j c c' ih ih' =>
    intro i hi
    by_cases h : Sum.inr j ∈ σ
    · simp only [restrict, h, ↓reduceIte, rsIdx, Finset.mem_insert, Finset.mem_union] at hi
      rcases hi with hi | hi | hi
      · rw [hi]; exact h
      · exact ih i hi
      · exact ih' i hi
    · simp only [restrict, h, ↓reduceIte] at hi
      exact ih i hi

theorem siteCells_restrict (σ : Finset (Fin n ⊕ Rep)) (P : Cmd n Var Fn Pd Rep) :
    ∀ d ∈ siteCells (restrict σ P), Sum.inl d ∈ σ := by
  induction P with
  | skip => intro d hd; simp [restrict, siteCells] at hd
  | assign x e r => intro d hd; simp [restrict, siteCells] at hd
  | draw c x a => intro d hd; simp [restrict, siteCells] at hd
  | msite c y x a =>
    intro d hd
    by_cases h : Sum.inl c ∈ σ
    · simp only [restrict, h, ↓reduceIte, siteCells, Finset.mem_singleton] at hd
      rw [hd]; exact h
    · simp [restrict, h, siteCells] at hd
  | seq c₁ c₂ ih₁ ih₂ =>
    intro d hd
    simp only [restrict, siteCells, Finset.mem_union] at hd
    exact hd.elim (ih₁ d) (ih₂ d)
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro d hd
    simp only [restrict, siteCells, Finset.mem_union] at hd
    exact hd.elim (ih₁ d) (ih₂ d)
  | rsite j c c' ih ih' =>
    intro d hd
    by_cases h : Sum.inr j ∈ σ
    · simp only [restrict, h, ↓reduceIte, siteCells, Finset.mem_union] at hd
      exact hd.elim (ih d) (ih' d)
    · simp only [restrict, h, ↓reduceIte] at hd
      exact ih d hd

theorem rsIdx_restrictR (σ : Finset (Fin n ⊕ Rep)) (P : Cmd n Var Fn Pd Rep) :
    ∀ i ∈ rsIdx (restrictR σ P), Sum.inr i ∈ σ := by
  induction P with
  | skip => intro i hi; simp [restrictR, rsIdx] at hi
  | assign x e r => intro i hi; simp [restrictR, rsIdx] at hi
  | draw c x a => intro i hi; simp [restrictR, rsIdx] at hi
  | msite c y x a => intro i hi; simp [restrictR, rsIdx] at hi
  | seq c₁ c₂ ih₁ ih₂ =>
    intro i hi
    simp only [restrictR, rsIdx, Finset.mem_union] at hi
    exact hi.elim (ih₁ i) (ih₂ i)
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro i hi
    simp only [restrictR, rsIdx, Finset.mem_union] at hi
    exact hi.elim (ih₁ i) (ih₂ i)
  | rsite j c c' ih ih' =>
    intro i hi
    by_cases h : Sum.inr j ∈ σ
    · simp only [restrictR, h, ↓reduceIte, rsIdx, Finset.mem_insert, Finset.mem_union] at hi
      rcases hi with hi | hi | hi
      · rw [hi]; exact h
      · exact ih i hi
      · exact ih' i hi
    · simp only [restrictR, h, ↓reduceIte] at hi
      exact ih i hi

/-- The backward lineage does not distinguish the two forms of `P|σ`: a reuse site that is kept
in the text is traversed as its base draw. -/
theorem Back.restrictR [DecidableEq Var] (σ : Finset (Fin n ⊕ Rep)) (P : Cmd n Var Fn Pd Rep) :
    ∀ {D : Finset Var} {R : Finset (Fin n)} {Z : Finset Rep} {D' : Finset Var},
      Back (restrict σ P) D R Z D' → Back (Interactions.restrictR σ P) D R Z D' := by
  induction P with
  | skip => intro D R Z D' h; exact h
  | assign x e r => intro D R Z D' h; exact h
  | draw c x a => intro D R Z D' h; exact h
  | msite c y x a =>
    intro D R Z D' h
    by_cases hc : Sum.inl c ∈ σ
    · simpa [restrict, Interactions.restrictR, hc] using h
    · have h' : Back (Cmd.draw (Fn := Fn) (Pd := Pd) (Rep := Rep) c y a) D R Z D' := by
        simpa [restrict, hc] using h
      show Back (Cmd.msite c y x a) D R Z D'
      cases h' with
      | draw_hit hy => exact Back.msite_hit hy
      | draw_miss hy => exact Back.msite_miss hy
  | seq c₁ c₂ ih₁ ih₂ =>
    intro D R Z D' h
    have h' : Back (Cmd.seq (restrict σ c₁) (restrict σ c₂)) D R Z D' := h
    cases h' with
    | seq h₂ h₁ => exact Back.seq (ih₂ h₂) (ih₁ h₁)
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro D R Z D' h
    have h' : Back (Cmd.ite p r (restrict σ c₁) (restrict σ c₂)) D R Z D' := h
    show Back (Cmd.ite p r (Interactions.restrictR σ c₁) (Interactions.restrictR σ c₂)) D R Z D'
    cases h' with
    | ite_skip hd =>
      rw [writes_restrict, writes_restrict] at hd
      exact Back.ite_skip hd
    | ite_true hd h₁ =>
      rw [writes_restrict, writes_restrict] at hd
      exact Back.ite_true hd (ih₁ h₁)
    | ite_false hd h₂ =>
      rw [writes_restrict, writes_restrict] at hd
      exact Back.ite_false hd (ih₂ h₂)
  | rsite i c c' ih ih' =>
    intro D R Z D' h
    by_cases hi : Sum.inr i ∈ σ
    · have h' : Back (Cmd.rsite i (restrict σ c) (restrict σ c')) D R Z D' := by
        simpa [restrict, hi] using h
      have hgoal : Interactions.restrictR σ (Cmd.rsite i c c')
          = Cmd.rsite i (Interactions.restrictR σ c) (Interactions.restrictR σ c') := by
        simp [Interactions.restrictR, hi]
      rw [hgoal]
      cases h' with
      | rsite_skip hd =>
        rw [writes_restrict, writes_restrict] at hd
        exact Back.rsite_skip hd
      | rsite_base hd h₁ =>
        rw [writes_restrict, writes_restrict] at hd
        exact Back.rsite_base hd (ih h₁)
      | rsite_alt hd h₂ =>
        rw [writes_restrict, writes_restrict] at hd
        exact Back.rsite_alt hd (ih' h₂)
    · have h' : Back (restrict σ c) D R Z D' := by simpa [restrict, hi] using h
      have hgoal : Interactions.restrictR σ (Cmd.rsite i c c') = Interactions.restrictR σ c := by
        simp [Interactions.restrictR, hi]
      rw [hgoal]
      exact ih h'

variable [DecidableEq Pd]

/-- No reuse-site switch is a switch of a command. -/
theorem mS_notMem_swAll (c : Cmd n Var Fn Pd Rep) (d : Fin n) :
    (mS d : Sw n Pd Rep) ∉ swAll c := by
  induction c with
  | skip => simp [swAll]
  | assign x e r => simp [swAll]
  | draw c x a => simp [swAll]
  | msite c y x a => simp [swAll]
  | seq c₁ c₂ ih₁ ih₂ => simp [swAll, ih₁, ih₂]
  | ite p r c₁ c₂ ih₁ ih₂ => simp [swAll, ih₁, ih₂]
  | rsite i c c' ih ih' => simp [swAll, ih, ih']

/-- A replacement-site switch of a command is the switch of one of its site indices. -/
theorem mem_rsIdx_of_rS_mem_swAll (c : Cmd n Var Fn Pd Rep) :
    ∀ i, (rS i : Sw n Pd Rep) ∈ swAll c → i ∈ rsIdx c := by
  induction c with
  | skip => intro i hi; simp [swAll] at hi
  | assign x e r => intro i hi; simp [swAll] at hi
  | draw c x a => intro i hi; simp [swAll] at hi
  | msite c y x a => intro i hi; simp [swAll] at hi
  | seq c₁ c₂ ih₁ ih₂ =>
    intro i hi
    simp only [swAll, Finset.mem_union] at hi
    simp only [rsIdx, Finset.mem_union]
    exact hi.imp (ih₁ i) (ih₂ i)
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro i hi
    simp only [swAll, Finset.mem_insert, Finset.mem_union, reduceCtorEq, false_or] at hi
    simp only [rsIdx, Finset.mem_union]
    exact hi.imp (ih₁ i) (ih₂ i)
  | rsite j c c' ih ih' =>
    intro i hi
    simp only [swAll, Finset.mem_insert, Finset.mem_union] at hi
    simp only [rsIdx, Finset.mem_insert, Finset.mem_union]
    rcases hi with hi | hi | hi
    · left
      exact Sum.inr_injective (Sum.inr_injective hi)
    · right; left; exact ih i hi
    · right; right; exact ih' i hi

end Restrict

/-! ## The tape under the witness kernels is the image of independent coins -/

section Push

/-- A product law whose factors are images of laws on `B`. -/
theorem sum_prod_pushforward {ι W B : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    [DecidableEq W] [Fintype B] (L : ι → W → ℚ) (M : ι → B → ℚ) (φ : ι → B → W)
    (hL : ∀ c w, L c w = ∑ β, M c β * (if w = φ c β then 1 else 0)) (Ψ : (ι → W) → ℚ) :
    ∑ ω : ι → W, (∏ c, L c (ω c)) * Ψ ω
      = ∑ b : ι → B, (∏ c, M c (b c)) * Ψ (fun c => φ c (b c)) := by
  have h1 : ∀ ω : ι → W, ∏ c, L c (ω c)
      = ∑ b : ι → B, (∏ c, M c (b c)) * (if ω = fun c => φ c (b c) then 1 else 0) := by
    intro ω
    simp_rw [hL]
    rw [Fintype.prod_sum (fun c β => M c β * (if ω c = φ c β then 1 else 0))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.prod_mul_distrib, Fintype.prod_boole]
    congr 1
    exact if_congr funext_iff.symm rfl rfl
  calc ∑ ω : ι → W, (∏ c, L c (ω c)) * Ψ ω
      = ∑ ω : ι → W, ∑ b : ι → B,
          (∏ c, M c (b c)) * (if ω = fun c => φ c (b c) then 1 else 0) * Ψ ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [h1 ω, Finset.sum_mul]
    _ = ∑ b : ι → B, ∑ ω : ι → W,
          (∏ c, M c (b c)) * (if ω = fun c => φ c (b c) then 1 else 0) * Ψ ω :=
        Finset.sum_comm
    _ = ∑ b : ι → B, (∏ c, M c (b c)) * Ψ (fun c => φ c (b c)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single (fun c => φ c (b c))]
        · simp
        · intro ω _ hne
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ _) h

variable [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep]
  [Fintype Fn] [Fintype Pd] [Fintype Sym]

/-- The law of one cell of the tape is the image of a coin. -/
theorem tapeLaw_mkI (info : Symb Fn Pd Sym → Info Fn Pd Sym) (T : Finset (Sw n Pd Rep)) (t : ℚ)
    (f : Sym) (w : (Fin m → Option (WVal Fn Pd Sym)) → WVal Fn Pd Sym) :
    tapeLaw ((mkI (Var := Var) m info T t).kern f) w
      = ∑ β : Bool, (if β = true then t else 1 - t)
          * (if w = cellTape m info f β then 1 else 0) := by
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  unfold tapeLaw
  cases hk : liveKey m info f with
  | none =>
    have hct : ∀ β, cellTape m info f β = fun _ => vBad := fun β => by
      funext u
      simp [cellTape, hk]
    have hkern : ∀ u, (mkI (Var := Var) m info T t).kern f u (w u)
        = if w u = vBad then 1 else 0 := fun u => by
      simp [mkI, hk]
    simp_rw [hkern]
    rw [Fintype.prod_boole, hct, hct]
    have e : (∀ u, w u = vBad) ↔ w = fun _ => vBad := funext_iff.symm
    by_cases h : w = fun _ => vBad
    · rw [ite_eq_left (e.mpr h), ite_eq_left h]; ring
    · rw [ite_eq_right (fun h' => h (e.mp h')), ite_eq_right h]; ring
  | some u₀ =>
    have hkern : ∀ u, (mkI (Var := Var) m info T t).kern f u (w u)
        = if u = u₀ then (if w u = vGood (kS f) then t else if w u = vBad then 1 - t else 0)
          else (if w u = vBad then 1 else 0) := by
      intro u
      by_cases hu : u = u₀
      · simp [mkI, hk, hu]
      · have hne : ¬(u₀ = u) := fun h => hu h.symm
        simp [mkI, hk, hu, hne]
    have hct₁ : cellTape m info f true = fun u => if u = u₀ then vGood (kS f) else vBad := by
      funext u
      simp [cellTape, hk, eq_comm]
    have hct₀ : cellTape m info f false = fun _ => vBad := by
      funext u
      simp [cellTape]
    rw [hct₁, hct₀]
    by_cases hall : ∀ u, u ≠ u₀ → w u = vBad
    · have hprod : ∏ u, (mkI (Var := Var) m info T t).kern f u (w u)
          = if w u₀ = vGood (kS f) then t else if w u₀ = vBad then 1 - t else 0 := by
        rw [Finset.prod_eq_single u₀
          (fun u _ hu => by rw [hkern u, ite_eq_right hu, ite_eq_left (hall u hu)])
          (fun h => absurd (Finset.mem_univ _) h), hkern u₀, ite_eq_left rfl]
      have e₁ : (w = fun u => if u = u₀ then vGood (kS f) else vBad) ↔ w u₀ = vGood (kS f) := by
        constructor
        · intro h
          rw [h]
          simp
        · intro h
          funext u
          by_cases hu : u = u₀
          · rw [hu, h]; simp
          · rw [hall u hu]; simp [hu]
      have e₀ : (w = fun _ => vBad) ↔ w u₀ = vBad := by
        constructor
        · intro h
          rw [h]
        · intro h
          funext u
          by_cases hu : u = u₀
          · rw [hu, h]
          · exact hall u hu
      rw [hprod]
      by_cases h1 : w u₀ = vGood (kS f)
      · have h0 : ¬w u₀ = vBad := by rw [h1]; simp
        rw [ite_eq_left h1, ite_eq_left (e₁.mpr h1), ite_eq_right (fun h => h0 (e₀.mp h))]
        ring
      · by_cases h0 : w u₀ = vBad
        · rw [ite_eq_right h1, ite_eq_left h0, ite_eq_right (fun h => h1 (e₁.mp h)),
            ite_eq_left (e₀.mpr h0)]
          ring
        · rw [ite_eq_right h1, ite_eq_right h0, ite_eq_right (fun h => h1 (e₁.mp h)),
            ite_eq_right (fun h => h0 (e₀.mp h))]
          ring
    · push Not at hall
      obtain ⟨u₁, hu₁, hw₁⟩ := hall
      have hprod : ∏ u, (mkI (Var := Var) m info T t).kern f u (w u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u₁)
          (by rw [hkern u₁, ite_eq_right hu₁, ite_eq_right hw₁])
      have n₁ : ¬w = fun u => if u = u₀ then vGood (kS f) else vBad := fun h =>
        hw₁ (by rw [h]; simp [hu₁])
      have n₀ : ¬w = fun _ => vBad := fun h => hw₁ (by rw [h])
      rw [hprod, ite_eq_right n₁, ite_eq_right n₀]
      ring

/-- Averages over tapes under the witness kernels are averages over independent coins. -/
theorem sum_tape_eq_sum_bits (info : Symb Fn Pd Sym → Info Fn Pd Sym) (sym : Fin n → Sym)
    (T : Finset (Sw n Pd Rep)) (t : ℚ) (Ψ : Tape n m (WVal Fn Pd Sym) → ℚ) :
    ∑ ω : Tape n m (WVal Fn Pd Sym),
        (∏ c, tapeLaw ((mkI (Var := Var) m info T t).kern (sym c)) (ω c)) * Ψ ω
      = ∑ b : Fin n → Bool, (∏ c, coin t c (b c)) * Ψ (tapeOf m info sym b) :=
  sum_prod_pushforward (fun c => tapeLaw ((mkI (Var := Var) m info T t).kern (sym c)))
    (coin t) (fun c β => cellTape m info (sym c) β)
    (fun c w => tapeLaw_mkI info T t (sym c) w) Ψ

omit [Fintype Fn] [Fintype Pd] [Fintype Sym] in
/-- The witness kernels are probability kernels. -/
theorem mkI_kern_nonneg (info : Symb Fn Pd Sym → Info Fn Pd Sym) (T : Finset (Sw n Pd Rep))
    {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f : Sym) (u : Fin m → Option (WVal Fn Pd Sym))
    (v : WVal Fn Pd Sym) : 0 ≤ (mkI (Var := Var) m info T t).kern f u v := by
  simp only [mkI]
  split_ifs <;> linarith

theorem mkI_kern_sum (info : Symb Fn Pd Sym → Info Fn Pd Sym) (T : Finset (Sw n Pd Rep))
    (t : ℚ) (f : Sym) (u : Fin m → Option (WVal Fn Pd Sym)) :
    ∑ v, (mkI (Var := Var) m info T t).kern f u v = 1 := by
  simp only [mkI]
  split
  · have hsplit : ∀ v : WVal Fn Pd Sym,
        (if v = vGood (kS f) then t else if v = vBad then 1 - t else 0)
          = (if v = vGood (kS f) then t else 0) + (if v = vBad then 1 - t else 0) := by
      intro v
      by_cases h1 : v = vGood (kS f)
      · have h0 : ¬v = vBad := by rw [h1]; simp
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h0, add_zero]
      · rw [ite_eq_right h1, ite_eq_right h1, zero_add]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  · rw [Finset.sum_ite_eq']
    simp

end Push

/-! ## The witness family -/

section Complete

variable [DecidableEq Var] [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep]

/-- The initial state of the witness interpretations: nothing is written. -/
def initW : Var → WVal Fn Pd Sym := fun _ => vStart

/-- The table of the path `π` through `Q`, observed at `rE`. -/
def wInfo (sym : Fin n → Sym) (Q : Cmd n Var Fn Pd Rep) (π : Pth) (rE : List Var) :
    Symb Fn Pd Sym → Info Fn Pd Sym :=
  look sym Q π initW rE.toFinset

/-- The witness event: the observed variables hold their reference values. -/
def wEvent (sym : Fin n → Sym) (Q : Cmd n Var Fn Pd Rep) (π : Pth) (rE : List Var) :
    List (WVal Fn Pd Sym) → Bool :=
  fun l => decide (l = rE.map (ref sym Q π initW))

/-- The indicator of the witness event. -/
def wObs (sym : Fin n → Sym) (Q : Cmd n Var Fn Pd Rep) (π : Pth) (rE : List Var) :
    List (WVal Fn Pd Sym) → ℚ :=
  fun l => if wEvent sym Q π rE l = true then 1 else 0

omit [DecidableEq Rep] in
theorem wObs_map (sym : Fin n → Sym) (Q : Cmd n Var Fn Pd Rep) (π : Pth) (rE : List Var)
    (st : Var → WVal Fn Pd Sym) :
    wObs sym Q π rE (rE.map st) = ind rE.toFinset (ref sym Q π initW) st := by
  rw [ind_toFinset]
  simp [wObs, wEvent]

omit [DecidableEq Var] [DecidableEq Rep] in
theorem ind_self (D : Finset Var) (st : Var → WVal Fn Pd Sym) : ind D st st = 1 := by
  unfold ind
  rw [ite_eq_left fun _ _ => rfl]

omit [DecidableEq Var] [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
/-- A reuse site and its root carry the same symbol, hence so does the root of every cell. -/
theorem sym_root {sym : Fin n → Sym} {par : Fin n → Fin n} {ρ S : Finset (Fin n)} (hρ : ρ ⊆ S)
    (hpar : ∀ c ∈ S, par c < c) (hsym : ∀ c ∈ S, sym (par c) = sym c) :
    ∀ c, sym (root par ρ c) = sym c := by
  refine cell_induction fun c ih => ?_
  by_cases hc : c ∈ ρ
  · rw [root_of_mem hc (hpar c (hρ hc)), ih (par c) (hpar c (hρ hc)), hsym c (hρ hc)]
  · rw [root_of_notMem hc]

omit [DecidableEq Var] [DecidableEq Rep] in
/-- Redirecting the tape of a bit vector is the tape of the redirected bit vector. -/
theorem tapeOf_root (info : Symb Fn Pd Sym → Info Fn Pd Sym) {sym : Fin n → Sym}
    {par : Fin n → Fin n} {ρ S : Finset (Fin n)} (hρ : ρ ⊆ S) (hpar : ∀ c ∈ S, par c < c)
    (hsym : ∀ c ∈ S, sym (par c) = sym c) (b : Fin n → Bool) :
    (fun c => tapeOf m info sym b (root par ρ c))
      = tapeOf m info sym (fun c => b (root par ρ c)) := by
  funext c
  simp only [tapeOf]
  rw [sym_root hρ hpar hsym c]

omit [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
theorem sgn_cases (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (D : Finset Var), sgn c π D = 1 ∨ sgn c π D = -1 := by
  induction c with
  | skip => intro π D; exact Or.inl rfl
  | assign x e r => intro π D; exact Or.inl rfl
  | draw c x a => intro π D; exact Or.inl rfl
  | msite c y x a => intro π D; exact Or.inl rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π D
    simp only [sgn]
    rcases ih₁ π.fst (dem c₂ π.snd D) with h₁ | h₁ <;> rcases ih₂ π.snd D with h₂ | h₂ <;>
      rw [h₁, h₂] <;> simp
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π D
    simp only [sgn]
    split
    · exact Or.inl rfl
    · split
      · exact ih₁ _ _
      · exact ih₂ _ _
  | rsite i c c' ih ih' =>
    intro π D
    simp only [sgn]
    split
    · exact Or.inl rfl
    · split
      · exact ih' _ _
      · rcases ih π.on D with h | h <;> rw [h] <;> simp

omit [DecidableEq Var] in
/-- The witness interpretation depends on the switches only through the tests. -/
theorem mkI_congr (info : Symb Fn Pd Sym → Info Fn Pd Sym) {U U' : Finset (Sw n Pd Rep)}
    (t : ℚ) (h : ∀ p : Pd, (gS p : Sw n Pd Rep) ∈ U ↔ (gS p : Sw n Pd Rep) ∈ U') :
    mkI (Var := Var) m info U t = mkI m info U' t := by
  unfold mkI
  congr 1
  funext p vals
  simp only [h p]

variable [Fintype Fn] [Fintype Pd] [Fintype Sym]

/-- The value of a witness interpretation under a plan. `ρ` is the set of reuse sites of the
plan and `B` a set of switches of the path. The value is the coin average of the indicator that
the witness run, on the bits redirected by `ρ`, ends with the reference values. -/
theorem value_union (sym : Fin n → Sym) (par : Fin n → Fin n) (rE : List Var)
    (P : Cmd n Var Fn Pd Rep) (σ : Finset (Fin n ⊕ Rep))
    (hpar : ∀ c, Sum.inl c ∈ σ → par c < c) (hsym : ∀ c, Sum.inl c ∈ σ → sym (par c) = sym c)
    (hsymQ : ∀ d ∈ siteCells (restrictR σ P), sym (par d) = sym d)
    (hlin : Lin sym (restrictR σ P)) (hargs : ArgsLe m (restrictR σ P))
    (hval : ValidS par (mcells σ) (restrictR σ P) (fun _ _ _ => False)) (π : Pth) (t : ℚ)
    (hcov : ∀ i ∈ rsIdx (restrictR σ P),
      (rS i : Sw n Pd Rep) ∈ sw (restrictR σ P) π rE.toFinset)
    {ρ : Finset (Fin n)} (hρ : ρ ⊆ mcells σ) {B : Finset (Sw n Pd Rep)}
    (hB : B ⊆ sw (restrictR σ P) π rE.toFinset) :
    value (mkI m (wInfo sym (restrictR σ P) π rE) (ρ.image mS ∪ B) t) sym
        (wObs sym (restrictR σ P) π rE) rE P (ρ.image mS ∪ B).toRight
      = ∑ b : Fin n → Bool, (∏ c, coin t c (b c)) *
          ind rE.toFinset (ref sym (restrictR σ P) π initW)
            (wrun sym B (fun c => b (root par ρ c)) (restrictR σ P) π initW rE.toFinset initW) := by
  have hpar' : ∀ c ∈ mcells σ, par c < c := fun c hc => hpar c (mem_mcells.mp hc)
  have hsym' : ∀ c ∈ mcells σ, sym (par c) = sym c := fun c hc => hsym c (mem_mcells.mp hc)
  have hBsw : ∀ x ∈ B, x ∈ swAll (restrictR σ P) := fun x hx => sw_subset_swAll _ _ _ (hB hx)
  have hτσ : (ρ.image mS ∪ B).toRight ⊆ σ := by
    intro x hx
    rw [Finset.mem_toRight, Finset.mem_union] at hx
    rcases hx with h | h
    · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
      have hx' : x = Sum.inl c := (Sum.inr_injective hce).symm
      rw [hx']
      exact mem_mcells.mp (hρ hc)
    · rcases x with c | i
      · exact absurd (hBsw _ h) (mS_notMem_swAll _ c)
      · exact rsIdx_restrictR σ P i (mem_rsIdx_of_rS_mem_swAll _ i (hBsw _ h))
  have hmc : mcells (ρ.image mS ∪ B).toRight = ρ := by
    ext c
    rw [mem_mcells, Finset.mem_toRight, Finset.mem_union]
    constructor
    · rintro (h | h)
      · obtain ⟨c', hc', he⟩ := Finset.mem_image.mp h
        have hcc : c' = c := Sum.inl_injective (Sum.inr_injective he)
        exact hcc ▸ hc'
      · exact absurd (hBsw _ h) (mS_notMem_swAll _ c)
    · intro h
      exact Or.inl (Finset.mem_image_of_mem _ h)
  have hsel : selOf (ρ.image mS ∪ B).toRight
      = fun i => decide ((rS i : Sw n Pd Rep) ∈ ρ.image mS ∪ B) := by
    funext i
    simp only [selOf, Finset.mem_toRight]
  rw [value_eq_planValue_of_run _ sym par _ rE P (restrictR σ P) (mcells σ) hpar' hval.valid
    (by rw [hmc]; exact hρ)
    (fun ω => run_restrictR _ ω σ _ _ (fun i hi => hτσ (by simpa [selOf] using hi)) P _)]
  unfold planValue F
  rw [hmc, hsel]
  refine (sum_tape_eq_sum_bits (Var := Var) (wInfo sym (restrictR σ P) π rE) sym
    (ρ.image mS ∪ B) t
    (fun ω => wObs sym (restrictR σ P) π rE (rE.map
      (run (mkI m (wInfo sym (restrictR σ P) π rE) (ρ.image mS ∪ B) t)
        (fun c => ω (root par ρ c)) (fun _ => false)
        (fun i => decide ((rS i : Sw n Pd Rep) ∈ ρ.image mS ∪ B)) (restrictR σ P) initW)))).trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [tapeOf_root (wInfo sym (restrictR σ P) π rE) hρ hpar' hsym' b,
    (run_eq_wrun sym par (mcells σ) (wInfo sym (restrictR σ P) π rE) (ρ.image mS ∪ B) t
      (fun c => b (root par ρ c)) (restrictR σ P) π initW rE.toFinset initW
      (fun _ _ _ => False) hlin hargs hval
      hsymQ (fun _ _ => rfl) hcov
      (fun _ _ _ hf => hf.elim)).1,
    wrun_congr_T sym _ (restrictR σ P) π initW rE.toFinset initW (T := ρ.image mS ∪ B)
      (T' := B) ?_, wObs_map]
  intro s hs
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h
      rw [← hc] at hs
      exact absurd hs (mS_notMem_swAll _ c)
    · exact h
  · exact fun h => Finset.mem_union_right _ h

/-- The alternating sum over the switches of the path (Lemma 6.5). -/
theorem mobius_value_union (sym : Fin n → Sym) (par : Fin n → Fin n) (rE : List Var)
    (P : Cmd n Var Fn Pd Rep) (σ : Finset (Fin n ⊕ Rep))
    (hpar : ∀ c, Sum.inl c ∈ σ → par c < c) (hsym : ∀ c, Sum.inl c ∈ σ → sym (par c) = sym c)
    (hsymQ : ∀ d ∈ siteCells (restrictR σ P), sym (par d) = sym d)
    (hlin : Lin sym (restrictR σ P)) (hargs : ArgsLe m (restrictR σ P))
    (hval : ValidS par (mcells σ) (restrictR σ P) (fun _ _ _ => False)) (π : Pth) (t : ℚ)
    (hcov : ∀ i ∈ rsIdx (restrictR σ P),
      (rS i : Sw n Pd Rep) ∈ sw (restrictR σ P) π rE.toFinset)
    {ρ : Finset (Fin n)} (hρ : ρ ⊆ mcells σ) :
    mobius (fun B => value (mkI m (wInfo sym (restrictR σ P) π rE) (ρ.image mS ∪ B) t) sym
        (wObs sym (restrictR σ P) π rE) rE P (ρ.image mS ∪ B).toRight)
        (sw (restrictR σ P) π rE.toFinset)
      = sgn (restrictR σ P) π rE.toFinset
          * F (coin t) par (unanimity (slice (restrictR σ P) π rE.toFinset)) ρ := by
  refine (mobius_congr fun B hB =>
    value_union sym par rE P σ hpar hsym hsymQ hlin hargs hval π t hcov hρ hB).trans ?_
  refine (mobius_sum Finset.univ (fun b : Fin n → Bool => ∏ c, coin t c (b c))
    (fun b B => ind rE.toFinset (ref sym (restrictR σ P) π initW)
      (wrun sym B (fun c => b (root par ρ c)) (restrictR σ P) π initW rE.toFinset initW))
    (sw (restrictR σ P) π rE.toFinset)).trans ?_
  unfold F
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mobius_wrun sym (fun c => b (root par ρ c)) (restrictR σ P) π rE.toFinset initW initW hlin
    (fun v s _ => by simp [initW]) (fun v => by simp [initW]), ind_self]
  ring

/-! ## The theorem -/

/-- **Completeness for the tape value.** Let `σ` be a set of sites of the scheme `(P, E(rE))` and
let `Q = restrictR σ P` be `P|σ` with its reuse sites kept in the text. Suppose that `Q` belongs
to the class `𝒞`: its symbols satisfy `Lin`; every reuse site of `Q` carries the kernel symbol
of its root and is valid under the same-sequence rule; the root of every reuse site of `σ` has a
smaller cell index. Let every draw have at most `m` arguments. If some path of `P|σ` supports
`σ`, then there are an interpretation `I` with probability kernels and an event `E` for which
the Möbius coefficient of the tape value at `σ` is not zero.

A reuse site outside `σ` is a plain draw in `P|σ` that carries the symbol of its root. The
hypotheses are stated for `restrictR σ P`, which keeps such sites in the text, so that this case
is covered.

No hypothesis makes the cells of distinct draws distinct, so this is a statement about `value`.
The statement about the scheme is `completeness`, which adds `Once P`. -/
theorem completeness_tape (sym : Fin n → Sym) (par : Fin n → Fin n) (rE : List Var)
    (P : Cmd n Var Fn Pd Rep) (σ : Finset (Fin n ⊕ Rep))
    (hpar : ∀ c, Sum.inl c ∈ σ → par c < c) (hsym : ∀ c, Sum.inl c ∈ σ → sym (par c) = sym c)
    (hsymQ : ∀ d ∈ siteCells (restrictR σ P), sym (par d) = sym d)
    (hlin : Lin sym (restrictR σ P)) (hargs : ArgsLe m (restrictR σ P))
    (hval : ValidS par (mcells σ) (restrictR σ P) (fun _ _ _ => False))
    (hH : Supported par rE P σ) :
    ∃ (I : Interp m Var (WVal Fn Pd Sym) Fn Pd Sym ℚ) (E : List (WVal Fn Pd Sym) → Bool),
      (∀ f u v, 0 ≤ I.kern f u v) ∧ (∀ f u, ∑ v, I.kern f u v = 1) ∧
      mobius (value I sym (fun l => if E l = true then 1 else 0) rE P) σ ≠ 0 := by
  obtain ⟨R, Z, D', hb, hZ, hL⟩ := hH
  obtain ⟨π, -, hslice, hsw⟩ := (Back.restrictR σ P hb).exists_path
  have hpar' : ∀ c ∈ mcells σ, par c < c := fun c hc => hpar c (mem_mcells.mp hc)
  have hcov : ∀ i ∈ rsIdx (restrictR σ P),
      (rS i : Sw n Pd Rep) ∈ sw (restrictR σ P) π rE.toFinset :=
    fun i hi => hsw i (hZ i (rsIdx_restrictR σ P i hi))
  -- a small coin weight
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℚ, 0 < t ∧ t ≤ 1 ∧ t * 2 ^ (mcells σ).card < 1 := by
    refine ⟨1 / 2 ^ ((mcells σ).card + 1), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    · have h2 : (1 : ℚ) / 2 ^ ((mcells σ).card + 1) * 2 ^ (mcells σ).card = 1 / 2 := by
        rw [pow_succ]
        field_simp
      rw [h2]
      norm_num
  -- the alternating sum over reuse sites and switches
  have hdisj : Disjoint ((mcells σ).image (mS : Fin n → Sw n Pd Rep))
      (sw (restrictR σ P) π rE.toFinset) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hx
    rw [← hc] at hx'
    exact mS_notMem_swAll (restrictR σ P) c (sw_subset_swAll _ _ _ hx')
  have hΓ : mobius (fun U : Finset (Sw n Pd Rep) =>
        value (mkI m (wInfo sym (restrictR σ P) π rE) U t) sym
          (wObs sym (restrictR σ P) π rE) rE P U.toRight)
        ((mcells σ).image mS ∪ sw (restrictR σ P) π rE.toFinset)
      = sgn (restrictR σ P) π rE.toFinset * fhat (coin t) par (unanimity R) (mcells σ) := by
    rw [mobius_union hdisj,
      mobius_image mS (fun a b h => Sum.inl_injective (Sum.inr_injective h))]
    refine (mobius_congr fun ρ hρ =>
      mobius_value_union sym par rE P σ hpar hsym hsymQ hlin hargs hval π t hcov hρ).trans ?_
    rw [mobius_mul_left, hslice]
    rfl
  have hpos : 0 < fhat (coin t) par (unanimity R) (mcells σ) :=
    fhat_unanimity_pos hpar' (subset_refl _) hL ht0 ht
  have hne : mobius (fun U : Finset (Sw n Pd Rep) =>
        value (mkI m (wInfo sym (restrictR σ P) π rE) U t) sym
          (wObs sym (restrictR σ P) π rE) rE P U.toRight)
        ((mcells σ).image mS ∪ sw (restrictR σ P) π rE.toFinset) ≠ 0 := by
    rw [hΓ]
    refine mul_ne_zero ?_ (ne_of_gt hpos)
    rcases sgn_cases (restrictR σ P) π rE.toFinset with h | h <;> rw [h] <;> norm_num
  -- regroup: tests on one side, all sites on the other
  have hset : (mcells σ).image (mS : Fin n → Sw n Pd Rep) ∪ sw (restrictR σ P) π rE.toFinset
      = (sw (restrictR σ P) π rE.toFinset).filter (fun x => x.isLeft = true)
          ∪ σ.image Sum.inr := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    rcases x with p | c | i
    · constructor
      · rintro (⟨c, -, hc⟩ | h)
        · exact absurd hc (by simp)
        · exact Or.inl ⟨h, rfl⟩
      · rintro (⟨h, -⟩ | ⟨y, -, hy⟩)
        · exact Or.inr h
        · exact absurd hy (by simp)
    · constructor
      · rintro (⟨c', hc', he⟩ | h)
        · have hcc : c' = c := Sum.inl_injective (Sum.inr_injective he)
          exact Or.inr ⟨Sum.inl c, mem_mcells.mp (hcc ▸ hc'), rfl⟩
        · exact absurd (sw_subset_swAll _ _ _ h) (mS_notMem_swAll (restrictR σ P) c)
      · rintro (⟨-, hl⟩ | ⟨y, hy, he⟩)
        · exact absurd hl (by simp)
        · have hyc : y = Sum.inl c := Sum.inr_injective he
          exact Or.inl ⟨c, mem_mcells.mpr (hyc ▸ hy), rfl⟩
    · constructor
      · rintro (⟨c', -, he⟩ | h)
        · exact absurd he (by simp)
        · exact Or.inr ⟨Sum.inr i, rsIdx_restrictR σ P i
            (mem_rsIdx_of_rS_mem_swAll _ i (sw_subset_swAll _ _ _ h)), rfl⟩
      · rintro (⟨-, hl⟩ | ⟨y, hy, he⟩)
        · exact absurd hl (by simp)
        · have hyi : y = Sum.inr i := Sum.inr_injective he
          exact Or.inr (hsw i (hZ i (hyi ▸ hy)))
  have hdisj₂ : Disjoint ((sw (restrictR σ P) π rE.toFinset).filter (fun x => x.isLeft = true))
      (σ.image (Sum.inr : Fin n ⊕ Rep → Sw n Pd Rep)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hx'
    rw [← hy] at hx
    simpa using (Finset.mem_filter.mp hx).2
  rw [hset, mobius_union hdisj₂] at hne
  obtain ⟨A, hA, hAne⟩ := exists_ne_zero_of_mobius_ne_zero hne
  rw [mobius_image Sum.inr Sum.inr_injective] at hAne
  refine ⟨mkI m (wInfo sym (restrictR σ P) π rE) A t, wEvent sym (restrictR σ P) π rE,
    fun f u v => mkI_kern_nonneg _ _ ht0.le ht1 f u v, fun f u => mkI_kern_sum _ _ _ f u, ?_⟩
  have hA' : ∀ x ∈ A, x.isLeft = true := fun x hx => (Finset.mem_filter.mp (hA hx)).2
  have hEq : mobius (fun τ : Finset (Fin n ⊕ Rep) =>
        value (mkI m (wInfo sym (restrictR σ P) π rE) (A ∪ τ.image Sum.inr) t) sym
          (wObs sym (restrictR σ P) π rE) rE P (A ∪ τ.image Sum.inr).toRight) σ
      = mobius (value (mkI m (wInfo sym (restrictR σ P) π rE) A t) sym
          (fun l => if wEvent sym (restrictR σ P) π rE l = true then 1 else 0) rE P) σ := by
    refine mobius_congr fun τ _ => ?_
    have h1 : (A ∪ τ.image (Sum.inr : Fin n ⊕ Rep → Sw n Pd Rep)).toRight = τ := by
      ext y
      rw [Finset.mem_toRight, Finset.mem_union]
      constructor
      · rintro (h | h)
        · exact absurd (hA' _ h) (by simp)
        · obtain ⟨y', hy', he⟩ := Finset.mem_image.mp h
          exact Sum.inr_injective he ▸ hy'
      · intro h
        exact Or.inr (Finset.mem_image_of_mem _ h)
    have h2 : mkI (Var := Var) m (wInfo sym (restrictR σ P) π rE)
        (A ∪ τ.image (Sum.inr : Fin n ⊕ Rep → Sw n Pd Rep)) t
        = mkI m (wInfo sym (restrictR σ P) π rE) A t := by
      refine mkI_congr _ t fun p => ?_
      rw [Finset.mem_union]
      constructor
      · rintro (h | h)
        · exact h
        · obtain ⟨y, -, he⟩ := Finset.mem_image.mp h
          exact absurd he (by simp)
      · exact Or.inl
    rw [h1, h2]
    rfl
  rw [← hEq]
  exact hAne

/-- **Completeness (Theorem 6.6, existence statement).** Let `σ` be a set of sites of the scheme
`(P, E(rE))`, in which no cell is drawn twice, and let `restrictR σ P` belong to the class `𝒞`
as in `completeness_tape`. If some path of `P|σ` supports `σ`, then there are an interpretation
`I` over a finite value set, with probability kernels, and an event `E` for which the
interaction of `σ` is not zero: the Möbius coefficient at `σ` of the probability of `E` under a
plan, in the semantics in which every executed draw samples from its kernel. -/
theorem completeness (sym : Fin n → Sym) (par : Fin n → Fin n) (rE : List Var)
    (P : Cmd n Var Fn Pd Rep) (hOnce : Once P) (σ : Finset (Fin n ⊕ Rep))
    (hpar : ∀ c, Sum.inl c ∈ σ → par c < c) (hsym : ∀ c, Sum.inl c ∈ σ → sym (par c) = sym c)
    (hsymQ : ∀ d ∈ siteCells (restrictR σ P), sym (par d) = sym d)
    (hlin : Lin sym (restrictR σ P)) (hargs : ArgsLe m (restrictR σ P))
    (hval : ValidS par (mcells σ) (restrictR σ P) (fun _ _ _ => False))
    (hH : Supported par rE P σ) :
    ∃ (I : Interp m Var (WVal Fn Pd Sym) Fn Pd Sym ℚ) (E : List (WVal Fn Pd Sym) → Bool),
      (∀ f u v, 0 ≤ I.kern f u v) ∧ (∀ f u, ∑ v, I.kern f u v = 1) ∧
      mobius (fun τ => wp I sym (cpOf τ) (selOf τ) P
        (fun st => if E (rE.map st) = true then 1 else 0) I.init) σ ≠ 0 := by
  obtain ⟨I, E, h0, h1, hne⟩ :=
    completeness_tape (m := m) sym par rE P σ hpar hsym hsymQ hlin hargs hval hH
  refine ⟨I, E, h0, h1, ?_⟩
  have h := mobius_congr (σ := σ) fun τ _ =>
    value_eq_wp I sym h1 (fun l => if E l = true then 1 else 0) rE P hOnce τ
  rw [h] at hne
  exact hne

/-- **Exact characterization (Corollary 6.7).** For a scheme in which no cell is drawn twice and
with `P|σ` in the class `𝒞`, a set of sites is supported by a path if and only if some
interpretation over a finite value set, with probability kernels, and some event give it a
nonzero interaction, in the semantics in which every executed draw samples from its kernel.

The kernels are rational. For kernels with values in another commutative ring, the direction from
right to left is `soundness`. -/
theorem supported_iff_exists (sym : Fin n → Sym) (par : Fin n → Fin n) (rE : List Var)
    (P : Cmd n Var Fn Pd Rep) (hOnce : Once P) (σ : Finset (Fin n ⊕ Rep))
    (hpar : ∀ c, Sum.inl c ∈ σ → par c < c) (hsym : ∀ c, Sum.inl c ∈ σ → sym (par c) = sym c)
    (hsymQ : ∀ d ∈ siteCells (restrictR σ P), sym (par d) = sym d)
    (hlin : Lin sym (restrictR σ P)) (hargs : ArgsLe m (restrictR σ P))
    (hval : ValidS par (mcells σ) (restrictR σ P) (fun _ _ _ => False)) :
    Supported par rE P σ ↔
      ∃ (Val : Type) (_ : Fintype Val) (_ : DecidableEq Val)
        (I : Interp m Var Val Fn Pd Sym ℚ) (E : List Val → Bool),
        (∀ f u v, 0 ≤ I.kern f u v) ∧ (∀ f u, ∑ v, I.kern f u v = 1) ∧
        mobius (fun τ => wp I sym (cpOf τ) (selOf τ) P
          (fun st => if E (rE.map st) = true then 1 else 0) I.init) σ ≠ 0 := by
  constructor
  · intro hH
    obtain ⟨I, E, h0, h1, hne⟩ :=
      completeness (m := m) sym par rE P hOnce σ hpar hsym hsymQ hlin hargs hval hH
    exact ⟨WVal Fn Pd Sym, inferInstance, inferInstance, I, E, h0, h1, hne⟩
  · rintro ⟨Val, _, _, I, E, -, h1, hne⟩
    by_contra hH
    exact hne (soundness I sym par h1 (fun l => if E l = true then 1 else 0) rE P hOnce σ
      hpar hsym
      (Valid.restrict_of_restrictR par σ (mcells σ) (fun c hc => mem_mcells.mp hc) P _
        hval.valid) hH)

end Complete

end Interactions
