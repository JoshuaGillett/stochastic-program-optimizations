import Interactions.Scheme

/-!
# Backward lineage and the decomposition of the base run into path terms

* `Back c D R Z D'`: some path through `c`, traversed backwards from the demand set `D`, has
  slice draws `R`, relevant replacement sites `Z` and demand set `D'` at its start. The
  constructors are the clauses of the backward pass (Definition 4.2 of the proofs document);
  a derivation is a path together with its backward pass.
* `Carried R Z D φ`: `φ` depends on the tape only through the cells of `R`, on the selector bits
  only through `Z`, and on the state only through the variables of `D`.
* `SumOf P x`: `x` is a finite sum of elements that satisfy `P`.
* `decompose`: for an observable `h` carried by `D`, the function `h ∘ (base run of c)` is a
  finite sum of terms, one for each reduced path, each carried by the lineage of its path.
-/

namespace Interactions

variable {n m : ℕ} {Var Val Fn Pd Sym Rep : Type} {K : Type*}

/-! ## Finite sums of terms with a property -/

/-- `SumOf P x`: `x` is a finite sum of elements satisfying `P`. -/
inductive SumOf {M : Type*} [AddCommMonoid M] (P : M → Prop) : M → Prop
  | zero : SumOf P 0
  | of {x : M} : P x → SumOf P x
  | add {x y : M} : SumOf P x → SumOf P y → SumOf P (x + y)

theorem SumOf.bind {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {P : M → Prop}
    {Q : N → Prop} (f : M → N) (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hPQ : ∀ x, P x → SumOf Q (f x)) {x : M} (hx : SumOf P x) : SumOf Q (f x) := by
  induction hx with
  | zero => rw [h0]; exact SumOf.zero
  | of hP => exact hPQ _ hP
  | add _ _ ih₁ ih₂ => rw [hadd]; exact SumOf.add ih₁ ih₂

theorem SumOf.mono {M : Type*} [AddCommMonoid M] {P Q : M → Prop} (hPQ : ∀ x, P x → Q x)
    {x : M} (hx : SumOf P x) : SumOf Q x :=
  SumOf.bind id rfl (fun _ _ => rfl) (fun x hP => SumOf.of (hPQ x hP)) hx

/-! ## Functions carried by cells, selector bits and variables -/

/-- `φ` depends on the tape only through `R`, on the selector bits only through `Z` and on the
state only through `D`. -/
def Carried (R : Finset (Fin n)) (Z : Finset Rep) (D : Finset Var)
    (φ : Tape n m Val → (Rep → Bool) → (Var → Val) → K) : Prop :=
  ∀ ω ω' s s' st st', (∀ c ∈ R, ω c = ω' c) → (∀ i ∈ Z, s i = s' i) →
    (∀ v ∈ D, st v = st' v) → φ ω s st = φ ω' s' st'

theorem Carried.mono {R R' : Finset (Fin n)} {Z Z' : Finset Rep} {D D' : Finset Var}
    {φ : Tape n m Val → (Rep → Bool) → (Var → Val) → K} (h : Carried R Z D φ) (hR : R ⊆ R')
    (hZ : Z ⊆ Z') (hD : D ⊆ D') : Carried R' Z' D' φ :=
  fun ω ω' s s' st st' hω hs hst =>
    h ω ω' s s' st st' (fun c hc => hω c (hR hc)) (fun i hi => hs i (hZ hi))
      (fun v hv => hst v (hD hv))

variable [DecidableEq Var]

/-- A statement that writes a demanded variable `x`: the demand passes to what the statement
reads. -/
theorem Carried.update_hit {R₀ : Finset (Fin n)} {Z₀ : Finset Rep} {D : Finset Var}
    {h : Tape n m Val → (Rep → Bool) → (Var → Val) → K} (hh : Carried R₀ Z₀ D h) (x : Var)
    (R₁ : Finset (Fin n)) (r : List Var) (val : Tape n m Val → (Var → Val) → Val)
    (hval : ∀ ω ω' st st', (∀ c ∈ R₁, ω c = ω' c) → (∀ v ∈ r, st v = st' v) →
      val ω st = val ω' st') :
    Carried (R₀ ∪ R₁) Z₀ (D.erase x ∪ r.toFinset)
      (fun ω s st => h ω s (Function.update st x (val ω st))) := by
  intro ω ω' s s' st st' hω hs hst
  refine hh ω ω' s s' _ _ (fun c hc => hω c (Finset.mem_union_left _ hc)) hs fun v hv => ?_
  by_cases hvx : v = x
  · rw [hvx, Function.update_self, Function.update_self]
    exact hval ω ω' st st' (fun c hc => hω c (Finset.mem_union_right _ hc))
      (fun u hu => hst u (Finset.mem_union_right _ (List.mem_toFinset.mpr hu)))
  · rw [Function.update_of_ne hvx, Function.update_of_ne hvx]
    exact hst v (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvx, hv⟩))

/-- A statement that writes a variable outside the demand set changes nothing. -/
theorem Carried.update_miss {R₀ : Finset (Fin n)} {Z₀ : Finset Rep} {D : Finset Var}
    {h : Tape n m Val → (Rep → Bool) → (Var → Val) → K} (hh : Carried R₀ Z₀ D h) {x : Var}
    (hx : x ∉ D) (val : Tape n m Val → (Var → Val) → Val) :
    Carried R₀ Z₀ D (fun ω s st => h ω s (Function.update st x (val ω st))) := by
  intro ω ω' s s' st st' hω hs hst
  refine hh ω ω' s s' _ _ hω hs fun v hv => ?_
  have hvx : v ≠ x := fun e => hx (e ▸ hv)
  rw [Function.update_of_ne hvx, Function.update_of_ne hvx]
  exact hst v hv

/-! ## Backward lineage -/

variable [DecidableEq Rep]

/-- `Back c D R Z D'`: a path through `c` of the base program, traversed backwards with demand
set `D` at its end. `R` is the set of cells of its slice draws, `Z` the set of its relevant
replacement sites, `D'` the demand set at its start. A compound is relevant when one of its arms
writes a demanded variable; an irrelevant compound is skipped. -/
inductive Back : Cmd n Var Fn Pd Rep → Finset Var → Finset (Fin n) → Finset Rep → Finset Var →
    Prop
  | skip (D : Finset Var) : Back .skip D ∅ ∅ D
  | assign_hit {x : Var} {e : Fn} {r : List Var} {D : Finset Var} (h : x ∈ D) :
      Back (.assign x e r) D ∅ ∅ (D.erase x ∪ r.toFinset)
  | assign_miss {x : Var} {e : Fn} {r : List Var} {D : Finset Var} (h : x ∉ D) :
      Back (.assign x e r) D ∅ ∅ D
  | draw_hit {c : Fin n} {x : Var} {a : List Var} {D : Finset Var} (h : x ∈ D) :
      Back (.draw c x a) D {c} ∅ (D.erase x ∪ a.toFinset)
  | draw_miss {c : Fin n} {x : Var} {a : List Var} {D : Finset Var} (h : x ∉ D) :
      Back (.draw c x a) D ∅ ∅ D
  | msite_hit {c : Fin n} {y x : Var} {a : List Var} {D : Finset Var} (h : y ∈ D) :
      Back (.msite c y x a) D {c} ∅ (D.erase y ∪ a.toFinset)
  | msite_miss {c : Fin n} {y x : Var} {a : List Var} {D : Finset Var} (h : y ∉ D) :
      Back (.msite c y x a) D ∅ ∅ D
  | seq {c₁ c₂ : Cmd n Var Fn Pd Rep} {D D₁ D₂ : Finset Var} {R₁ R₂ : Finset (Fin n)}
      {Z₁ Z₂ : Finset Rep} (h₂ : Back c₂ D R₂ Z₂ D₂) (h₁ : Back c₁ D₂ R₁ Z₁ D₁) :
      Back (.seq c₁ c₂) D (R₁ ∪ R₂) (Z₁ ∪ Z₂) D₁
  | ite_skip {p : Pd} {r : List Var} {c₁ c₂ : Cmd n Var Fn Pd Rep} {D : Finset Var}
      (h : Disjoint (writes c₁ ∪ writes c₂) D) : Back (.ite p r c₁ c₂) D ∅ ∅ D
  | ite_true {p : Pd} {r : List Var} {c₁ c₂ : Cmd n Var Fn Pd Rep} {D D' : Finset Var}
      {R : Finset (Fin n)} {Z : Finset Rep} (h : ¬Disjoint (writes c₁ ∪ writes c₂) D)
      (h₁ : Back c₁ D R Z D') : Back (.ite p r c₁ c₂) D R Z (D' ∪ r.toFinset)
  | ite_false {p : Pd} {r : List Var} {c₁ c₂ : Cmd n Var Fn Pd Rep} {D D' : Finset Var}
      {R : Finset (Fin n)} {Z : Finset Rep} (h : ¬Disjoint (writes c₁ ∪ writes c₂) D)
      (h₂ : Back c₂ D R Z D') : Back (.ite p r c₁ c₂) D R Z (D' ∪ r.toFinset)
  | rsite_skip {i : Rep} {c c' : Cmd n Var Fn Pd Rep} {D : Finset Var}
      (h : Disjoint (writes c ∪ writes c') D) : Back (.rsite i c c') D ∅ ∅ D
  | rsite_base {i : Rep} {c c' : Cmd n Var Fn Pd Rep} {D D' : Finset Var} {R : Finset (Fin n)}
      {Z : Finset Rep} (h : ¬Disjoint (writes c ∪ writes c') D) (h₁ : Back c D R Z D') :
      Back (.rsite i c c') D R (insert i Z) D'
  | rsite_alt {i : Rep} {c c' : Cmd n Var Fn Pd Rep} {D D' : Finset Var} {R : Finset (Fin n)}
      {Z : Finset Rep} (h : ¬Disjoint (writes c ∪ writes c') D) (h₂ : Back c' D R Z D') :
      Back (.rsite i c c') D R (insert i Z) D'

/-- The property of one summand of the decomposition: it is carried by the lineage of some path,
together with what the observable already reads. -/
def Term (c : Cmd n Var Fn Pd Rep) (D : Finset Var) (R₀ : Finset (Fin n)) (Z₀ : Finset Rep)
    (φ : Tape n m Val → (Rep → Bool) → (Var → Val) → K) : Prop :=
  ∃ R Z D', Back c D R Z D' ∧ Carried (R₀ ∪ R) (Z₀ ∪ Z) D' φ

variable [CommRing K]

/-- **Decomposition into reduced paths.** Let `h` be carried by `R₀`, `Z₀` and the variables of
`D`. Then `h` after the base run of `c` is a finite sum of functions, each carried by the lineage
of a path through `c`. Irrelevant compounds contribute no factor: this is the reduction lemma. -/
theorem decompose (I : Interp m Var Val Fn Pd Sym K) (c : Cmd n Var Fn Pd Rep) :
    ∀ (D : Finset Var) (R₀ : Finset (Fin n)) (Z₀ : Finset Rep)
      (h : Tape n m Val → (Rep → Bool) → (Var → Val) → K), Carried R₀ Z₀ D h →
      SumOf (Term c D R₀ Z₀) (fun ω s st => h ω s (run I ω (fun _ => false) s c st)) := by
  induction c with
  | skip =>
    intro D R₀ Z₀ h hh
    exact SumOf.of ⟨∅, ∅, D, Back.skip D,
      hh.mono Finset.subset_union_left Finset.subset_union_left (subset_refl _)⟩
  | assign x e r =>
    intro D R₀ Z₀ h hh
    by_cases hx : x ∈ D
    · refine SumOf.of ⟨∅, ∅, _, Back.assign_hit hx, ?_⟩
      have hc := hh.update_hit x ∅ r (fun _ st => I.fn e (r.map st))
        (fun ω ω' st st' _ hst => by rw [List.map_congr_left hst])
      exact hc.mono (subset_refl _) Finset.subset_union_left (subset_refl _)
    · refine SumOf.of ⟨∅, ∅, D, Back.assign_miss hx, ?_⟩
      exact (hh.update_miss hx (fun _ st => I.fn e (r.map st))).mono Finset.subset_union_left
        Finset.subset_union_left (subset_refl _)
  | draw c x a =>
    intro D R₀ Z₀ h hh
    by_cases hx : x ∈ D
    · refine SumOf.of ⟨{c}, ∅, _, Back.draw_hit hx, ?_⟩
      have hc := hh.update_hit x {c} a (fun ω st => ω c (key m (a.map st)))
        (fun ω ω' st st' hω hst => by
          rw [hω c (Finset.mem_singleton_self c), List.map_congr_left hst])
      exact hc.mono (subset_refl _) Finset.subset_union_left (subset_refl _)
    · refine SumOf.of ⟨∅, ∅, D, Back.draw_miss hx, ?_⟩
      exact (hh.update_miss hx (fun ω st => ω c (key m (a.map st)))).mono
        Finset.subset_union_left Finset.subset_union_left (subset_refl _)
  | msite c y x a =>
    intro D R₀ Z₀ h hh
    have hrun : (fun (ω : Tape n m Val) (s : Rep → Bool) (st : Var → Val) =>
          h ω s (run I ω (fun _ => false) s (Cmd.msite c y x a) st))
        = fun ω s st => h ω s (Function.update st y (ω c (key m (a.map st)))) := by
      funext ω s st
      simp [run]
    rw [hrun]
    by_cases hy : y ∈ D
    · refine SumOf.of ⟨{c}, ∅, _, Back.msite_hit hy, ?_⟩
      have hc := hh.update_hit y {c} a (fun ω st => ω c (key m (a.map st)))
        (fun ω ω' st st' hω hst => by
          rw [hω c (Finset.mem_singleton_self c), List.map_congr_left hst])
      exact hc.mono (subset_refl _) Finset.subset_union_left (subset_refl _)
    · refine SumOf.of ⟨∅, ∅, D, Back.msite_miss hy, ?_⟩
      exact (hh.update_miss hy (fun ω st => ω c (key m (a.map st)))).mono
        Finset.subset_union_left Finset.subset_union_left (subset_refl _)
  | seq c₁ c₂ ih₁ ih₂ =>
    intro D R₀ Z₀ h hh
    refine SumOf.bind
      (fun (φ : Tape n m Val → (Rep → Bool) → (Var → Val) → K) =>
        fun ω s st => φ ω s (run I ω (fun _ => false) s c₁ st))
      rfl (fun _ _ => rfl) ?_ (ih₂ D R₀ Z₀ h hh)
    rintro φ ⟨R₂, Z₂, D₂, hb₂, hc₂⟩
    refine SumOf.mono ?_ (ih₁ D₂ (R₀ ∪ R₂) (Z₀ ∪ Z₂) φ hc₂)
    rintro ψ ⟨R₁, Z₁, D₁, hb₁, hc₁⟩
    refine ⟨R₁ ∪ R₂, Z₁ ∪ Z₂, D₁, Back.seq hb₂ hb₁, hc₁.mono ?_ ?_ (subset_refl _)⟩
    · intro u hu
      simp only [Finset.mem_union] at hu ⊢
      tauto
    · intro u hu
      simp only [Finset.mem_union] at hu ⊢
      tauto
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro D R₀ Z₀ h hh
    by_cases hd : Disjoint (writes c₁ ∪ writes c₂) D
    · refine SumOf.of ⟨∅, ∅, D, Back.ite_skip hd, ?_⟩
      intro ω ω' s s' st st' hω hs hst
      refine hh ω ω' s s' _ _ (fun c hc => hω c (Finset.mem_union_left _ hc))
        (fun i hi => hs i (Finset.mem_union_left _ hi)) fun v hv => ?_
      have hvw : v ∉ writes (Cmd.ite (n := n) (Fn := Fn) (Rep := Rep) p r c₁ c₂) :=
        Finset.disjoint_right.mp hd hv
      rw [run_of_notMem_writes I ω _ s _ st v hvw, run_of_notMem_writes I ω' _ s' _ st' v hvw]
      exact hst v hv
    · have hsplit : (fun (ω : Tape n m Val) (s : Rep → Bool) (st : Var → Val) =>
            h ω s (run I ω (fun _ => false) s (Cmd.ite p r c₁ c₂) st))
          = (fun ω s st => (if I.tst p (r.map st) then (1 : K) else 0)
                * h ω s (run I ω (fun _ => false) s c₁ st))
            + (fun ω s st => (if I.tst p (r.map st) then (0 : K) else 1)
                * h ω s (run I ω (fun _ => false) s c₂ st)) := by
        funext ω s st
        simp only [run, Pi.add_apply]
        split <;> simp
      rw [hsplit]
      refine SumOf.add ?_ ?_
      · refine SumOf.bind
          (fun (φ : Tape n m Val → (Rep → Bool) → (Var → Val) → K) =>
            fun ω s st => (if I.tst p (r.map st) then (1 : K) else 0) * φ ω s st)
          ?_ ?_ ?_ (ih₁ D R₀ Z₀ h hh)
        · funext ω s st; simp
        · intro a b; funext ω s st; simp [mul_add]
        · rintro φ ⟨R, Z, D', hb, hc⟩
          refine SumOf.of ⟨R, Z, D' ∪ r.toFinset, Back.ite_true hd hb, ?_⟩
          intro ω ω' s s' st st' hω hs hst
          have e₁ : r.map st = r.map st' := List.map_congr_left fun v hv =>
            hst v (Finset.mem_union_right _ (List.mem_toFinset.mpr hv))
          have e₂ := hc ω ω' s s' st st' hω hs fun v hv => hst v (Finset.mem_union_left _ hv)
          show (if I.tst p (r.map st) then (1 : K) else 0) * φ ω s st
            = (if I.tst p (r.map st') then (1 : K) else 0) * φ ω' s' st'
          rw [e₁, e₂]
      · refine SumOf.bind
          (fun (φ : Tape n m Val → (Rep → Bool) → (Var → Val) → K) =>
            fun ω s st => (if I.tst p (r.map st) then (0 : K) else 1) * φ ω s st)
          ?_ ?_ ?_ (ih₂ D R₀ Z₀ h hh)
        · funext ω s st; simp
        · intro a b; funext ω s st; simp [mul_add]
        · rintro φ ⟨R, Z, D', hb, hc⟩
          refine SumOf.of ⟨R, Z, D' ∪ r.toFinset, Back.ite_false hd hb, ?_⟩
          intro ω ω' s s' st st' hω hs hst
          have e₁ : r.map st = r.map st' := List.map_congr_left fun v hv =>
            hst v (Finset.mem_union_right _ (List.mem_toFinset.mpr hv))
          have e₂ := hc ω ω' s s' st st' hω hs fun v hv => hst v (Finset.mem_union_left _ hv)
          show (if I.tst p (r.map st) then (0 : K) else 1) * φ ω s st
            = (if I.tst p (r.map st') then (0 : K) else 1) * φ ω' s' st'
          rw [e₁, e₂]
  | rsite i c c' ih ih' =>
    intro D R₀ Z₀ h hh
    by_cases hd : Disjoint (writes c ∪ writes c') D
    · refine SumOf.of ⟨∅, ∅, D, Back.rsite_skip hd, ?_⟩
      intro ω ω' s s' st st' hω hs hst
      refine hh ω ω' s s' _ _ (fun c hc => hω c (Finset.mem_union_left _ hc))
        (fun i hi => hs i (Finset.mem_union_left _ hi)) fun v hv => ?_
      have hvw : v ∉ writes (Cmd.rsite (n := n) (Fn := Fn) (Pd := Pd) i c c') :=
        Finset.disjoint_right.mp hd hv
      rw [run_of_notMem_writes I ω _ s _ st v hvw, run_of_notMem_writes I ω' _ s' _ st' v hvw]
      exact hst v hv
    · have hsplit : (fun (ω : Tape n m Val) (s : Rep → Bool) (st : Var → Val) =>
            h ω s (run I ω (fun _ => false) s (Cmd.rsite i c c') st))
          = (fun ω s st => (if s i then (1 : K) else 0)
                * h ω s (run I ω (fun _ => false) s c' st))
            + (fun ω s st => (if s i then (0 : K) else 1)
                * h ω s (run I ω (fun _ => false) s c st)) := by
        funext ω s st
        simp only [run, Pi.add_apply]
        split <;> simp
      rw [hsplit]
      refine SumOf.add ?_ ?_
      · refine SumOf.bind
          (fun (φ : Tape n m Val → (Rep → Bool) → (Var → Val) → K) =>
            fun ω s st => (if s i then (1 : K) else 0) * φ ω s st)
          ?_ ?_ ?_ (ih' D R₀ Z₀ h hh)
        · funext ω s st; simp
        · intro a b; funext ω s st; simp [mul_add]
        · rintro φ ⟨R, Z, D', hb, hc⟩
          refine SumOf.of ⟨R, insert i Z, D', Back.rsite_alt hd hb, ?_⟩
          intro ω ω' s s' st st' hω hs hst
          have e₁ : s i = s' i :=
            hs i (Finset.mem_union_right _ (Finset.mem_insert_self i Z))
          have e₂ := hc ω ω' s s' st st' hω
            (fun j hj => hs j (Finset.union_subset_union_right (Finset.subset_insert i Z) hj))
            hst
          show (if s i then (1 : K) else 0) * φ ω s st
            = (if s' i then (1 : K) else 0) * φ ω' s' st'
          rw [e₁, e₂]
      · refine SumOf.bind
          (fun (φ : Tape n m Val → (Rep → Bool) → (Var → Val) → K) =>
            fun ω s st => (if s i then (0 : K) else 1) * φ ω s st)
          ?_ ?_ ?_ (ih D R₀ Z₀ h hh)
        · funext ω s st; simp
        · intro a b; funext ω s st; simp [mul_add]
        · rintro φ ⟨R, Z, D', hb, hc⟩
          refine SumOf.of ⟨R, insert i Z, D', Back.rsite_base hd hb, ?_⟩
          intro ω ω' s s' st st' hω hs hst
          have e₁ : s i = s' i :=
            hs i (Finset.mem_union_right _ (Finset.mem_insert_self i Z))
          have e₂ := hc ω ω' s s' st st' hω
            (fun j hj => hs j (Finset.union_subset_union_right (Finset.subset_insert i Z) hj))
            hst
          show (if s i then (0 : K) else 1) * φ ω s st
            = (if s' i then (0 : K) else 1) * φ ω' s' st'
          rw [e₁, e₂]

end Interactions
