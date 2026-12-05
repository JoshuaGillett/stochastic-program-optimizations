import Interactions.Soundness

/-!
# The random-tape semantics is the expectation semantics

`value` is defined with tapes: every cell carries a random function from argument values to
results. This file shows that it is the usual semantics of a loop-free probabilistic program.

* `wp I sym cp sel c f st`: the expected value of `f` at the end of `c` started in `st`, where
  every executed draw samples from its kernel (the weakest pre-expectation of `f`).
* `Once c`: no cell is drawn twice in one run (the two parts of a sequential composition have
  disjoint cells).
* `value_eq_wp`: for normalized kernels and `Once P`, `value` is `wp` of the observable.
* `soundness`: the soundness theorem (Theorem 5.2 of the proofs document), stated for `wp`.

`Once` is a condition on the labelling: it holds when distinct draw occurrences carry distinct
cells. Without it the tape value is not the semantics of the scheme: two draws that share a cell
and read the same argument values return the same result.
-/

namespace Interactions

variable {n m : ℕ} {Var Val Fn Pd Sym Rep : Type} {K : Type*}

/-! ## Cells -/

/-- The cells of the draws of a command. -/
def cells : Cmd n Var Fn Pd Rep → Finset (Fin n)
  | .skip => ∅
  | .assign _ _ _ => ∅
  | .draw c _ _ => {c}
  | .msite c _ _ _ => {c}
  | .seq c₁ c₂ => cells c₁ ∪ cells c₂
  | .ite _ _ c₁ c₂ => cells c₁ ∪ cells c₂
  | .rsite _ c c' => cells c ∪ cells c'

/-- No cell is drawn twice in one run. -/
def Once : Cmd n Var Fn Pd Rep → Prop
  | .skip => True
  | .assign _ _ _ => True
  | .draw _ _ _ => True
  | .msite _ _ _ _ => True
  | .seq c₁ c₂ => Once c₁ ∧ Once c₂ ∧ Disjoint (cells c₁) (cells c₂)
  | .ite _ _ c₁ c₂ => Once c₁ ∧ Once c₂
  | .rsite _ c c' => Once c ∧ Once c'

/-- A run reads the tape only at the cells of the command. -/
theorem run_congr_cells [DecidableEq Var] (I : Interp m Var Val Fn Pd Sym K) (cp : Fin n → Bool)
    (sel : Rep → Bool) (c : Cmd n Var Fn Pd Rep) :
    ∀ (ω ω' : Tape n m Val) (st : Var → Val), (∀ d ∈ cells c, ω d = ω' d) →
      run I ω cp sel c st = run I ω' cp sel c st := by
  induction c with
  | skip => intro ω ω' st _; rfl
  | assign x e r => intro ω ω' st _; rfl
  | draw c x a =>
    intro ω ω' st h
    simp only [run, h c (by simp [cells])]
  | msite c y x a =>
    intro ω ω' st h
    simp only [run, h c (by simp [cells])]
  | seq c₁ c₂ ih₁ ih₂ =>
    intro ω ω' st h
    simp only [run]
    rw [ih₁ ω ω' st fun d hd => h d (by simp [cells, hd]),
      ih₂ ω ω' _ fun d hd => h d (by simp [cells, hd])]
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro ω ω' st h
    simp only [run]
    rw [ih₁ ω ω' st fun d hd => h d (by simp [cells, hd]),
      ih₂ ω ω' st fun d hd => h d (by simp [cells, hd])]
  | rsite i c c' ih ih' =>
    intro ω ω' st h
    simp only [run]
    rw [ih ω ω' st fun d hd => h d (by simp [cells, hd]),
      ih' ω ω' st fun d hd => h d (by simp [cells, hd])]

/-! ## Expectation semantics -/

section Wp

variable [DecidableEq Var] [Fintype Val] [CommRing K]

/-- The expected value of `f` at the end of the command: every executed draw samples from the
kernel of its symbol on the current argument values. -/
def wp (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym) (cp : Fin n → Bool)
    (sel : Rep → Bool) : Cmd n Var Fn Pd Rep → ((Var → Val) → K) → (Var → Val) → K
  | .skip => fun f st => f st
  | .assign x e r => fun f st => f (Function.update st x (I.fn e (r.map st)))
  | .draw c x a => fun f st =>
      ∑ v, I.kern (sym c) (key m (a.map st)) v * f (Function.update st x v)
  | .msite c y x a => fun f st =>
      if cp c then f (Function.update st y (st x))
      else ∑ v, I.kern (sym c) (key m (a.map st)) v * f (Function.update st y v)
  | .seq c₁ c₂ => fun f st => wp I sym cp sel c₁ (wp I sym cp sel c₂ f) st
  | .ite p r c₁ c₂ => fun f st =>
      if I.tst p (r.map st) then wp I sym cp sel c₁ f st else wp I sym cp sel c₂ f st
  | .rsite i c c' => fun f st =>
      if sel i then wp I sym cp sel c' f st else wp I sym cp sel c f st

/-- `wp` is linear in the continuation. -/
theorem wp_sum (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym) (cp : Fin n → Bool)
    (sel : Rep → Bool) {ι : Type*} [Fintype ι] (wt : ι → K) (c : Cmd n Var Fn Pd Rep) :
    ∀ (f : ι → (Var → Val) → K) (st : Var → Val),
      wp I sym cp sel c (fun st' => ∑ i, wt i * f i st') st
        = ∑ i, wt i * wp I sym cp sel c (f i) st := by
  induction c with
  | skip => intro f st; rfl
  | assign x e r => intro f st; rfl
  | draw c x a =>
    intro f st
    simp only [wp]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  | msite c y x a =>
    intro f st
    by_cases hc : cp c = true
    · simp only [wp, hc, ite_true]
    · have hc' : cp c = false := by simpa using hc
      simp only [wp, hc', Bool.false_eq_true, ite_false]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
      ring
  | seq c₁ c₂ ih₁ ih₂ =>
    intro f st
    simp only [wp]
    have h₂ : wp I sym cp sel c₂ (fun st' => ∑ i, wt i * f i st')
        = fun st' => ∑ i, wt i * wp I sym cp sel c₂ (f i) st' := funext fun st' => ih₂ f st'
    rw [h₂]
    exact ih₁ (fun i => wp I sym cp sel c₂ (f i)) st
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro f st
    by_cases ht : I.tst p (r.map st) = true
    · simp only [wp, ht, ite_true]
      exact ih₁ f st
    · simp only [wp, ht]
      exact ih₂ f st
  | rsite i c c' ih ih' =>
    intro f st
    by_cases hs : sel i = true
    · simp only [wp, hs, ite_true]
      exact ih' f st
    · simp only [wp, hs]
      exact ih f st

end Wp

/-! ## Weights of tapes -/

section Weights

variable [CommRing K]

theorem prod_update_eq {ι β : Type*} [Fintype ι] [DecidableEq ι] (L : ι → β → K) (g : ι → β)
    (j : ι) (b : β) :
    ∏ i, L i (Function.update g j b i) = L j b * ∏ i ∈ Finset.univ.erase j, L i (g i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem prod_eq_mul_erase {ι β : Type*} [Fintype ι] [DecidableEq ι] (L : ι → β → K) (g : ι → β)
    (j : ι) : ∏ i, L i (g i) = L j (g j) * ∏ i ∈ Finset.univ.erase j, L i (g i) :=
  (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm

variable [Fintype Val] [DecidableEq Val]

/-- The weight of a tape: the cells are independent. -/
def tapeWeight (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym) (ω : Tape n m Val) : K :=
  ∏ d, tapeLaw (I.kern (sym d)) (ω d)

/-- Exchanging one entry of one cell with a value `v`. -/
theorem tapeWeight_swap (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym)
    (ω : Tape n m Val) (c : Fin n) (u : Fin m → Option Val) (v : Val) :
    tapeWeight I sym (Function.update ω c (Function.update (ω c) u v)) * I.kern (sym c) u (ω c u)
      = tapeWeight I sym ω * I.kern (sym c) u v := by
  have h₁ : tapeWeight I sym (Function.update ω c (Function.update (ω c) u v))
      = tapeLaw (I.kern (sym c)) (Function.update (ω c) u v)
        * ∏ d ∈ Finset.univ.erase c, tapeLaw (I.kern (sym d)) (ω d) :=
    prod_update_eq (fun d => tapeLaw (I.kern (sym d))) ω c _
  have h₂ : tapeWeight I sym ω
      = tapeLaw (I.kern (sym c)) (ω c)
        * ∏ d ∈ Finset.univ.erase c, tapeLaw (I.kern (sym d)) (ω d) :=
    prod_eq_mul_erase (fun d => tapeLaw (I.kern (sym d))) ω c
  have h₃ : tapeLaw (I.kern (sym c)) (Function.update (ω c) u v)
      = I.kern (sym c) u v * ∏ u' ∈ Finset.univ.erase u, I.kern (sym c) u' (ω c u') :=
    prod_update_eq (I.kern (sym c)) (ω c) u v
  have h₄ : tapeLaw (I.kern (sym c)) (ω c)
      = I.kern (sym c) u (ω c u) * ∏ u' ∈ Finset.univ.erase u, I.kern (sym c) u' (ω c u') :=
    prod_eq_mul_erase (I.kern (sym c)) (ω c) u
  rw [h₁, h₂, h₃, h₄]
  ring

theorem sum_tapeLaw (k : (Fin m → Option Val) → Val → K) (hk : ∀ u, ∑ v, k u v = 1) :
    ∑ w : (Fin m → Option Val) → Val, tapeLaw k w = 1 := by
  have h := Fintype.prod_sum (fun (u : Fin m → Option Val) (v : Val) => k u v)
  unfold tapeLaw
  rw [← h]
  simp [hk]

theorem sum_tapeWeight (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym)
    (hnorm : ∀ f u, ∑ v, I.kern f u v = 1) : ∑ ω : Tape n m Val, tapeWeight I sym ω = 1 := by
  have h := Fintype.prod_sum
    (fun (d : Fin n) (w : (Fin m → Option Val) → Val) => tapeLaw (I.kern (sym d)) w)
  unfold tapeWeight
  rw [← h]
  simp [sum_tapeLaw _ (hnorm _)]

/-- One draw: the entry of the tape that the draw reads can be replaced by a fresh sample from
the kernel, when nothing else depends on the cell. -/
theorem sum_tape_draw (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym) (c : Fin n)
    (u : Fin m → Option Val) (hk : ∑ v, I.kern (sym c) u v = 1) (G : Tape n m Val → Val → K)
    (hG : ∀ ω w v, G (Function.update ω c w) v = G ω v) :
    ∑ ω : Tape n m Val, tapeWeight I sym ω * G ω (ω c u)
      = ∑ ω : Tape n m Val, tapeWeight I sym ω * ∑ v, I.kern (sym c) u v * G ω v := by
  let e : Tape n m Val × Val → Tape n m Val × Val :=
    fun p => (Function.update p.1 c (Function.update (p.1 c) u p.2), p.1 c u)
  have he : Function.Involutive e := by
    rintro ⟨ω, v⟩
    simp [e]
  calc ∑ ω : Tape n m Val, tapeWeight I sym ω * G ω (ω c u)
      = ∑ ω : Tape n m Val, ∑ v : Val,
          tapeWeight I sym ω * I.kern (sym c) u v * G ω (ω c u) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hk, mul_one]
    _ = ∑ p : Tape n m Val × Val,
          tapeWeight I sym p.1 * I.kern (sym c) u p.2 * G p.1 (p.1 c u) :=
        (Fintype.sum_prod_type'
          (fun (ω : Tape n m Val) (v : Val) =>
            tapeWeight I sym ω * I.kern (sym c) u v * G ω (ω c u))).symm
    _ = ∑ p : Tape n m Val × Val,
          tapeWeight I sym (e p).1 * I.kern (sym c) u (e p).2 * G (e p).1 ((e p).1 c u) :=
        (Equiv.sum_comp he.toPerm
          (fun p : Tape n m Val × Val =>
            tapeWeight I sym p.1 * I.kern (sym c) u p.2 * G p.1 (p.1 c u))).symm
    _ = ∑ p : Tape n m Val × Val, tapeWeight I sym p.1 * I.kern (sym c) u p.2 * G p.1 p.2 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        obtain ⟨ω, v⟩ := p
        show tapeWeight I sym (Function.update ω c (Function.update (ω c) u v))
              * I.kern (sym c) u (ω c u)
              * G (Function.update ω c (Function.update (ω c) u v))
                  (Function.update ω c (Function.update (ω c) u v) c u)
            = tapeWeight I sym ω * I.kern (sym c) u v * G ω v
        rw [Function.update_self, Function.update_self, hG, tapeWeight_swap]
    _ = ∑ ω : Tape n m Val, ∑ v : Val, tapeWeight I sym ω * I.kern (sym c) u v * G ω v :=
        Fintype.sum_prod_type'
          (fun (ω : Tape n m Val) (v : Val) => tapeWeight I sym ω * I.kern (sym c) u v * G ω v)
    _ = ∑ ω : Tape n m Val, tapeWeight I sym ω * ∑ v, I.kern (sym c) u v * G ω v := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => mul_assoc _ _ _

end Weights

/-! ## Adequacy -/

section Adequacy

variable [DecidableEq Var] [Fintype Val] [DecidableEq Val] [CommRing K]

/-- **Adequacy.** Let the kernels be normalized and let no cell be drawn twice in a run of `c`.
For a continuation `g` that does not depend on the cells of `c`, the tape average of `g` after the
run of `c` is the tape average of the expectation semantics of `c`. -/
theorem sum_tape_run_eq_wp (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym)
    (hnorm : ∀ f u, ∑ v, I.kern f u v = 1) (cp : Fin n → Bool) (sel : Rep → Bool)
    (c : Cmd n Var Fn Pd Rep) :
    Once c → ∀ g : Tape n m Val → (Var → Val) → K,
      (∀ ω ω' st, (∀ d, d ∉ cells c → ω d = ω' d) → g ω st = g ω' st) → ∀ st : Var → Val,
      ∑ ω : Tape n m Val, tapeWeight I sym ω * g ω (run I ω cp sel c st)
        = ∑ ω : Tape n m Val, tapeWeight I sym ω * wp I sym cp sel c (g ω) st := by
  induction c with
  | skip => intro _ g _ st; rfl
  | assign x e r => intro _ g _ st; rfl
  | draw c x a =>
    intro _ g hg st
    simp only [run, wp]
    exact sum_tape_draw I sym c (key m (a.map st)) (hnorm _ _)
      (fun ω v => g ω (Function.update st x v))
      (fun ω w v => hg _ _ _ fun d hd =>
        Function.update_of_ne (by simpa [cells] using hd) _ _)
  | msite c y x a =>
    intro _ g hg st
    by_cases hc : cp c = true
    · simp only [run, wp, hc, ite_true]
    · have hc' : cp c = false := by simpa using hc
      simp only [run, wp, hc', Bool.false_eq_true, ite_false]
      exact sum_tape_draw I sym c (key m (a.map st)) (hnorm _ _)
        (fun ω v => g ω (Function.update st y v))
        (fun ω w v => hg _ _ _ fun d hd =>
          Function.update_of_ne (by simpa [cells] using hd) _ _)
  | seq c₁ c₂ ih₁ ih₂ =>
    intro hOnce g hg st
    obtain ⟨o₁, o₂, hdisj⟩ := hOnce
    have s₁ := ih₁ o₁ (fun ω st' => g ω (run I ω cp sel c₂ st')) (by
      intro ω ω' st' h
      have hrun : run I ω cp sel c₂ st' = run I ω' cp sel c₂ st' :=
        run_congr_cells I cp sel c₂ ω ω' st' fun d hd =>
          h d (Finset.disjoint_right.mp hdisj hd)
      show g ω (run I ω cp sel c₂ st') = g ω' (run I ω' cp sel c₂ st')
      rw [hrun]
      exact hg ω ω' _ fun d hd => h d fun hd₁ => hd (by simp [cells, hd₁])) st
    have s₂ : (fun st' => ∑ ω : Tape n m Val, tapeWeight I sym ω * g ω (run I ω cp sel c₂ st'))
        = fun st' => ∑ ω : Tape n m Val, tapeWeight I sym ω * wp I sym cp sel c₂ (g ω) st' :=
      funext fun st' => ih₂ o₂ g
        (fun ω ω' st'' h => hg ω ω' st'' fun d hd => h d fun hd₂ => hd (by simp [cells, hd₂]))
        st'
    calc ∑ ω : Tape n m Val, tapeWeight I sym ω * g ω (run I ω cp sel (Cmd.seq c₁ c₂) st)
        = ∑ ω : Tape n m Val, tapeWeight I sym ω
            * wp I sym cp sel c₁ (fun st' => g ω (run I ω cp sel c₂ st')) st := s₁
      _ = wp I sym cp sel c₁
            (fun st' => ∑ ω : Tape n m Val, tapeWeight I sym ω * g ω (run I ω cp sel c₂ st'))
            st :=
          (wp_sum I sym cp sel (fun ω : Tape n m Val => tapeWeight I sym ω) c₁
            (fun ω st' => g ω (run I ω cp sel c₂ st')) st).symm
      _ = wp I sym cp sel c₁
            (fun st' => ∑ ω : Tape n m Val, tapeWeight I sym ω * wp I sym cp sel c₂ (g ω) st')
            st := by rw [s₂]
      _ = ∑ ω : Tape n m Val, tapeWeight I sym ω
            * wp I sym cp sel (Cmd.seq c₁ c₂) (g ω) st :=
          wp_sum I sym cp sel (fun ω : Tape n m Val => tapeWeight I sym ω) c₁
            (fun ω => wp I sym cp sel c₂ (g ω)) st
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro hOnce g hg st
    obtain ⟨o₁, o₂⟩ := hOnce
    by_cases ht : I.tst p (r.map st) = true
    · simp only [run, wp, ht, ite_true]
      exact ih₁ o₁ g
        (fun ω ω' st' h => hg ω ω' st' fun d hd => h d fun hd₁ => hd (by simp [cells, hd₁])) st
    · simp only [run, wp, ht]
      exact ih₂ o₂ g
        (fun ω ω' st' h => hg ω ω' st' fun d hd => h d fun hd₂ => hd (by simp [cells, hd₂])) st
  | rsite i c c' ih ih' =>
    intro hOnce g hg st
    obtain ⟨o₁, o₂⟩ := hOnce
    by_cases hs : sel i = true
    · simp only [run, wp, hs, ite_true]
      exact ih' o₂ g
        (fun ω ω' st' h => hg ω ω' st' fun d hd => h d fun hd₂ => hd (by simp [cells, hd₂])) st
    · simp only [run, wp, hs]
      exact ih o₁ g
        (fun ω ω' st' h => hg ω ω' st' fun d hd => h d fun hd₁ => hd (by simp [cells, hd₁])) st

variable [DecidableEq Rep]

/-- For normalized kernels and a scheme that draws no cell twice, the value under a plan is the
expectation of the observable in the expectation semantics of the plan. -/
theorem value_eq_wp (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym)
    (hnorm : ∀ f u, ∑ v, I.kern f u v = 1) (obs : List Val → K) (rE : List Var)
    (P : Cmd n Var Fn Pd Rep) (hOnce : Once P) (τ : Finset (Fin n ⊕ Rep)) :
    value I sym obs rE P τ
      = wp I sym (cpOf τ) (selOf τ) P (fun st => obs (rE.map st)) I.init := by
  have h := sum_tape_run_eq_wp I sym hnorm (cpOf τ) (selOf τ) P hOnce
    (fun _ st => obs (rE.map st)) (fun _ _ _ _ => rfl) I.init
  show ∑ ω : Tape n m Val, tapeWeight I sym ω
      * obs (rE.map (run I ω (cpOf τ) (selOf τ) P I.init)) = _
  rw [h, ← Finset.sum_mul, sum_tapeWeight I sym hnorm, one_mul]

/-- **Soundness (Theorem 5.2).** Let `σ` be a set of sites of the scheme `(P, obs(rE))`, in which
no cell is drawn twice, and let the kernels of `I` be normalized. Suppose that the root of every
reuse site of `σ` has a smaller cell index and the same kernel symbol, and that every reuse site
of `P|σ` is valid. If no path of `P|σ` supports `σ`, then the interaction of `σ` is zero: the
Möbius coefficient at `σ` of the expectation of the observable under a plan, in the semantics in
which every executed draw samples from its kernel. -/
theorem soundness (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym) (par : Fin n → Fin n)
    (hnorm : ∀ f u, ∑ v, I.kern f u v = 1) (obs : List Val → K) (rE : List Var)
    (P : Cmd n Var Fn Pd Rep) (hOnce : Once P) (σ : Finset (Fin n ⊕ Rep))
    (hpar : ∀ c, Sum.inl c ∈ σ → par c < c)
    (hsym : ∀ c, Sum.inl c ∈ σ → sym (par c) = sym c)
    (hval : Valid par (mcells σ) (restrict σ P) (fun _ _ _ => False))
    (hH : ¬Supported par rE P σ) :
    mobius (fun τ => wp I sym (cpOf τ) (selOf τ) P (fun st => obs (rE.map st)) I.init) σ = 0 :=
  (mobius_congr fun τ _ => (value_eq_wp I sym hnorm obs rE P hOnce τ).symm).trans
    (soundness_tape I sym par obs rE P σ hpar hsym hval hH)

/-- Soundness in the form of the proofs document: a nonempty `σ` outside `H` has interaction
zero. -/
theorem soundness_of_not_InH (I : Interp m Var Val Fn Pd Sym K) (sym : Fin n → Sym)
    (par : Fin n → Fin n) (hnorm : ∀ f u, ∑ v, I.kern f u v = 1) (obs : List Val → K)
    (rE : List Var) (P : Cmd n Var Fn Pd Rep) (hOnce : Once P) (σ : Finset (Fin n ⊕ Rep))
    (hpar : ∀ c, Sum.inl c ∈ σ → par c < c)
    (hsym : ∀ c, Sum.inl c ∈ σ → sym (par c) = sym c)
    (hval : Valid par (mcells σ) (restrict σ P) (fun _ _ _ => False))
    (hne : σ.Nonempty) (hH : ¬InH par rE P σ) :
    mobius (fun τ => wp I sym (cpOf τ) (selOf τ) P (fun st => obs (rE.map st)) I.init) σ = 0 :=
  soundness I sym par hnorm obs rE P hOnce σ hpar hsym hval fun h => hH ⟨hne, h⟩

end Adequacy

end Interactions
