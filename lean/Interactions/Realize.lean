import Interactions.Witness

/-!
# The witness runs are runs of an interpretation

`Witness.lean` defines the witness runs by recursion on the command, with the reference values at
hand at every statement. Here they are realized by an interpretation of the symbols.

* `look sym c π st' D`: for every plain symbol of `c`, what its statement or test does on `π`
  (`Info`): whether it is on `π`, and the tuple of values that it reads on the reference run.
* `mkI m info T t`: the interpretation built from such a table, the set `T` of switches and the
  coin weight `t`. An assignment returns the good value of its symbol on its reference inputs
  and the bad value otherwise. A relevant test of `π` takes the arm of `π` iff it is in `T` and
  reads its reference inputs. Every other test is constant. A kernel returns, on its reference
  arguments, the good value with weight `t` and the bad value with weight `1 - t`; on other
  arguments, and for symbols off `π`, it returns the bad value.
* `tapeOf m info sym b`: the tape determined by one bit per cell.
* `ValidS`: validity of reuse sites under the same-sequence rule (Definition 1.3).
* `run_eq_wrun`: the run of `mkI` on `tapeOf b` is the witness run with bits `b`.
-/

namespace Interactions

variable {n m : ℕ} {Var Fn Pd Sym Rep : Type}

/-- What a symbol does on the path: a side (for tests) and the reference inputs, if any. -/
abbrev Info (Fn Pd Sym : Type) : Type := Bool × Option (List (WVal Fn Pd Sym))

/-- Two lists of the same length at most `m` with the same key are equal. -/
theorem key_inj {Val : Type} {l l' : List Val} (hlen : l.length = l'.length)
    (hm : l.length ≤ m) (h : key m l = key m l') : l = l' := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < m
  · exact congrFun h ⟨i, hi⟩
  · have h1 : l.length ≤ i := by omega
    have h2 : l'.length ≤ i := by omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-! ## Same-sequence validity, argument bounds, site indices -/

section Syntax

variable [DecidableEq Var]

/-- Validity of reuse sites under the same-sequence rule: as `Valid`, but no fact enters the
arms of a compound. A reuse site and its root are then items of one sequence. -/
def ValidS (par : Fin n → Fin n) (S : Finset (Fin n)) :
    Cmd n Var Fn Pd Rep → Avail n Var → Prop
  | .skip, _ => True
  | .assign _ _ _, _ => True
  | .draw c _ _, _ => c ∉ S
  | .msite c _ x a, A => A x (par c) a
  | .seq c₁ c₂, A => ValidS par S c₁ A ∧ ValidS par S c₂ (post c₁ A)
  | .ite _ _ c₁ c₂, _ =>
      ValidS par S c₁ (fun _ _ _ => False) ∧ ValidS par S c₂ (fun _ _ _ => False)
  | .rsite _ c c', _ =>
      ValidS par S c (fun _ _ _ => False) ∧ ValidS par S c' (fun _ _ _ => False)

theorem post_mono (c : Cmd n Var Fn Pd Rep) :
    ∀ {A A' : Avail n Var}, (∀ x d a, A x d a → A' x d a) →
      ∀ x d a, post c A x d a → post c A' x d a := by
  induction c with
  | skip => intro A A' h; exact h
  | assign x e r =>
    intro A A' h y d a hy
    exact ⟨h y d a hy.1, hy.2⟩
  | draw c x a =>
    intro A A' h y d a' hy
    rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr ⟨h y d a' hy.1, hy.2⟩
  | msite c y x a =>
    intro A A' h z d a' hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr ⟨h z d a' hz.1, hz.2⟩
  | seq c₁ c₂ ih₁ ih₂ => intro A A' h; exact ih₂ (ih₁ h)
  | ite p r c₁ c₂ _ _ =>
    intro A A' h y d a hy
    exact ⟨h y d a hy.1, hy.2⟩
  | rsite i c c' _ _ =>
    intro A A' h y d a hy
    exact ⟨h y d a hy.1, hy.2⟩

theorem Valid.mono (par : Fin n → Fin n) (S : Finset (Fin n)) (c : Cmd n Var Fn Pd Rep) :
    ∀ {A A' : Avail n Var}, (∀ x d a, A x d a → A' x d a) → Valid par S c A →
      Valid par S c A' := by
  induction c with
  | skip => intro A A' _ h; exact h
  | assign x e r => intro A A' _ h; exact h
  | draw c x a => intro A A' _ h; exact h
  | msite c y x a => intro A A' h hv; exact h _ _ _ hv
  | seq c₁ c₂ ih₁ ih₂ => intro A A' h hv; exact ⟨ih₁ h hv.1, ih₂ (post_mono c₁ h) hv.2⟩
  | ite p r c₁ c₂ ih₁ ih₂ => intro A A' h hv; exact ⟨ih₁ h hv.1, ih₂ h hv.2⟩
  | rsite i c c' ih ih' => intro A A' h hv; exact ⟨ih h hv.1, ih' h hv.2⟩

/-- Same-sequence validity implies the validity used by the tape lemma. -/
theorem ValidS.valid (par : Fin n → Fin n) (S : Finset (Fin n)) (c : Cmd n Var Fn Pd Rep) :
    ∀ {A : Avail n Var}, ValidS par S c A → Valid par S c A := by
  induction c with
  | skip => intro A h; exact h
  | assign x e r => intro A h; exact h
  | draw c x a => intro A h; exact h
  | msite c y x a => intro A h; exact h
  | seq c₁ c₂ ih₁ ih₂ => intro A h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro A h
    exact ⟨Valid.mono par S c₁ (fun _ _ _ hf => hf.elim) (ih₁ h.1),
      Valid.mono par S c₂ (fun _ _ _ hf => hf.elim) (ih₂ h.2)⟩
  | rsite i c c' ih ih' =>
    intro A h
    exact ⟨Valid.mono par S c (fun _ _ _ hf => hf.elim) (ih h.1),
      Valid.mono par S c' (fun _ _ _ hf => hf.elim) (ih' h.2)⟩

omit [DecidableEq Var] in
/-- Every draw has at most `m` arguments. -/
def ArgsLe (m : ℕ) : Cmd n Var Fn Pd Rep → Prop
  | .draw _ _ a => a.length ≤ m
  | .msite _ _ _ a => a.length ≤ m
  | .seq c₁ c₂ => ArgsLe m c₁ ∧ ArgsLe m c₂
  | .ite _ _ c₁ c₂ => ArgsLe m c₁ ∧ ArgsLe m c₂
  | .rsite _ c c' => ArgsLe m c ∧ ArgsLe m c'
  | _ => True

variable [DecidableEq Rep]

omit [DecidableEq Var] in
/-- The indices of the replacement sites of a command. -/
def rsIdx : Cmd n Var Fn Pd Rep → Finset Rep
  | .seq c₁ c₂ => rsIdx c₁ ∪ rsIdx c₂
  | .ite _ _ c₁ c₂ => rsIdx c₁ ∪ rsIdx c₂
  | .rsite i c c' => insert i (rsIdx c ∪ rsIdx c')
  | _ => ∅

omit [DecidableEq Var] [DecidableEq Rep] in
/-- The child cells of the reuse sites of a command. -/
def siteCells : Cmd n Var Fn Pd Rep → Finset (Fin n)
  | .msite c _ _ _ => {c}
  | .seq c₁ c₂ => siteCells c₁ ∪ siteCells c₂
  | .ite _ _ c₁ c₂ => siteCells c₁ ∪ siteCells c₂
  | .rsite _ c c' => siteCells c ∪ siteCells c'
  | _ => ∅

omit [DecidableEq Var] in
theorem rS_mem_swAll [DecidableEq Pd] (c : Cmd n Var Fn Pd Rep) :
    ∀ i, i ∈ rsIdx c → (rS i : Sw n Pd Rep) ∈ swAll c := by
  induction c with
  | skip => intro i h; simp [rsIdx] at h
  | assign x e r => intro i h; simp [rsIdx] at h
  | draw c x a => intro i h; simp [rsIdx] at h
  | msite c y x a => intro i h; simp [rsIdx] at h
  | seq c₁ c₂ ih₁ ih₂ =>
    intro i h
    simp only [rsIdx, Finset.mem_union] at h
    simp only [swAll, Finset.mem_union]
    exact h.imp (ih₁ i) (ih₂ i)
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro i h
    simp only [rsIdx, Finset.mem_union] at h
    simp only [swAll, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (h.imp (ih₁ i) (ih₂ i))
  | rsite j c c' ih ih' =>
    intro i h
    simp only [rsIdx, Finset.mem_insert, Finset.mem_union] at h
    simp only [swAll, Finset.mem_insert, Finset.mem_union]
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (h.imp (ih i) (ih' i))

end Syntax

/-! ## The table of a path -/

section Table

variable [DecidableEq Var] [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym]
  [DecidableEq Rep]

/-- The table of a part that the path does not enter: its tests are constant along the given
path, and nothing else is recorded. -/
def lookOff (sym : Fin n → Sym) :
    Cmd n Var Fn Pd Rep → Pth → Symb Fn Pd Sym → Info Fn Pd Sym
  | .seq c₁ c₂, π => fun s =>
      if s ∈ psyms sym c₁ then lookOff sym c₁ π.fst s else lookOff sym c₂ π.snd s
  | .ite p _ c₁ c₂, π => fun s =>
      if s = pdS p then (π.side, none)
      else if π.side then lookOff sym c₁ π.on s else lookOff sym c₂ π.on s
  | .rsite _ c c', π => fun s =>
      if π.side then lookOff sym c' π.on s else lookOff sym c π.on s
  | _, _ => fun _ => (false, none)

/-- The table of the path `π` through `c` with reference state `st'` at its start and demand
`D` at its end. -/
def look (sym : Fin n → Sym) :
    Cmd n Var Fn Pd Rep → Pth → (Var → WVal Fn Pd Sym) → Finset Var →
      Symb Fn Pd Sym → Info Fn Pd Sym
  | .skip, _, _, _ => fun _ => (false, none)
  | .assign _ e r, _, st', _ => fun s =>
      if s = fnS e then (true, some (r.map st')) else (false, none)
  | .draw c _ a, _, st', _ => fun s =>
      if s = kS (sym c) then (true, some (a.map st')) else (false, none)
  | .msite _ _ _ _, _, _, _ => fun _ => (false, none)
  | .seq c₁ c₂, π, st', D => fun s =>
      if s ∈ psyms sym c₁ then look sym c₁ π.fst st' (dem c₂ π.snd D) s
      else look sym c₂ π.snd (ref sym c₁ π.fst st') D s
  | .ite p r c₁ c₂, π, st', D => fun s =>
      if s = pdS p then
        (π.side, if Disjoint (writes c₁ ∪ writes c₂) D then none else some (r.map st'))
      else if π.side then
        (if s ∈ psyms sym c₁ then look sym c₁ π.on st' D s else lookOff sym c₂ (steer c₂ D) s)
      else
        (if s ∈ psyms sym c₂ then look sym c₂ π.on st' D s else lookOff sym c₁ (steer c₁ D) s)
  | .rsite _ c c', π, st', D => fun s =>
      if π.side then
        (if s ∈ psyms sym c' then look sym c' π.on st' D s else lookOff sym c (steer c D) s)
      else
        (if s ∈ psyms sym c then look sym c π.on st' D s else lookOff sym c' (steer c' D) s)

omit [DecidableEq Var] [DecidableEq Rep] in
/-- A table of a part off the path records no reference inputs. -/
theorem lookOff_snd (sym : Fin n → Sym) (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (s : Symb Fn Pd Sym), (lookOff sym c π s).2 = none := by
  induction c with
  | skip => intro π s; rfl
  | assign x e r => intro π s; rfl
  | draw c x a => intro π s; rfl
  | msite c y x a => intro π s; rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π s
    simp only [lookOff]
    split
    · exact ih₁ _ _
    · exact ih₂ _ _
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π s
    simp only [lookOff]
    split
    · rfl
    · split
      · exact ih₁ _ _
      · exact ih₂ _ _
  | rsite i c c' ih ih' =>
    intro π s
    simp only [lookOff]
    split
    · exact ih' _ _
    · exact ih _ _

/-! ## The interpretation of a table -/

/-- The key on which the kernel of `f` is live, if any. -/
def liveKey (m : ℕ) (info : Symb Fn Pd Sym → Info Fn Pd Sym) (f : Sym) :
    Option (Fin m → Option (WVal Fn Pd Sym)) :=
  ((info (kS f)).2).map (key m)

/-- The interpretation of a table `info`, a set of switches `T` and a coin weight `t`. -/
def mkI (m : ℕ) (info : Symb Fn Pd Sym → Info Fn Pd Sym) (T : Finset (Sw n Pd Rep)) (t : ℚ) :
    Interp m Var (WVal Fn Pd Sym) Fn Pd Sym ℚ where
  init := fun _ => vStart
  fn := fun e vals => if (info (fnS e)).2 = some vals then vGood (fnS e) else vBad
  tst := fun p vals =>
    match (info (pdS p)).2 with
    | some ex => if gS p ∈ T ∧ vals = ex then (info (pdS p)).1 else !(info (pdS p)).1
    | none => (info (pdS p)).1
  kern := fun f u v =>
    if liveKey m info f = some u then
      (if v = vGood (kS f) then t else if v = vBad then 1 - t else 0)
    else (if v = vBad then 1 else 0)

/-- The value of one cell of the tape, for a bit `β`. -/
def cellTape (m : ℕ) (info : Symb Fn Pd Sym → Info Fn Pd Sym) (f : Sym) (β : Bool) :
    (Fin m → Option (WVal Fn Pd Sym)) → WVal Fn Pd Sym :=
  fun u => if liveKey m info f = some u ∧ β = true then vGood (kS f) else vBad

/-- The tape of a vector of bits. -/
def tapeOf (m : ℕ) (info : Symb Fn Pd Sym → Info Fn Pd Sym) (sym : Fin n → Sym)
    (b : Fin n → Bool) : Tape n m (WVal Fn Pd Sym) :=
  fun c => cellTape m info (sym c) (b c)

omit [DecidableEq Var] [DecidableEq Rep] in
theorem tapeOf_none {info : Symb Fn Pd Sym → Info Fn Pd Sym} {sym : Fin n → Sym} {c : Fin n}
    (h : (info (kS (sym c))).2 = none) (b : Fin n → Bool)
    (u : Fin m → Option (WVal Fn Pd Sym)) : tapeOf m info sym b c u = vBad := by
  simp [tapeOf, cellTape, liveKey, h]

omit [DecidableEq Var] [DecidableEq Rep] in
/-- A draw on the path: good iff it reads its reference arguments and its bit is one. -/
theorem tapeOf_some {info : Symb Fn Pd Sym → Info Fn Pd Sym} {sym : Fin n → Sym} {c : Fin n}
    {a : List Var} {st' : Var → WVal Fn Pd Sym}
    (h : (info (kS (sym c))).2 = some (a.map st')) (hlen : a.length ≤ m) (b : Fin n → Bool)
    (st : Var → WVal Fn Pd Sym) :
    tapeOf m info sym b c (key m (a.map st))
      = if a.map st = a.map st' ∧ b c = true then vGood (kS (sym c)) else vBad := by
  have hk : key m (a.map st') = key m (a.map st) ↔ a.map st = a.map st' :=
    ⟨fun hkey => (key_inj (by simp) (by simpa using hlen) hkey).symm, fun he => by rw [he]⟩
  simp only [tapeOf, cellTape, liveKey, h, Option.map_some, Option.some.injEq, hk]

omit [DecidableEq Var] in
theorem mkI_tst_none {info : Symb Fn Pd Sym → Info Fn Pd Sym} {p : Pd}
    (h : (info (pdS p)).2 = none) (T : Finset (Sw n Pd Rep)) (t : ℚ)
    (vals : List (WVal Fn Pd Sym)) :
    (mkI (Var := Var) m info T t).tst p vals = (info (pdS p)).1 := by
  simp [mkI, h]

omit [DecidableEq Var] in
theorem mkI_tst_some {info : Symb Fn Pd Sym → Info Fn Pd Sym} {p : Pd}
    {ex : List (WVal Fn Pd Sym)} (h : (info (pdS p)).2 = some ex) (T : Finset (Sw n Pd Rep))
    (t : ℚ) (vals : List (WVal Fn Pd Sym)) :
    (mkI (Var := Var) m info T t).tst p vals
      = if gS p ∈ T ∧ vals = ex then (info (pdS p)).1 else !(info (pdS p)).1 := by
  simp [mkI, h]

/-! ## Realization off the path -/

/-- A part that the path does not enter runs as `offrun`. -/
theorem run_eq_offrun (sym : Fin n → Sym) (par : Fin n → Fin n) (S : Finset (Fin n))
    (info : Symb Fn Pd Sym → Info Fn Pd Sym) (T : Finset (Sw n Pd Rep)) (t : ℚ)
    (b : Fin n → Bool) (sel : Rep → Bool) (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (st : Var → WVal Fn Pd Sym) (A : Avail n Var),
      Lin sym c → ValidS par S c A → (∀ d ∈ siteCells c, sym (par d) = sym d) →
      (∀ s ∈ psyms sym c, info s = lookOff sym c π s) → rsIdx c = ∅ →
      (∀ x d a, A x d a → (info (kS (sym d))).2 = none) →
      run (mkI m info T t) (tapeOf m info sym b) (fun _ => false) sel c st = offrun c π st ∧
        ∀ x d a, post c A x d a → (info (kS (sym d))).2 = none := by
  induction c with
  | skip => intro π st A _ _ _ _ _ hk; exact ⟨rfl, hk⟩
  | assign x e r =>
    intro π st A _ _ _ hag _ hk
    have hi : (info (fnS e)).2 = none := by
      rw [hag (fnS e) (by simp [psyms])]; rfl
    refine ⟨?_, fun y d a hy => hk y d a hy.1⟩
    simp [run, offrun, mkI, hi]
  | draw c x a =>
    intro π st A _ _ _ hag _ hk
    have hi : (info (kS (sym c))).2 = none := by
      rw [hag (kS (sym c)) (by simp [psyms])]; rfl
    refine ⟨?_, ?_⟩
    · simp only [run, offrun, tapeOf_none hi]
    · rintro y d a' (⟨-, hd, -, -⟩ | hy)
      · rw [hd]; exact hi
      · exact hk y d a' hy.1
  | msite c y x a =>
    intro π st A _ hval hsym _ _ hk
    have hi : (info (kS (sym c))).2 = none := by
      rw [← hsym c (by simp [siteCells])]
      exact hk x (par c) a hval
    refine ⟨?_, ?_⟩
    · simp only [run, offrun, tapeOf_none hi, Bool.false_eq_true, ite_false]
    · rintro z d a' (⟨-, hd, -, -⟩ | hz)
      · rw [hd]; exact hi
      · exact hk z d a' hz.1
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π st A hlin hval hsym hag hrs hk
    obtain ⟨l₁, l₂, hps, -, -⟩ := hlin
    simp only [rsIdx, Finset.union_eq_empty] at hrs
    obtain ⟨e₁, k₁⟩ := ih₁ π.fst st A l₁ hval.1
      (fun d hd => hsym d (by simp [siteCells, hd]))
      (fun s hs => by
        rw [hag s (by simp [psyms, hs])]
        simp only [lookOff]
        rw [ite_eq_left hs])
      hrs.1 hk
    obtain ⟨e₂, k₂⟩ := ih₂ π.snd (offrun c₁ π.fst st) (post c₁ A) l₂ hval.2
      (fun d hd => hsym d (by simp [siteCells, hd]))
      (fun s hs => by
        rw [hag s (by simp [psyms, hs])]
        simp only [lookOff]
        rw [ite_eq_right (Finset.disjoint_right.mp hps hs)])
      hrs.2 k₁
    refine ⟨?_, k₂⟩
    simp only [run, offrun]
    rw [e₁, e₂]
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π st A hlin hval hsym hag hrs hk
    obtain ⟨l₁, l₂, -, hp₁, hp₂, -, -, -⟩ := hlin
    simp only [rsIdx, Finset.union_eq_empty] at hrs
    have hi : info (pdS p) = (π.side, none) := by
      rw [hag (pdS p) (by simp [psyms])]
      simp only [lookOff, ↓reduceIte]
    have htst : ∀ vals, (mkI (Var := Var) m info T t).tst p vals = π.side := fun vals => by
      rw [mkI_tst_none (by rw [hi]) T t vals, hi]
    refine ⟨?_, fun y d a hy => hk y d a hy.1⟩
    simp only [run, offrun, htst]
    by_cases hs : π.side = true
    · simp only [hs, ite_true]
      refine (ih₁ π.on st (fun _ _ _ => False) l₁ hval.1
        (fun d hd => hsym d (by simp [siteCells, hd])) (fun s hs' => ?_) hrs.1
        (fun _ _ _ hf => hf.elim)).1
      have hne : s ≠ pdS p := fun e => hp₁ (e ▸ hs')
      rw [hag s (by simp [psyms, hs'])]
      simp only [lookOff, hne, hs, ↓reduceIte]
    · have hs' : π.side = false := by simpa using hs
      simp only [hs', Bool.false_eq_true, ite_false]
      refine (ih₂ π.on st (fun _ _ _ => False) l₂ hval.2
        (fun d hd => hsym d (by simp [siteCells, hd])) (fun s hs'' => ?_) hrs.2
        (fun _ _ _ hf => hf.elim)).1
      have hne : s ≠ pdS p := fun e => hp₂ (e ▸ hs'')
      rw [hag s (by simp [psyms, hs''])]
      simp only [lookOff, hne, hs', Bool.false_eq_true, ↓reduceIte]
  | rsite i c c' _ _ =>
    intro π st A _ _ _ _ hrs _
    simp [rsIdx] at hrs

/-! ## Realization on the path -/

omit [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
theorem map_update_of_forall_ne {α : Type} (st : Var → α) (x : Var) (val : α) {a : List Var}
    (h : ∀ v ∈ a, v ≠ x) : a.map (Function.update st x val) = a.map st :=
  List.map_congr_left fun v hv => Function.update_of_ne (h v hv) _ _

omit [DecidableEq Var] [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
/-- The facts that survive a write keep their reference arguments. -/
theorem kinv_kill {info : Symb Fn Pd Sym → Info Fn Pd Sym} {sym : Fin n → Sym}
    {A : Avail n Var} {W : Finset Var} {st' st'' : Var → WVal Fn Pd Sym}
    (hk : ∀ x d a, A x d a → (info (kS (sym d))).2 = some (a.map st'))
    (hag : ∀ v, v ∉ W → st'' v = st' v) :
    ∀ x d a, kill W A x d a → (info (kS (sym d))).2 = some (a.map st'') := by
  rintro x d a ⟨hA, -, ha⟩
  rw [hk x d a hA, List.map_congr_left fun v hv => hag v (ha v hv)]

omit [DecidableEq Fn] [DecidableEq Pd] [DecidableEq Sym] [DecidableEq Rep] in
/-- The fact of a draw on the path records its reference arguments. -/
theorem kinv_gen {info : Symb Fn Pd Sym → Info Fn Pd Sym} {sym : Fin n → Sym}
    {A : Avail n Var} {c : Fin n} {x : Var} {a : List Var} {st' : Var → WVal Fn Pd Sym}
    (g : WVal Fn Pd Sym)
    (hk : ∀ x d a, A x d a → (info (kS (sym d))).2 = some (a.map st'))
    (hc : (info (kS (sym c))).2 = some (a.map st')) :
    ∀ y d a', gen c x a A y d a' →
      (info (kS (sym d))).2 = some (a'.map (Function.update st' x g)) := by
  rintro y d a' (⟨-, hd, ha', hx⟩ | hy)
  · rw [hd, ha', hc, map_update_of_forall_ne st' x g fun v hv e => hx (e ▸ hv)]
  · refine kinv_kill hk (fun v hv => ?_) y d a' hy
    have hvx : v ≠ x := by simpa using hv
    exact Function.update_of_ne hvx _ _

/-- **Realization.** Let `info` agree with the table of `π` on the plain symbols of the command,
let the replacement sites of the command be switches of `π`, and let the facts available at the
start record reference arguments. Then the run of the interpretation `mkI info T t` on the tape
of the bits `b` is the witness run. The second component is the invariant of the induction. -/
theorem run_eq_wrun (sym : Fin n → Sym) (par : Fin n → Fin n) (S : Finset (Fin n))
    (info : Symb Fn Pd Sym → Info Fn Pd Sym) (T : Finset (Sw n Pd Rep)) (t : ℚ)
    (b : Fin n → Bool) (c : Cmd n Var Fn Pd Rep) :
    ∀ (π : Pth) (st' : Var → WVal Fn Pd Sym) (D : Finset Var) (st : Var → WVal Fn Pd Sym)
      (A : Avail n Var),
      Lin sym c → ArgsLe m c → ValidS par S c A → (∀ d ∈ siteCells c, sym (par d) = sym d) →
      (∀ s ∈ psyms sym c, info s = look sym c π st' D s) →
      (∀ i ∈ rsIdx c, (rS i : Sw n Pd Rep) ∈ sw c π D) →
      (∀ x d a, A x d a → (info (kS (sym d))).2 = some (a.map st')) →
      run (mkI m info T t) (tapeOf m info sym b) (fun _ => false) (fun i => decide (rS i ∈ T))
            c st = wrun sym T b c π st' D st ∧
        ∀ x d a, post c A x d a →
          (info (kS (sym d))).2 = some (a.map (ref sym c π st')) := by
  induction c with
  | skip => intro π st' D st A _ _ _ _ _ _ hk; exact ⟨rfl, hk⟩
  | assign x e r =>
    intro π st' D st A _ _ _ _ hag _ hk
    have hi : (info (fnS e)).2 = some (r.map st') := by
      rw [hag (fnS e) (by simp [psyms])]
      simp [look]
    refine ⟨?_, ?_⟩
    · have hfn : (mkI (Var := Var) m info T t).fn e (r.map st)
          = if r.map st = r.map st' then vGood (fnS e) else vBad := by
        simp only [mkI, hi, Option.some.injEq]
        exact if_congr eq_comm rfl rfl
      simp only [run, wrun, hfn]
    · refine kinv_kill hk fun v hv => ?_
      have hvx : v ≠ x := by simpa using hv
      simp only [ref]
      exact Function.update_of_ne hvx _ _
  | draw c x a =>
    intro π st' D st A _ hargs _ _ hag _ hk
    have hi : (info (kS (sym c))).2 = some (a.map st') := by
      rw [hag (kS (sym c)) (by simp [psyms])]
      simp [look]
    refine ⟨?_, ?_⟩
    · simp only [run, wrun, tapeOf_some hi hargs]
    · simp only [post, ref]
      exact kinv_gen _ hk hi
  | msite c y x a =>
    intro π st' D st A _ hargs hval hsym _ _ hk
    have hi : (info (kS (sym c))).2 = some (a.map st') := by
      rw [← hsym c (by simp [siteCells])]
      exact hk x (par c) a hval
    refine ⟨?_, ?_⟩
    · simp only [run, wrun, tapeOf_some hi hargs, Bool.false_eq_true, ite_false]
    · simp only [post, ref]
      exact kinv_gen _ hk hi
  | seq c₁ c₂ ih₁ ih₂ =>
    intro π st' D st A hlin hargs hval hsym hag hcov hk
    obtain ⟨l₁, l₂, hps, -, hsw⟩ := hlin
    obtain ⟨e₁, k₁⟩ := ih₁ π.fst st' (dem c₂ π.snd D) st A l₁ hargs.1 hval.1
      (fun d hd => hsym d (by simp [siteCells, hd]))
      (fun s hs => by
        rw [hag s (by simp [psyms, hs])]
        simp only [look]
        rw [ite_eq_left hs])
      (fun i hi => by
        have h := hcov i (by simp [rsIdx, hi])
        simp only [sw, Finset.mem_union] at h
        rcases h with h | h
        · exact h
        · exact absurd (sw_subset_swAll c₂ _ _ h)
            (Finset.disjoint_left.mp hsw (rS_mem_swAll c₁ i hi)))
      hk
    obtain ⟨e₂, k₂⟩ := ih₂ π.snd (ref sym c₁ π.fst st') D
      (wrun sym T b c₁ π.fst st' (dem c₂ π.snd D) st) (post c₁ A) l₂ hargs.2 hval.2
      (fun d hd => hsym d (by simp [siteCells, hd]))
      (fun s hs => by
        rw [hag s (by simp [psyms, hs])]
        simp only [look]
        rw [ite_eq_right (Finset.disjoint_right.mp hps hs)])
      (fun i hi => by
        have h := hcov i (by simp [rsIdx, hi])
        simp only [sw, Finset.mem_union] at h
        rcases h with h | h
        · exact absurd (rS_mem_swAll c₂ i hi)
            (Finset.disjoint_left.mp hsw (sw_subset_swAll c₁ _ _ h))
        · exact h)
      k₁
    refine ⟨?_, k₂⟩
    simp only [run, wrun]
    rw [e₁, e₂]
  | ite p r c₁ c₂ ih₁ ih₂ =>
    intro π st' D st A hlin hargs hval hsym hag hcov hk
    obtain ⟨l₁, l₂, hps, hp₁, hp₂, -, -, hsw⟩ := hlin
    have hinv : ∀ x d a, post (Cmd.ite p r c₁ c₂) A x d a →
        (info (kS (sym d))).2 = some (a.map (ref sym (Cmd.ite p r c₁ c₂) π st')) := by
      refine kinv_kill hk fun v hv => ?_
      simp only [Finset.mem_union, not_or] at hv
      simp only [ref]
      split
      · exact ref_of_notMem_writes sym c₁ π.on st' v hv.1
      · exact ref_of_notMem_writes sym c₂ π.on st' v hv.2
    refine ⟨?_, hinv⟩
    have hip : info (pdS p)
        = (π.side, if Disjoint (writes c₁ ∪ writes c₂) D then none else some (r.map st')) := by
      rw [hag (pdS p) (by simp [psyms])]
      simp only [look, ↓reduceIte]
    have hrun : run (mkI m info T t) (tapeOf m info sym b) (fun _ => false)
        (fun i => decide (rS i ∈ T)) (Cmd.ite p r c₁ c₂) st
        = if (mkI (Var := Var) m info T t).tst p (r.map st) = true then
            run (mkI m info T t) (tapeOf m info sym b) (fun _ => false)
              (fun i => decide (rS i ∈ T)) c₁ st
          else run (mkI m info T t) (tapeOf m info sym b) (fun _ => false)
              (fun i => decide (rS i ∈ T)) c₂ st := rfl
    have hw : wrun sym T b (Cmd.ite p r c₁ c₂) π st' D st
        = if Disjoint (writes c₁ ∪ writes c₂) D ∨ (gS p ∈ T ∧ r.map st = r.map st') then
            (if π.side = true then wrun sym T b c₁ π.on st' D st
              else wrun sym T b c₂ π.on st' D st)
          else (if π.side = true then offrun c₂ (steer c₂ D) st
              else offrun c₁ (steer c₁ D) st) := rfl
    have hsym₁ : ∀ d ∈ siteCells c₁, sym (par d) = sym d := fun d hd =>
      hsym d (by simp [siteCells, hd])
    have hsym₂ : ∀ d ∈ siteCells c₂, sym (par d) = sym d := fun d hd =>
      hsym d (by simp [siteCells, hd])
    have hag₁ : π.side = true → ∀ s ∈ psyms sym c₁, info s = look sym c₁ π.on st' D s := by
      intro hs s hs₁
      have hne : s ≠ pdS p := fun e => hp₁ (e ▸ hs₁)
      rw [hag s (by simp [psyms, hs₁])]
      simp only [look, hne, hs, hs₁, ↓reduceIte]
    have hag₂ : π.side = false → ∀ s ∈ psyms sym c₂, info s = look sym c₂ π.on st' D s := by
      intro hs s hs₂
      have hne : s ≠ pdS p := fun e => hp₂ (e ▸ hs₂)
      rw [hag s (by simp [psyms, hs₂])]
      simp only [look, hne, hs, hs₂, Bool.false_eq_true, ↓reduceIte]
    have hoff₂ : π.side = true →
        ∀ s ∈ psyms sym c₂, info s = lookOff sym c₂ (steer c₂ D) s := by
      intro hs s hs₂
      have hne : s ≠ pdS p := fun e => hp₂ (e ▸ hs₂)
      have hn₁ : s ∉ psyms sym c₁ := Finset.disjoint_right.mp hps hs₂
      rw [hag s (by simp [psyms, hs₂])]
      simp only [look, hne, hs, hn₁, ↓reduceIte]
    have hoff₁ : π.side = false →
        ∀ s ∈ psyms sym c₁, info s = lookOff sym c₁ (steer c₁ D) s := by
      intro hs s hs₁
      have hne : s ≠ pdS p := fun e => hp₁ (e ▸ hs₁)
      have hn₂ : s ∉ psyms sym c₂ := Finset.disjoint_left.mp hps hs₁
      rw [hag s (by simp [psyms, hs₁])]
      simp only [look, hne, hs, hn₂, Bool.false_eq_true, ↓reduceIte]
    by_cases hd : Disjoint (writes c₁ ∪ writes c₂) D
    · -- not relevant: the test is constant and the run stays on `π`
      have hempty : sw (Cmd.ite p r c₁ c₂) π D = ∅ := by simp only [sw, hd, ↓reduceIte]
      have hnors : ∀ i, i ∉ rsIdx (Cmd.ite (n := n) (Var := Var) (Fn := Fn) p r c₁ c₂) :=
        fun i hi => by
          have h := hcov i hi
          rw [hempty] at h
          exact Finset.notMem_empty _ h
      have htst : (mkI (Var := Var) m info T t).tst p (r.map st) = π.side := by
        rw [mkI_tst_none (by rw [hip, ite_eq_left hd]) T t, hip]
      rw [hrun, hw, htst, ite_eq_left (Or.inl hd)]
      by_cases hs : π.side = true
      · rw [ite_eq_left hs, ite_eq_left hs]
        exact (ih₁ π.on st' D st (fun _ _ _ => False) l₁ hargs.1 hval.1 hsym₁ (hag₁ hs)
          (fun i hi => absurd (by simp [rsIdx, hi]) (hnors i)) (fun _ _ _ hf => hf.elim)).1
      · have hs' : π.side = false := by simpa using hs
        rw [ite_eq_right hs, ite_eq_right hs]
        exact (ih₂ π.on st' D st (fun _ _ _ => False) l₂ hargs.2 hval.2 hsym₂ (hag₂ hs')
          (fun i hi => absurd (by simp [rsIdx, hi]) (hnors i)) (fun _ _ _ hf => hf.elim)).1
    · -- relevant
      have hi2 : (info (pdS p)).2 = some (r.map st') := by rw [hip, ite_eq_right hd]
      have hi1 : (info (pdS p)).1 = π.side := by rw [hip]
      have hswr : sw (Cmd.ite p r c₁ c₂) π D
          = insert (gS p) (if π.side = true then sw c₁ π.on D else sw c₂ π.on D) := by
        simp only [sw, hd, ↓reduceIte]
      by_cases hs : π.side = true
      · have hcov₁ : ∀ i ∈ rsIdx c₁, (rS i : Sw n Pd Rep) ∈ sw c₁ π.on D := by
          intro i hi
          have h := hcov i (by simp [rsIdx, hi])
          rw [hswr, ite_eq_left hs] at h
          simpa using h
        have hrs₂ : rsIdx c₂ = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
          have h := hcov i (by simp [rsIdx, hi])
          rw [hswr, ite_eq_left hs] at h
          have h' : (rS i : Sw n Pd Rep) ∈ sw c₁ π.on D := by simpa using h
          exact Finset.disjoint_left.mp hsw (sw_subset_swAll c₁ _ _ h') (rS_mem_swAll c₂ i hi)
        by_cases hc : gS p ∈ T ∧ r.map st = r.map st'
        · have ht : (mkI (Var := Var) m info T t).tst p (r.map st) = true := by
            rw [mkI_tst_some hi2, ite_eq_left hc, hi1, hs]
          rw [hrun, hw, ht, ite_eq_left rfl, ite_eq_left (Or.inr hc), ite_eq_left hs]
          exact (ih₁ π.on st' D st (fun _ _ _ => False) l₁ hargs.1 hval.1 hsym₁ (hag₁ hs)
            hcov₁ (fun _ _ _ hf => hf.elim)).1
        · have ht : (mkI (Var := Var) m info T t).tst p (r.map st) = false := by
            rw [mkI_tst_some hi2, ite_eq_right hc, hi1, hs]
            rfl
          rw [hrun, hw, ht, ite_eq_right (by simp), ite_eq_right (fun h => h.elim hd hc),
            ite_eq_left hs]
          exact (run_eq_offrun sym par S info T t b _ c₂ (steer c₂ D) st (fun _ _ _ => False)
            l₂ hval.2 hsym₂ (hoff₂ hs) hrs₂ (fun _ _ _ hf => hf.elim)).1
      · have hs' : π.side = false := by simpa using hs
        have hcov₂ : ∀ i ∈ rsIdx c₂, (rS i : Sw n Pd Rep) ∈ sw c₂ π.on D := by
          intro i hi
          have h := hcov i (by simp [rsIdx, hi])
          rw [hswr, ite_eq_right hs] at h
          simpa using h
        have hrs₁ : rsIdx c₁ = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
          have h := hcov i (by simp [rsIdx, hi])
          rw [hswr, ite_eq_right hs] at h
          have h' : (rS i : Sw n Pd Rep) ∈ sw c₂ π.on D := by simpa using h
          exact Finset.disjoint_left.mp hsw (rS_mem_swAll c₁ i hi) (sw_subset_swAll c₂ _ _ h')
        by_cases hc : gS p ∈ T ∧ r.map st = r.map st'
        · have ht : (mkI (Var := Var) m info T t).tst p (r.map st) = false := by
            rw [mkI_tst_some hi2, ite_eq_left hc, hi1, hs']
          rw [hrun, hw, ht, ite_eq_right (by simp), ite_eq_left (Or.inr hc), ite_eq_right hs]
          exact (ih₂ π.on st' D st (fun _ _ _ => False) l₂ hargs.2 hval.2 hsym₂ (hag₂ hs')
            hcov₂ (fun _ _ _ hf => hf.elim)).1
        · have ht : (mkI (Var := Var) m info T t).tst p (r.map st) = true := by
            rw [mkI_tst_some hi2, ite_eq_right hc, hi1, hs']
            rfl
          rw [hrun, hw, ht, ite_eq_left rfl, ite_eq_right (fun h => h.elim hd hc),
            ite_eq_right hs]
          exact (run_eq_offrun sym par S info T t b _ c₁ (steer c₁ D) st (fun _ _ _ => False)
            l₁ hval.1 hsym₁ (hoff₁ hs') hrs₁ (fun _ _ _ hf => hf.elim)).1
  | rsite i c c' ih ih' =>
    intro π st' D st A hlin hargs hval hsym hag hcov hk
    obtain ⟨l, l', hps, hi, hi', hsw⟩ := hlin
    have hd : ¬Disjoint (writes c ∪ writes c') D := by
      intro hd
      have h := hcov i (by simp [rsIdx])
      simp only [sw, hd, ↓reduceIte] at h
      exact Finset.notMem_empty _ h
    have hswr : sw (Cmd.rsite i c c') π D
        = insert (rS i) (if π.side = true then sw c' π.on D else sw c π.on D) := by
      simp only [sw, hd, ↓reduceIte]
    have hinv : ∀ x d a, post (Cmd.rsite i c c') A x d a →
        (info (kS (sym d))).2 = some (a.map (ref sym (Cmd.rsite i c c') π st')) := by
      refine kinv_kill hk fun v hv => ?_
      simp only [Finset.mem_union, not_or] at hv
      simp only [ref]
      split
      · exact ref_of_notMem_writes sym c' π.on st' v hv.2
      · exact ref_of_notMem_writes sym c π.on st' v hv.1
    refine ⟨?_, hinv⟩
    have hrun : run (mkI m info T t) (tapeOf m info sym b) (fun _ => false)
        (fun i => decide (rS i ∈ T)) (Cmd.rsite i c c') st
        = if decide ((rS i : Sw n Pd Rep) ∈ T) = true then
            run (mkI m info T t) (tapeOf m info sym b) (fun _ => false)
              (fun i => decide (rS i ∈ T)) c' st
          else run (mkI m info T t) (tapeOf m info sym b) (fun _ => false)
              (fun i => decide (rS i ∈ T)) c st := rfl
    have hw : wrun sym T b (Cmd.rsite i c c') π st' D st
        = if Disjoint (writes c ∪ writes c') D ∨ decide ((rS i : Sw n Pd Rep) ∈ T) = π.side then
            (if π.side = true then wrun sym T b c' π.on st' D st
              else wrun sym T b c π.on st' D st)
          else (if π.side = true then offrun c (steer c D) st
              else offrun c' (steer c' D) st) := rfl
    have hsymc : ∀ d ∈ siteCells c, sym (par d) = sym d := fun d hd =>
      hsym d (by simp [siteCells, hd])
    have hsymc' : ∀ d ∈ siteCells c', sym (par d) = sym d := fun d hd =>
      hsym d (by simp [siteCells, hd])
    by_cases hs : π.side = true
    · -- `π` takes the alternative `c'`
      have hagOn : ∀ s ∈ psyms sym c', info s = look sym c' π.on st' D s := by
        intro s hs'
        rw [hag s (by simp [psyms, hs'])]
        simp only [look, hs, hs', ↓reduceIte]
      have hagOff : ∀ s ∈ psyms sym c, info s = lookOff sym c (steer c D) s := by
        intro s hs'
        have hn : s ∉ psyms sym c' := Finset.disjoint_left.mp hps hs'
        rw [hag s (by simp [psyms, hs'])]
        simp only [look, hs, hn, ↓reduceIte]
      have hcovOn : ∀ j ∈ rsIdx c', (rS j : Sw n Pd Rep) ∈ sw c' π.on D := by
        intro j hj
        have h := hcov j (by simp [rsIdx, hj])
        rw [hswr, ite_eq_left hs, Finset.mem_insert] at h
        rcases h with h | h
        · exact absurd (h ▸ rS_mem_swAll c' j hj) hi'
        · exact h
      have hrsOff : rsIdx c = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
        have h := hcov j (by simp [rsIdx, hj])
        rw [hswr, ite_eq_left hs, Finset.mem_insert] at h
        rcases h with h | h
        · exact hi (h ▸ rS_mem_swAll c j hj)
        · exact Finset.disjoint_left.mp hsw (rS_mem_swAll c j hj) (sw_subset_swAll c' _ _ h)
      by_cases hT : (rS i : Sw n Pd Rep) ∈ T
      · rw [hrun, hw, ite_eq_left (by simp [hT]), ite_eq_left (Or.inr (by simp [hT, hs])),
          ite_eq_left hs]
        exact (ih' π.on st' D st (fun _ _ _ => False) l' hargs.2 hval.2 hsymc' hagOn hcovOn
          (fun _ _ _ hf => hf.elim)).1
      · rw [hrun, hw, ite_eq_right (by simp [hT]), ite_eq_right (by simp [hd, hT, hs]),
          ite_eq_left hs]
        exact (run_eq_offrun sym par S info T t b _ c (steer c D) st (fun _ _ _ => False)
          l hval.1 hsymc hagOff hrsOff (fun _ _ _ hf => hf.elim)).1
    · -- `π` takes the base `c`
      have hs' : π.side = false := by simpa using hs
      have hagOn : ∀ s ∈ psyms sym c, info s = look sym c π.on st' D s := by
        intro s hs''
        rw [hag s (by simp [psyms, hs''])]
        simp only [look, hs', hs'', Bool.false_eq_true, ↓reduceIte]
      have hagOff : ∀ s ∈ psyms sym c', info s = lookOff sym c' (steer c' D) s := by
        intro s hs''
        have hn : s ∉ psyms sym c := Finset.disjoint_right.mp hps hs''
        rw [hag s (by simp [psyms, hs''])]
        simp only [look, hs', hn, Bool.false_eq_true, ↓reduceIte]
      have hcovOn : ∀ j ∈ rsIdx c, (rS j : Sw n Pd Rep) ∈ sw c π.on D := by
        intro j hj
        have h := hcov j (by simp [rsIdx, hj])
        rw [hswr, ite_eq_right hs, Finset.mem_insert] at h
        rcases h with h | h
        · exact absurd (h ▸ rS_mem_swAll c j hj) hi
        · exact h
      have hrsOff : rsIdx c' = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
        have h := hcov j (by simp [rsIdx, hj])
        rw [hswr, ite_eq_right hs, Finset.mem_insert] at h
        rcases h with h | h
        · exact hi' (h ▸ rS_mem_swAll c' j hj)
        · exact Finset.disjoint_left.mp hsw (sw_subset_swAll c _ _ h) (rS_mem_swAll c' j hj)
      by_cases hT : (rS i : Sw n Pd Rep) ∈ T
      · rw [hrun, hw, ite_eq_left (by simp [hT]), ite_eq_right (by simp [hd, hT, hs']),
          ite_eq_right hs]
        exact (run_eq_offrun sym par S info T t b _ c' (steer c' D) st (fun _ _ _ => False)
          l' hval.2 hsymc' hagOff hrsOff (fun _ _ _ hf => hf.elim)).1
      · rw [hrun, hw, ite_eq_right (by simp [hT]), ite_eq_left (Or.inr (by simp [hT, hs'])),
          ite_eq_right hs]
        exact (ih π.on st' D st (fun _ _ _ => False) l hargs.1 hval.1 hsymc hagOn hcovOn
          (fun _ _ _ hf => hf.elim)).1

end Table

end Interactions
