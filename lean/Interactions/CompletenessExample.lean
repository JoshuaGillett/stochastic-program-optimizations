import Interactions.Completeness
import Interactions.SchemeExample

/-!
# Three schemes to which the completeness theorem applies

## Chain

`x ~ f(); Site₁(y ~ f(), y := x); Site₂(z ~ f(), z := y); E(x, z)`, `σ = {1, 2}`.

* `chain_once`, `chain_lin`, `chain_argsLe`, `chain_validS_pair`: the hypotheses of
  `completeness` hold.
* `chain_complete_pair`: some interpretation with probability kernels and some event give
  `{1, 2}` a nonzero interaction, in the semantics in which every executed draw samples.
* `chain_complete_two`: the same for `σ = {2}` observed at `(y, z)`. Here the site `1` is
  outside `σ`, so `P|σ` contains two plain draws with one kernel symbol.
* `#guard`: for the witness interpretation of the proof with coin weight `1/8`, the interaction
  is `1/8 - 1/64 = 7/64`.

## A test that reads a replaced value

`x ~ f(); Site_r(u := e(x), skip); if p(u) then y ~ g() else skip; E(y)`, `σ = {r}`.

* `routed_supported`: the path that keeps the assignment and takes the first arm supports `{r}`.
* `routed_complete`: some interpretation gives `{r}` a nonzero interaction.
* `#guard`: with coin weight `1/2`, the witness interpretation in which the test `p` is strict
  has interaction `-1/4`; the one in which `p` never takes the arm of the path has interaction
  `0`. Their difference is the alternating sum of the proof.

## Example 6.8: one fixed witness is not enough

```
x0 ~ f0(); x1 ~ f1(); Site₀(x2 ~ f0(), x2 := x0);
if p0(x1) then (if p1(x0) then skip else x2 := e0()) else skip;
if p2(x2) then (if p3(x1) then skip else x1 := e1()) else skip;   E(x1)
```

`σ = {0}`; the path takes `skip` in both inner tests, and all four tests are relevant.

* `ex68_complete`: the theorem applies.
* `#guard`: the witness interpretation in which all four tests are strict has interaction `0`;
  the one with `p0, p1, p2` strict has interaction `-t²(1-t)`; the alternating sum over the
  sixteen sets of strict tests is `t² - t³`. Checked at the coin weights `t = 1/2` and `t = 1/4`.
  The proofs document has `-t(1-t)²` for the member `{p0, p1, p2}` and `t(1-t)²` for the sum: its
  reference tape has bit `0` on the cell of `x1`, the one here has bit `1` on every slice draw.
  The two agree that the member with all four tests gives `0`, and they agree at `t = 1/2`.

The `#guard` lines are evaluated by the compiler when the file is built. They are tests, not
theorems.
-/

namespace Interactions.SchemeExample

open Interactions

/-! ## Chain -/

/-- The chain has no replacement site: `restrictR` leaves it unchanged. -/
theorem chain_restrictR (σ : Finset (Fin 3 ⊕ Empty)) : restrictR σ chain = chain := by
  simp [chain, restrictR]

theorem chain_lin (σ : Finset (Fin 3 ⊕ Empty)) : Lin sym (restrictR σ chain) := by
  rw [chain_restrictR]
  simp [chain, Lin, psyms, syms, csyms, swAll]

theorem chain_argsLe (σ : Finset (Fin 3 ⊕ Empty)) : ArgsLe 0 (restrictR σ chain) := by
  rw [chain_restrictR]
  simp [chain, ArgsLe]

theorem chain_validS_pair :
    ValidS par (mcells ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Empty)))
      (restrictR {Sum.inl 1, Sum.inl 2} chain) (fun _ _ _ => False) := by
  rw [chain_restrictR]
  simp [chain, ValidS, post, gen, kill, mem_mcells, par]

/-- The pair of reuse sites of the chain has a nonzero interaction for some interpretation. -/
theorem chain_complete_pair :
    ∃ (I : Interp 0 (Fin 3) (WVal Empty Empty Unit) Empty Empty Unit ℚ)
      (E : List (WVal Empty Empty Unit) → Bool),
      (∀ f u v, 0 ≤ I.kern f u v) ∧ (∀ f u, ∑ v, I.kern f u v = 1) ∧
      mobius (fun τ => wp I sym (cpOf τ) (selOf τ) chain
        (fun st => if E (rE.map st) = true then 1 else 0) I.init)
        ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) ≠ 0 :=
  completeness (m := 0) sym par rE chain chain_once _ (by decide) (fun _ _ => rfl)
    (fun _ _ => rfl) (chain_lin _) (chain_argsLe _) chain_validS_pair chain_supported_pair

/-! ### A reuse site outside `σ`

For `σ = {2}` and the observable `E(y, z)`, the site `1` is outside `σ`: in `P|σ` it is a plain
draw of `y` that carries the kernel symbol of the draw of `x`. The theorem applies. -/

theorem chain_validS_two :
    ValidS par (mcells ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)))
      (restrictR {Sum.inl 2} chain) (fun _ _ _ => False) := by
  rw [chain_restrictR]
  simp [chain, ValidS, post, gen, kill, mem_mcells, par]

theorem chain_supported_two :
    Supported par [y, z] chain ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) := by
  have hb : Back
      (Cmd.seq (.draw 0 x []) (.seq (.draw 1 y []) (.msite 2 z y [])) :
        Cmd 3 (Fin 3) Empty Empty Empty)
      ([y, z] : List (Fin 3)).toFinset _ _ _ :=
    Back.seq (Back.seq (Back.msite_hit (by decide)) (Back.draw_hit (by decide)))
      (Back.draw_miss (by decide))
  unfold Supported
  rw [chain_restrict_two]
  exact ⟨_, _, _, hb, fun i => i.elim, by decide⟩

/-- The site `2` alone, observed at `(y, z)`, has a nonzero interaction for some
interpretation, although the site `1` is outside the set. -/
theorem chain_complete_two :
    ∃ (I : Interp 0 (Fin 3) (WVal Empty Empty Unit) Empty Empty Unit ℚ)
      (E : List (WVal Empty Empty Unit) → Bool),
      (∀ f u v, 0 ≤ I.kern f u v) ∧ (∀ f u, ∑ v, I.kern f u v = 1) ∧
      mobius (fun τ => wp I sym (cpOf τ) (selOf τ) chain
        (fun st => if E (([y, z] : List (Fin 3)).map st) = true then 1 else 0) I.init)
        ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) ≠ 0 :=
  completeness (m := 0) sym par [y, z] chain chain_once _ (by decide) (fun _ _ => rfl)
    (fun _ _ => rfl) (chain_lin _) (chain_argsLe _) chain_validS_two chain_supported_two

/-- The path of the chain. -/
def chainPath : Pth := .seq .leaf (.seq .leaf .leaf)

/-- The interaction of `{1, 2}` under the witness interpretation with coin weight `t`. -/
def chainWitness (t : ℚ) : ℚ :=
  mobius (value (mkI (n := 3) (Var := Fin 3) 0 (wInfo sym chain chainPath rE)
      (∅ : Finset (Sw 3 Empty Empty)) t) sym (wObs sym chain chainPath rE) rE chain)
    ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Empty))

#guard chainWitness (1 / 8) = 7 / 64
#guard chainWitness (1 / 2) = 1 / 4

/-! ## A test that reads a replaced value -/

/-- Variables `x, u, y` are `0, 1, 2`; cells `0` (draw of `x`) and `1` (draw of `y`). -/
def routed : Cmd 2 (Fin 3) Unit Unit Unit :=
  .seq (.draw 0 0 []) (.seq (.rsite () (.assign 1 () [0]) .skip) (.ite () [1] (.draw 1 2 []) .skip))

theorem routed_once : Once routed := by
  simp [routed, Once, cells]

theorem routed_restrict : restrict ({Sum.inr ()} : Finset (Fin 2 ⊕ Unit)) routed = routed := by
  simp [routed, restrict]

theorem routed_restrictR :
    restrictR ({Sum.inr ()} : Finset (Fin 2 ⊕ Unit)) routed = routed := by
  simp [routed, restrictR]

theorem routed_lin :
    Lin (id : Fin 2 → Fin 2) (restrictR ({Sum.inr ()} : Finset (Fin 2 ⊕ Unit)) routed) := by
  rw [routed_restrictR]
  simp [routed, Lin, psyms, syms, csyms, swAll]

theorem routed_argsLe :
    ArgsLe 0 (restrictR ({Sum.inr ()} : Finset (Fin 2 ⊕ Unit)) routed) := by
  rw [routed_restrictR]
  simp [routed, ArgsLe]

theorem routed_validS :
    ValidS (id : Fin 2 → Fin 2) (mcells ({Sum.inr ()} : Finset (Fin 2 ⊕ Unit)))
      (restrictR {Sum.inr ()} routed) (fun _ _ _ => False) := by
  rw [routed_restrictR]
  simp [routed, ValidS, mem_mcells]

theorem routed_supported :
    Supported (id : Fin 2 → Fin 2) [2] routed ({Sum.inr ()} : Finset (Fin 2 ⊕ Unit)) := by
  have hb : Back routed ([2] : List (Fin 3)).toFinset _ _ _ :=
    Back.seq
      (Back.seq (Back.ite_true (by decide) (Back.draw_hit (by decide)))
        (Back.rsite_base (by decide) (Back.assign_hit (by decide))))
      (Back.draw_hit (by decide))
  unfold Supported
  rw [routed_restrict]
  exact ⟨_, _, _, hb, by decide, by decide⟩

/-- Skipping an assignment whose value is tested has a nonzero interaction for some
interpretation. -/
theorem routed_complete :
    ∃ (I : Interp 0 (Fin 3) (WVal Unit Unit (Fin 2)) Unit Unit (Fin 2) ℚ)
      (E : List (WVal Unit Unit (Fin 2)) → Bool),
      (∀ f u v, 0 ≤ I.kern f u v) ∧ (∀ f u, ∑ v, I.kern f u v = 1) ∧
      mobius (fun τ => wp I (id : Fin 2 → Fin 2) (cpOf τ) (selOf τ) routed
        (fun st => if E (([2] : List (Fin 3)).map st) = true then 1 else 0) I.init)
        ({Sum.inr ()} : Finset (Fin 2 ⊕ Unit)) ≠ 0 :=
  completeness (m := 0) id id [2] routed routed_once _ (by decide) (fun _ _ => rfl)
    (fun _ _ => rfl) routed_lin routed_argsLe routed_validS routed_supported

/-- The path that keeps the assignment and takes the first arm. -/
def routedPath : Pth := .seq .leaf (.seq (.pick false .leaf) (.pick true .leaf))

/-- The interaction of `{r}` under the witness interpretation with the set `T` of strict tests
and coin weight `t`. -/
def routedWitness (T : Finset (Sw 2 Unit Unit)) (t : ℚ) : ℚ :=
  mobius (value (mkI (n := 2) (Var := Fin 3) 0 (wInfo id routed routedPath [2]) T t)
      (id : Fin 2 → Fin 2) (wObs id routed routedPath [2]) [2] routed)
    ({Sum.inr ()} : Finset (Fin 2 ⊕ Unit))

#guard routedWitness {gS ()} (1 / 2) = -1 / 4
#guard routedWitness ∅ (1 / 2) = 0

/-! ## Example 6.8 -/

/-- Variables `x0, x1, x2`; cells `0, 1, 2` for their draws; the reuse site has child cell `2`
and root cell `0`. Tests `p0, …, p3`; functions `e0, e1`. -/
def ex68 : Cmd 3 (Fin 3) (Fin 2) (Fin 4) Empty :=
  .seq (.draw 0 0 []) (.seq (.draw 1 1 []) (.seq (.msite 2 2 0 [])
    (.seq (.ite 0 [1] (.ite 1 [0] .skip (.assign 2 0 [])) .skip)
      (.ite 2 [2] (.ite 3 [1] .skip (.assign 1 1 [])) .skip))))

/-- Kernel symbols: `f0` for the cells `0` and `2`, `f1` for the cell `1`. -/
def sym68 : Fin 3 → Fin 2 := fun c => if c = 1 then 1 else 0

/-- The root of the reuse site is the cell `0`. -/
def par68 : Fin 3 → Fin 3 := fun _ => 0

theorem ex68_once : Once ex68 := by
  simp [ex68, Once, cells]

theorem ex68_restrict : restrict ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) ex68 = ex68 := by
  simp [ex68, restrict]

theorem ex68_restrictR : restrictR ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) ex68 = ex68 := by
  simp [ex68, restrictR]

theorem ex68_lin : Lin sym68 (restrictR ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) ex68) := by
  rw [ex68_restrictR]
  simp [ex68, Lin, psyms, syms, csyms, swAll, sym68]

theorem ex68_argsLe : ArgsLe 0 (restrictR ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) ex68) := by
  rw [ex68_restrictR]
  simp [ex68, ArgsLe]

theorem ex68_validS :
    ValidS par68 (mcells ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)))
      (restrictR {Sum.inl 2} ex68) (fun _ _ _ => False) := by
  rw [ex68_restrictR]
  simp [ex68, ValidS, post, gen, kill, mem_mcells, par68]

theorem ex68_sym :
    ∀ d ∈ siteCells (restrictR ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) ex68),
      sym68 (par68 d) = sym68 d := by
  rw [ex68_restrictR]
  simp [ex68, siteCells, sym68, par68]

theorem ex68_supported :
    Supported par68 [1] ex68 ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) := by
  have hb : Back ex68 ([1] : List (Fin 3)).toFinset _ _ _ :=
    Back.seq
      (Back.seq
        (Back.seq
          (Back.seq
            (Back.ite_true (by decide) (Back.ite_true (by decide) (Back.skip _)))
            (Back.ite_true (by decide) (Back.ite_true (by decide) (Back.skip _))))
          (Back.msite_hit (by decide)))
        (Back.draw_hit (by decide)))
      (Back.draw_hit (by decide))
  unfold Supported
  rw [ex68_restrict]
  exact ⟨_, _, _, hb, fun i => i.elim, by decide⟩

/-- The reuse site of Example 6.8 has a nonzero interaction for some interpretation. -/
theorem ex68_complete :
    ∃ (I : Interp 0 (Fin 3) (WVal (Fin 2) (Fin 4) (Fin 2)) (Fin 2) (Fin 4) (Fin 2) ℚ)
      (E : List (WVal (Fin 2) (Fin 4) (Fin 2)) → Bool),
      (∀ f u v, 0 ≤ I.kern f u v) ∧ (∀ f u, ∑ v, I.kern f u v = 1) ∧
      mobius (fun τ => wp I sym68 (cpOf τ) (selOf τ) ex68
        (fun st => if E (([1] : List (Fin 3)).map st) = true then 1 else 0) I.init)
        ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty)) ≠ 0 :=
  completeness (m := 0) sym68 par68 [1] ex68 ex68_once _ (by decide) (by decide) ex68_sym
    ex68_lin ex68_argsLe ex68_validS ex68_supported

/-- The path that takes `skip` in both inner tests. -/
def path68 : Pth :=
  .seq .leaf (.seq .leaf (.seq .leaf
    (.seq (.pick true (.pick true .leaf)) (.pick true (.pick true .leaf)))))

/-- The interaction of the reuse site under the witness interpretation with the set `T` of
strict tests and coin weight `t`. -/
def w68 (T : Finset (Sw 3 (Fin 4) Empty)) (t : ℚ) : ℚ :=
  mobius (value (mkI (n := 3) (Var := Fin 3) 0 (wInfo sym68 ex68 path68 [1]) T t) sym68
      (wObs sym68 ex68 path68 [1]) [1] ex68) ({Sum.inl 2} : Finset (Fin 3 ⊕ Empty))

#guard sw ex68 path68 ([1] : List (Fin 3)).toFinset
  = ({gS 0, gS 1, gS 2, gS 3} : Finset (Sw 3 (Fin 4) Empty))
#guard slice ex68 path68 ([1] : List (Fin 3)).toFinset = {0, 1, 2}
#guard w68 {gS 0, gS 1, gS 2, gS 3} (1 / 2) = 0
#guard w68 {gS 0, gS 1, gS 2} (1 / 2) = -1 / 8
#guard mobius (fun T => w68 T (1 / 2)) {gS 0, gS 1, gS 2, gS 3} = 1 / 8
#guard w68 {gS 0, gS 1, gS 2, gS 3} (1 / 4) = 0
#guard w68 {gS 0, gS 1, gS 2} (1 / 4) = -3 / 64
#guard mobius (fun T => w68 T (1 / 4)) {gS 0, gS 1, gS 2, gS 3} = 3 / 64

end Interactions.SchemeExample
