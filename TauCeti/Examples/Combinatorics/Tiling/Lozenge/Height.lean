/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Height
public import TauCeti.Combinatorics.Tiling.Lozenge.RowTiling
import Mathlib.Tactic.FinCases
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: heights of plane lozenge tilings

* The tilings $`M_1`, $`M_2`, $`M_3` by lozenges of a single type, where $`M_j` is
  {forward_lean (ns := TauCeti.Examples.LozengeHeightChecks)}`edgesOfDir (j - 1) = {e | e.k = j - 1}`
  (the field $`k` of an edge $`e` counts directions from $`0`), have heights $`H_{M_1} = x`,
  $`H_{M_2} = y` and $`H_{M_3} = 0`.
* $`H(x, y) = \lfloor(x + y)/2\rfloor` is a height function, and its tiling has no lozenge of type
  3, since $`H(v + e_3) - H(v) = 1` everywhere.
* $`H(x, y) = x + y` is not a height function: its increment along $`e_3` is $`2`.
* The row tiling $`M_{\varepsilon}` has height
  $`H_{M_{\varepsilon}}(x, y) = \Sigma_{0 \le i < x} \varepsilon_i` for $`x \ge 0` and
  $`-\Sigma_{x \le i < 0} \varepsilon_i` for $`x < 0`, independent of $`y`; for the alternating
  $`\varepsilon_x = [x \text{ odd}]` this is $`\lfloor x/2\rfloor`.
-/

public section

namespace TauCeti.Examples.LozengeHeightChecks

open TauCeti

/-- The height of a single-type tiling is the given function once it has the right increments
and vanishes at $`0`. -/
theorem tilingHeight_edgesOfDir_eq {j : Fin 3} {g : ℤ × ℤ → ℤ}
    (hg : ∀ e : TriEdge, heightCochain (edgesOfDir j) e = g e.target - g e.v) (hg0 : g 0 = 0) :
    tilingHeight (edgesOfDir j) = g :=
  ((isTiling_edgesOfDir j).eq_tilingHeight (isCochainPrimitiveOn_univ_iff.2 hg) hg0).symm

theorem heightCochain_edgesOfDir (j : Fin 3) (e : TriEdge) :
    heightCochain (edgesOfDir j) e =
      if e.k = j then 1 - neutralIncrement e else neutralIncrement e := by
  by_cases h : e.k = j
  · simp only [heightCochain_of_mem (mem_edgesOfDir.2 h), h, ↓reduceIte]
  · simp only [heightCochain_of_notMem (mt mem_edgesOfDir.1 h), h, ↓reduceIte]

/-- `H_{M₁}(x, y) = x`. -/
example : tilingHeight (edgesOfDir 0) = fun v => v.1 := by
  refine tilingHeight_edgesOfDir_eq (fun ⟨v, k⟩ => ?_) rfl
  rw [heightCochain_edgesOfDir]
  fin_cases k <;> simp

/-- `H_{M₂}(x, y) = y`. -/
example : tilingHeight (edgesOfDir 1) = fun v => v.2 := by
  refine tilingHeight_edgesOfDir_eq (fun ⟨v, k⟩ => ?_) rfl
  rw [heightCochain_edgesOfDir]
  fin_cases k <;> simp

/-- `H_{M₃} = 0`. -/
example : tilingHeight (edgesOfDir 2) = 0 := by
  refine tilingHeight_edgesOfDir_eq (fun ⟨v, k⟩ => ?_) rfl
  rw [heightCochain_edgesOfDir]
  fin_cases k <;> simp

/-- $`\lfloor(x + y)/2\rfloor`, a height function with no lozenge of type 3. -/
def halfSumHeight (v : ℤ × ℤ) : ℤ :=
  (v.1 + v.2) / 2

theorem halfSumHeight_apply (v : ℤ × ℤ) : halfSumHeight v = (v.1 + v.2) / 2 := by
  rw [halfSumHeight]

/-- $`\lfloor(x + y)/2\rfloor` is a height function. -/
theorem isHeightFunction_halfSumHeight : IsHeightFunction halfSumHeight := by
  rw [isHeightFunction_def]
  rintro ⟨⟨x, y⟩, k⟩
  fin_cases k <;> simp [halfSumHeight] <;> omega

/-- The tiling of `⌊(x + y)/2⌋` has no lozenge of type 3. -/
example (e : TriEdge) (he : e ∈ tilingOfHeight halfSumHeight) : e.k ≠ 2 := by
  obtain ⟨⟨x, y⟩, k⟩ := e
  rw [mem_tilingOfHeight] at he
  rintro rfl
  simp [halfSumHeight] at he
  omega

/-- `x + y` is not a height function: its increment along `e₃` is `2`. -/
example : ¬ IsHeightFunction fun v => v.1 + v.2 := fun h => by
  rcases isHeightFunction_def.1 h ⟨0, 2⟩ with h | h <;> simp at h

/-! ## Row tilings -/

/-- For `x ≥ 0`, `H_{M_ε}(x, y) = Σ_{0 ≤ i < x} ε_i`. -/
example (ε : ℤ → Bool) {x : ℤ} (hx : 0 ≤ x) (y : ℤ) :
    tilingHeight {e | rowTiling ε e = true} (x, y) =
      ∑ i ∈ Finset.Ico 0 x, if ε i then 1 else 0 := by
  simp [rowHeight_of_nonneg ε hx]

/-- For `x < 0`, `H_{M_ε}(x, y) = −Σ_{x ≤ i < 0} ε_i`. -/
example (ε : ℤ → Bool) {x : ℤ} (hx : x < 0) (y : ℤ) :
    tilingHeight {e | rowTiling ε e = true} (x, y) =
      -∑ i ∈ Finset.Ico x 0, if ε i then 1 else 0 := by
  simp [rowHeight_of_neg ε hx]

/-- For the alternating `ε_x = [x odd]`, `H_{M_ε}(x, y) = ⌊x/2⌋`. -/
example : tilingHeight {e | rowTiling (fun x => decide (Odd x)) e = true} = fun v => v.1 / 2 := by
  funext v
  rw [tilingHeight_rowTiling]
  induction v.1 using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [rowHeight_add_one, ih]
    simp only [Int.odd_iff]
    split_ifs <;> simp_all <;> omega
  | pred n ih =>
    have := rowHeight_add_one (fun x => decide (Odd x)) (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    simp only [Int.odd_iff, decide_eq_true_eq] at this ⊢
    split_ifs at this <;> omega

end TauCeti.Examples.LozengeHeightChecks
