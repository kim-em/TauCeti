/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.AddCircle
public import TauCeti.Geometry.Diffeomorphism.Holder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# A smooth circle diffeomorphism in every Hölder diffeomorphism group

On the circle {lean}`AddCircle (1 : ℝ)`, for $`|\varepsilon| < 1`, the map with lift

$`x \mapsto x + \varepsilon \sin(2 \pi x) / (2 \pi)`

has derivative $`1 + \varepsilon \cos (2 \pi x) \ge 1 - |\varepsilon| > 0` and commutes with the
translation by $`1`, so it is a smooth diffeomorphism
({forward (full := TauCeti.Examples.HolderCircle.sinShift)}`Examples.HolderCircle.sinShift`, built
with {name}`AddCircle.diffeotopyOfLift`). Hence it lies in
{forward_lean (ns := TauCeti.Examples.HolderCircle)}`HolderDiff (modelWithCornersSelf ℝ ℝ) (AddCircle (1 : ℝ)) k α`
for every $`k` and every $`\alpha \le 1`
({forward (full := TauCeti.Examples.HolderCircle.ofLE_sinShift_mem_holderDiff)}`Examples.HolderCircle.ofLE_sinShift_mem_holderDiff`).
-/

public section

noncomputable section

open Real
open scoped Manifold ContDiff NNReal

namespace TauCeti.Examples.HolderCircle

local instance factZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The lift $`x \mapsto x + \varepsilon \sin(2 \pi x) / (2 \pi)`. -/
def sinShiftLift (ε x : ℝ) : ℝ := x + ε * sin (2 * π * x) / (2 * π)

/-- The defining formula of {name}`sinShiftLift`. -/
theorem sinShiftLift_apply (ε x : ℝ) :
    sinShiftLift ε x = x + ε * sin (2 * π * x) / (2 * π) := by
  rw [sinShiftLift]

/-- The lift is smooth. -/
theorem contDiff_sinShiftLift (ε : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (sinShiftLift ε) :=
  contDiff_id.add
    ((contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id))).div_const _)

/-- The lift commutes with the translation by $`1`. -/
theorem sinShiftLift_add_one (ε x : ℝ) : sinShiftLift ε (x + 1) = sinShiftLift ε x + 1 := by
  have h : 2 * π * (x + 1) = 2 * π * x + ((1 : ℕ) : ℝ) * (2 * π) := by push_cast; ring
  rw [sinShiftLift, h, sin_add_nat_mul_two_pi, sinShiftLift]
  ring

/-- The derivative of the lift is {lean}`1 + ε * cos (2 * π * x)`. -/
theorem deriv_sinShiftLift (ε x : ℝ) : deriv (sinShiftLift ε) x = 1 + ε * cos (2 * π * x) := by
  have h : HasDerivAt (sinShiftLift ε)
      (1 + ε * (cos (2 * π * x) * (2 * π * 1)) / (2 * π)) x :=
    (hasDerivAt_id' x).add (((((hasDerivAt_id' x).const_mul (2 * π)).sin).const_mul ε).div_const
      _)
  rw [h.deriv]
  field_simp

/-- For $`|\varepsilon| < 1` the derivative of the lift is positive. -/
theorem deriv_sinShiftLift_pos {ε : ℝ} (hε : |ε| < 1) (x : ℝ) : 0 < deriv (sinShiftLift ε) x := by
  rw [deriv_sinShiftLift]
  have h1 : |ε * cos (2 * π * x)| ≤ |ε| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ε) (abs_cos_le_one _)
  linarith [neg_abs_le (ε * cos (2 * π * x))]

/-- For $`|\varepsilon| < 1`, the smooth diffeomorphism of the circle with lift
$`x \mapsto x + \varepsilon \sin(2 \pi x) / (2 \pi)`. -/
def sinShift {ε : ℝ} (hε : |ε| < 1) : Diff 𝓘(ℝ) (AddCircle (1 : ℝ)) ∞ :=
  (AddCircle.diffeotopyOfLift (contDiff_sinShiftLift ε) (sinShiftLift_add_one ε)
    (deriv_sinShiftLift_pos hε)).final

/-- The diffeomorphism {name}`sinShift` acts on a point of the circle through its lift. -/
@[simp]
theorem sinShift_apply_coe {ε : ℝ} (hε : |ε| < 1) (x : ℝ) :
    sinShift hε x = (sinShiftLift ε x : AddCircle (1 : ℝ)) :=
  AddCircle.diffeotopyOfLift_final_apply_coe _ _ _ x

/-- *The circle diffeomorphism lies in every Hölder diffeomorphism group*: as a $`C^k`
diffeomorphism it lies in {lean}`HolderDiff 𝓘(ℝ) (AddCircle (1 : ℝ)) k α` for every {lean}`k` and
$`\alpha \le 1`. -/
theorem ofLE_sinShift_mem_holderDiff {ε : ℝ} (hε : |ε| < 1) (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) :
    Diff.ofLE (by simp : ((k : ℕ∞ω)) ≤ ∞) (sinShift hε) ∈ HolderDiff 𝓘(ℝ) (AddCircle (1 : ℝ)) k α :=
  range_ofLE_top_le_holderDiff hα ⟨_, rfl⟩

end TauCeti.Examples.HolderCircle
