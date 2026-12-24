/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Order.Hom.Set
import scripts.DocRoles

set_option doc.verso true

/-!
# The homeomorphism {lean}`Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ` given by $`t \mapsto \tan(\pi(t - 1/2))`

Composing the affine order isomorphism $`t \mapsto \pi(t - 1/2)` from $`(0, 1)` onto
$`(-\pi/2, \pi/2)` with Mathlib's {name}`Real.tanOrderIso` yields an orientation-preserving
homeomorphism {lean}`Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ`. Through it, functions on $`(0, 1)` vanishing at both
ends, $`C_0((0, 1), A)`, correspond to $`C_0(\mathbb{R}, A)`, the usual picture of the suspension of
a C⋆-algebra $`A`.

## Main declarations

* {forward}`TauCeti.iooZeroOneOrderIsoPiHalf`: orientation-preserving order isomorphism
  {lean}`Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)` given by
  $`t \mapsto \pi(t - 1/2)`.
* {forward}`TauCeti.coe_iooZeroOneOrderIsoPiHalf`,
  {forward}`TauCeti.coe_iooZeroOneOrderIsoPiHalf_symm`: its formula $`\pi(t - 1/2)` and the formula
  $`y / \pi + 1/2` of its inverse.
* {forward}`TauCeti.iooZeroOneHomeomorphReal`: orientation-preserving homeomorphism
  {lean}`Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ` given by $`t \mapsto \tan(\pi(t - 1/2))`.
* {forward}`TauCeti.iooZeroOneHomeomorphReal_apply`,
  {forward}`TauCeti.coe_iooZeroOneHomeomorphReal_symm`: its formula $`\tan(\pi(t - 1/2))` and the
  formula $`\operatorname{arctan}(y) / \pi + 1/2` of its inverse.
-/

public section

open Set

namespace TauCeti

/-- Orientation-preserving order isomorphism $`(0, 1) \simeq o (-\pi/2, \pi/2)` given by
$`t \mapsto \pi(t - 1/2)`. -/
noncomputable def iooZeroOneOrderIsoPiHalf :
    Ioo (0 : ℝ) 1 ≃o Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  (StrictMonoOn.orderIso (affineHomeomorph Real.pi (-(Real.pi / 2)) Real.pi_ne_zero)
    -- The ascription gives the proof the type `StrictMonoOn`, not its unfolded form, so that
    -- `StrictMonoOn.orderIso_apply_coe` fires under `simp` in `coe_iooZeroOneOrderIsoPiHalf`.
    (Ioo (0 : ℝ) 1) (show StrictMonoOn (affineHomeomorph Real.pi (-(Real.pi / 2)) _) _ from
      fun _ _ _ _ h => by simp [Real.pi_pos, h])).trans <|
    Set.orderIsoOfEq _ _ <| by
      rw [affineHomeomorph_image_Ioo (h := Real.pi_pos)]
      congr 1 <;> ring

/-- The real value of {forward_lean}`iooZeroOneOrderIsoPiHalf t` is $`\pi(t - 1/2)`. -/
@[simp] theorem coe_iooZeroOneOrderIsoPiHalf (x : Ioo (0 : ℝ) 1) :
    (iooZeroOneOrderIsoPiHalf x : ℝ) = Real.pi * ((x : ℝ) - 2⁻¹) := by
  simp [iooZeroOneOrderIsoPiHalf]
  ring

/-- The real value of {lean}`iooZeroOneOrderIsoPiHalf.symm y` is $`y / \pi + 1/2`. -/
@[simp] theorem coe_iooZeroOneOrderIsoPiHalf_symm (y : Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (iooZeroOneOrderIsoPiHalf.symm y : ℝ) = (y : ℝ) / Real.pi + 2⁻¹ := by
  have hy := coe_iooZeroOneOrderIsoPiHalf (iooZeroOneOrderIsoPiHalf.symm y)
  simp only [OrderIso.apply_symm_apply] at hy
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  linarith

/-- Orientation-preserving homeomorphism {lean}`Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ` given by
$`t \mapsto \tan(\pi(t - 1/2))`. -/
noncomputable def iooZeroOneHomeomorphReal : Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
  (iooZeroOneOrderIsoPiHalf.trans Real.tanOrderIso).toHomeomorph

/-- The value of {forward_lean}`iooZeroOneHomeomorphReal t` is $`\tan(\pi(t - 1/2))`. -/
@[simp] theorem iooZeroOneHomeomorphReal_apply (x : Ioo (0 : ℝ) 1) :
    iooZeroOneHomeomorphReal x = Real.tan (Real.pi * ((x : ℝ) - 2⁻¹)) := by
  simp [iooZeroOneHomeomorphReal]

/-- The real value of {lean}`iooZeroOneHomeomorphReal.symm y` is
$`\operatorname{arctan}(y) / \pi + 1/2`. -/
@[simp] theorem coe_iooZeroOneHomeomorphReal_symm (y : ℝ) :
    (iooZeroOneHomeomorphReal.symm y : ℝ) = Real.arctan y / Real.pi + 2⁻¹ := by
  simp [iooZeroOneHomeomorphReal]

end TauCeti
