/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.CubeRoot
public import TauCeti.Geometry.Diffeology.Induced

import Mathlib.Analysis.Calculus.Deriv.Abs
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: non-plot and non-diffeomorphism counterexamples on $`\mathbb{R}`

Concrete counterexamples on $`\mathbb{R}` with its standard diffeology:

* {forward (full := TauCeti.Diffeology.not_dSmooth_abs)}`not_dSmooth_abs` and
  {forward (full := TauCeti.Diffeology.not_isPlot_abs)}`not_isPlot_abs`: {lean}`abs : ℝ → ℝ` is
  continuous ($`C^0`) without being diffeologically smooth, and $`u \mapsto |u 0|` from
  $`\mathbb{E}^1` to $`\mathbb{R}` is not a plot.
* {forward (full := TauCeti.Diffeology.cubeEquiv)}`cubeEquiv`,
  {forward (full := TauCeti.Diffeology.dSmooth_cubeEquiv)}`dSmooth_cubeEquiv`,
  {forward (full := TauCeti.Diffeology.not_dSmooth_cubeEquiv_symm)}`not_dSmooth_cubeEquiv_symm`,
  {forward (full := TauCeti.Diffeology.not_isInduction_cubeEquiv)}`not_isInduction_cubeEquiv`, and
  {forward (full := TauCeti.Diffeology.not_isSubduction_cubeEquiv)}`not_isSubduction_cubeEquiv`: the
  cubing map $`x \mapsto x^3` on $`\mathbb{R}` is a diffeologically smooth bijection whose inverse
  (the real cube root) is not diffeologically smooth, so
  {forward (full := TauCeti.Diffeology.cubeEquiv)}`cubeEquiv` is neither an induction nor a
  subduction.

## References

* P. Iglesias-Zemmour, _Diffeology_, Mathematical Surveys and Monographs *185*, American
  Mathematical Society (2013), §1.15, §1.29, and §1.48.
-/

public noncomputable section

open Filter Function
open scoped ContDiff

namespace TauCeti.Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

/-- The absolute value {lean}`abs : ℝ → ℝ` is continuous ($`C^0`) on $`\mathbb{R}` without being
diffeologically smooth. -/
theorem not_dSmooth_abs : ¬ _root_.Diffeology.DSmooth (abs : ℝ → ℝ) := fun h ↦
  not_differentiableAt_abs_zero ((_root_.Diffeology.dSmooth_iff_contDiff.mp h).differentiable
    (by simp) 0)

/-- The $`C^0` curve $`u \mapsto |u 0|` from $`\mathbb{E}^1` to $`\mathbb{R}` is not a plot of
$`\mathbb{R}`. -/
theorem not_isPlot_abs : ¬ _root_.Diffeology.IsPlot (fun u : 𝔼¹ ↦ |u 0|) := fun hp ↦
  not_dSmooth_abs <|
    hp.dSmooth.comp
      ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
        (EuclideanSpace.equiv (Fin 1) ℝ).symm).contDiff.dSmooth

/-- The cubing bijection $`x \mapsto x^3` on $`\mathbb{R}`, bundled as an equivalence
$`\mathbb{R} \simeq \mathbb{R}` whose inverse is the real cube root {name}`TauCeti.cubeRoot`. -/
def cubeEquiv : ℝ ≃ ℝ where
  toFun x := x ^ 3
  invFun := cubeRoot
  left_inv := cubeRoot_pow_three
  right_inv := pow_three_cubeRoot

/-- Evaluating {name}`cubeEquiv` at {lean}`x` returns $`x^3`. -/
@[simp]
theorem cubeEquiv_apply (x : ℝ) : cubeEquiv x = x ^ 3 :=
  (rfl)

/-- {name}`cubeEquiv` maps $`0` to $`0`. -/
theorem cubeEquiv_zero : cubeEquiv 0 = 0 := by
  simp

/-- Evaluating {lean}`cubeEquiv.symm` at {lean}`y` returns the real cube root {lean}`cubeRoot y`. -/
@[simp]
theorem cubeEquiv_symm_apply (y : ℝ) : cubeEquiv.symm y = cubeRoot y :=
  (rfl)

/-- {lean}`cubeEquiv : ℝ ≃ ℝ` is diffeologically smooth. -/
@[fun_prop]
theorem dSmooth_cubeEquiv : _root_.Diffeology.DSmooth cubeEquiv :=
  _root_.Diffeology.dSmooth_iff_contDiff.mpr (contDiff_id.pow 3)

/-- The real cube root {lean}`cubeEquiv.symm : ℝ → ℝ` is not diffeologically smooth, even though
{name}`cubeEquiv` is a smooth bijection. -/
theorem not_dSmooth_cubeEquiv_symm : ¬ _root_.Diffeology.DSmooth cubeEquiv.symm := fun h ↦
  not_differentiableAt_cubeRoot_zero
    ((_root_.Diffeology.dSmooth_iff_contDiff.mp h).differentiable (by simp) 0)

/-- {lean}`cubeEquiv : ℝ → ℝ` is a smooth bijection that is not an induction. -/
theorem not_isInduction_cubeEquiv : ¬ IsInduction (cubeEquiv : ℝ → ℝ) := fun h ↦
  not_dSmooth_cubeEquiv_symm <| h.dSmooth_iff.mpr <| by
    have heq : (cubeEquiv : ℝ → ℝ) ∘ cubeEquiv.symm = id := funext cubeEquiv.right_inv
    simpa only [heq] using _root_.Diffeology.dSmooth_id

/-- {lean}`cubeEquiv : ℝ → ℝ` is a smooth bijection that is not a subduction. -/
theorem not_isSubduction_cubeEquiv : ¬ IsSubduction (cubeEquiv : ℝ → ℝ) := fun h ↦
  not_dSmooth_cubeEquiv_symm <| (h.dSmooth_iff cubeEquiv.symm).mpr <| by
    have heq : cubeEquiv.symm ∘ (cubeEquiv : ℝ → ℝ) = id := funext cubeEquiv.left_inv
    simpa only [heq] using _root_.Diffeology.dSmooth_id

end TauCeti.Diffeology
