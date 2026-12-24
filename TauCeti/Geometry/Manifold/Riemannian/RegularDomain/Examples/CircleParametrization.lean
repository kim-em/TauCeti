/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm
public import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.SecondDerivative
import scripts.DocRoles

set_option doc.verso true

/-!
# The second fundamental form of a parametrised circle

The closed disc $`\{\|z\|^2 \le R^2\}` of $`\mathbb{C} = \mathbb{R}^2`, $`R > 0`, has boundary
second fundamental form $`\mathrm{II} = h / R`
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Ball")}`TauCeti.boundarySecondFundamentalForm_normSqSublevel_eq_inv_sqrt_smul_boundaryInducedForm`
with squared radius $`R^2`), and the closed unit disc has $`\mathrm{II} = h`
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Ball")}`TauCeti.boundarySecondFundamentalForm_normSqSublevel_one_eq_boundaryInducedForm`);
the disc centred at $`c` is a translate of it, and its version is not formalised. This file computes
the parametrised counterpart of these values, with the real inner product of $`\mathbb{C}`, for
Mathlib's parametrisation {forward_lean}`i = circleMap c R`, $`i(\theta) = c + R e^{i\theta}`:

* $`D^2 i(\theta)(1, 1) = i''(\theta) = -R e^{i\theta}`
  ({name}`TauCeti.fderiv_fderiv_apply_one_one`, {name}`TauCeti.deriv_deriv_circleMap`), which is
  already normal to the tangent line $`\mathbb{R} i'(\theta)`
  ({forward}`TauCeti.neg_circleMap_zero_mem_orthogonal_range_fderiv`), so the second fundamental
  form $`B_i` of $`i` over $`\mathbb{R}` ({name}`TauCeti.secondFundamentalForm`) is
  $`B_i(\theta)(1, 1) = -R e^{i\theta} = c - i(\theta)`
  ({forward}`TauCeti.secondFundamentalForm_circleMap_one_one`);
* paired with the inward unit normal $`\nu_{in} = -e^{i\theta}` of the disc (for $`R > 0`) this
  gives $`\langle B_i(1, 1), \nu_{in} \rangle = \|i'(\theta)\|^2 / R`
  ({forward}`TauCeti.inner_secondFundamentalForm_circleMap_inward`), the value $`h(i', i') / R` of
  $`\mathrm{II} = h / R` on the velocity, and paired with the outward normal
  $`\nu_{out} = e^{i\theta}` it gives $`-\|i'(\theta)\|^2 / R`
  ({forward}`TauCeti.inner_secondFundamentalForm_circleMap_outward`).

The identification $`\mathrm{II}_q(di\, u, di\, w) = \langle B_i(u, w), \nu_{in}(q) \rangle` of the
boundary second fundamental form with these pairings, for a parametrisation $`i` of the boundary, is
not formalised here; the pairings below agree with the values of $`\mathrm{II}` above but are not
proved equal to $`\mathrm{II}`.

For the unit circle $`i(\theta) = e^{i\theta}` ($`c = 0`, $`R = 1`), $`\|i'\| = 1`,
$`B_i(1, 1) = -i(\theta)`, and the two pairings are $`1` and $`-1`
({forward}`TauCeti.inner_secondFundamentalForm_circleMap_zero_one_inward`,
{forward}`TauCeti.inner_secondFundamentalForm_circleMap_zero_one_outward`).

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Example 3.1.4.
-/

public section

open Complex
open scoped InnerProductSpace

namespace TauCeti

/-- The vector $`-R e^{i\theta}` is normal to the tangent line of {lean}`circleMap c R` at
{lean}`θ`: it is orthogonal to the velocity $`R e^{i\theta} i`. -/
theorem neg_circleMap_zero_mem_orthogonal_range_fderiv (c : ℂ) (R θ : ℝ) :
    -circleMap 0 R θ ∈ (fderiv ℝ (circleMap c R) θ).rangeᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨s, rfl⟩
  simp [(hasDerivAt_circleMap c R θ).hasFDerivAt.fderiv, Complex.inner]
  ring

/-- *The second fundamental form of a parametrised circle* is
$`B_i(\theta)(1, 1) = -R e^{i\theta} = c - i(\theta)`: the second derivative is already normal. -/
theorem secondFundamentalForm_circleMap_one_one (c : ℂ) (R θ : ℝ) :
    secondFundamentalForm ℝ (circleMap c R) θ 1 1 = -circleMap 0 R θ := by
  rw [secondFundamentalForm_apply, fderiv_fderiv_apply_one_one, deriv_deriv_circleMap]
  exact Submodule.starProjection_eq_self_iff.mpr
    (neg_circleMap_zero_mem_orthogonal_range_fderiv c R θ)

/-- *Pairing with the inward normal.* With $`\nu_{in} = -e^{i\theta} = -R^{-1} (i(\theta) - c)`, the
inward unit normal of the disc $`\{\|z - c\| \le R\}` for $`R > 0`,
$`\langle B_i(1, 1), \nu_{in} \rangle = \|i'(\theta)\|^2 / R`. This agrees with the value
$`h(i', i') / R` of $`\mathrm{II} = h / R` on the velocity. -/
theorem inner_secondFundamentalForm_circleMap_inward (c : ℂ) (R θ : ℝ) :
    ⟪secondFundamentalForm ℝ (circleMap c R) θ 1 1, -(R⁻¹ • circleMap 0 R θ)⟫_ℝ =
      ‖deriv (circleMap c R) θ‖ ^ 2 / R := by
  rw [secondFundamentalForm_circleMap_one_one, inner_neg_neg, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  simp
  ring

/-- *Pairing with the outward normal.* With $`\nu_{out} = e^{i\theta}` instead,
$`\langle B_i(1, 1), \nu_{out} \rangle = -\|i'(\theta)\|^2 / R`, the negative of the inward pairing.
-/
theorem inner_secondFundamentalForm_circleMap_outward (c : ℂ) (R θ : ℝ) :
    ⟪secondFundamentalForm ℝ (circleMap c R) θ 1 1, R⁻¹ • circleMap 0 R θ⟫_ℝ =
      -(‖deriv (circleMap c R) θ‖ ^ 2 / R) := by
  rw [← inner_secondFundamentalForm_circleMap_inward, inner_neg_right, neg_neg]

/-- *Check: the unit circle, inward.* For $`i(\theta) = e^{i\theta}` and $`\nu_{in} = -i(\theta)`,
$`\langle B_i(1, 1), \nu_{in} \rangle = 1`, agreeing with the value $`h(i', i') = 1` of
$`\mathrm{II} = h`. -/
theorem inner_secondFundamentalForm_circleMap_zero_one_inward (θ : ℝ) :
    ⟪secondFundamentalForm ℝ (circleMap 0 1) θ 1 1, -circleMap 0 1 θ⟫_ℝ = 1 := by
  simpa using inner_secondFundamentalForm_circleMap_inward 0 1 θ

/-- *Check: the unit circle, outward.* For $`i(\theta) = e^{i\theta}` and $`\nu_{out} = i(\theta)`,
$`\langle B_i(1, 1), \nu_{out} \rangle = -1`. -/
theorem inner_secondFundamentalForm_circleMap_zero_one_outward (θ : ℝ) :
    ⟪secondFundamentalForm ℝ (circleMap 0 1) θ 1 1, circleMap 0 1 θ⟫_ℝ = -1 := by
  simpa using inner_secondFundamentalForm_circleMap_outward 0 1 θ

end TauCeti
