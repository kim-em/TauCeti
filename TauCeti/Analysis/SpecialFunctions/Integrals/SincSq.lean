/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral of $`\operatorname{sinc}^2`

Unlike {name}`Real.sinc` itself, whose integral over $`[0, \infty)` exists only as an improper
limit, its square is Lebesgue integrable on $`\mathbb{R}`, being bounded by $`2 / (1 + x^2)`, and

$`\int \operatorname{sinc}(x)^2 \, dx = \pi`.

The derivative of $`x \mapsto \sin(x) \operatorname{sinc}(x) = \sin^2(x) / x` is
$`2 \operatorname{sinc}(2x) - \operatorname{sinc}^2(x)` away from $`0`, so
$`\int_0^R \operatorname{sinc}^2 = \int_0^{2R} \operatorname{sinc} - \sin(R) \operatorname{sinc}(R)`.
As $`R \to \infty` the Dirichlet integral {name}`TauCeti.Contour.tendsto_integral_sinc_atTop` gives
$`\int_0^\infty \operatorname{sinc}^2 = \pi / 2`, and evenness doubles it.

## Main results

* {forward}`TauCeti.integrable_sinc_sq`: {lean}`Real.sinc ^ 2` is integrable on $`\mathbb{R}`.
* {forward}`TauCeti.integral_Ioi_sinc_sq`:
  $`\int_{(0, \infty)} \operatorname{sinc}(x)^2 \, dx = \pi / 2`.
* {forward}`TauCeti.integral_sinc_sq`: $`\int \operatorname{sinc}(x)^2 \, dx = \pi`.
-/

public section

open MeasureTheory Filter Set Real
open scoped Topology

namespace TauCeti

/-- The square of the sinc function is Lebesgue integrable on $`\mathbb{R}`. -/
theorem integrable_sinc_sq : Integrable fun x : ℝ ↦ sinc x ^ 2 := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono'
    (continuous_sinc.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sinc_sq_le_two_div_one_add_sq x).trans_eq (div_eq_mul_inv _ _)

/-- Away from $`0`, {lean}`fun x : ℝ ↦ sin x * sinc x` has derivative
$`2 \operatorname{sinc}(2x) - \operatorname{sinc}^2(x)`. -/
private theorem hasDerivAt_sin_mul_sinc {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ sin y * sinc y) (2 * sinc (2 * x) - sinc x ^ 2) x := by
  have heq : (fun y ↦ sin y * sinc y) =ᶠ[𝓝 x] fun y ↦ sin y ^ 2 / y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [sinc_of_ne_zero hy]
    ring
  refine ((((hasDerivAt_sin x).pow 2).div (hasDerivAt_id x) hx).congr_of_eventuallyEq
    heq).congr_deriv ?_
  rw [sinc_of_ne_zero (mul_ne_zero two_ne_zero hx), sinc_of_ne_zero hx, sin_two_mul]
  simp only [id, Pi.pow_apply]
  field_simp
  ring

/-- For $`0 \le R`,
$`\int_0^R \operatorname{sinc}^2 = \int_0^{2R} \operatorname{sinc} - \sin(R) \operatorname{sinc}(R)`. -/
private theorem intervalIntegral_sinc_sq_eq {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in 0..R, sinc x ^ 2 = (∫ x in 0..2 * R, sinc x) - sin R * sinc R := by
  have hint₁ : IntervalIntegrable (fun x ↦ sinc x ^ 2) volume 0 R :=
    (continuous_sinc.pow 2).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable (fun x ↦ 2 * sinc (2 * x)) volume 0 R :=
    (continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_id))
      ).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (continuous_sin.mul continuous_sinc).continuousOn
    (fun x hx ↦ hasDerivAt_sin_mul_sinc hx.1.ne') (hint₂.sub hint₁)
  have hdil : ∫ x in 0..R, 2 * sinc (2 * x) = ∫ x in 0..2 * R, sinc x := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x ↦ sinc x) two_ne_zero]
    simp
  rw [intervalIntegral.integral_sub hint₂ hint₁, hdil] at hftc
  simp only [Pi.mul_apply, sin_zero, zero_mul, sub_zero] at hftc
  linarith

/-- The truncated integrals $`\int_0^R \operatorname{sinc}^2` tend to $`\pi / 2`. -/
private theorem tendsto_intervalIntegral_sinc_sq_atTop :
    Tendsto (fun R ↦ ∫ x in 0..R, sinc x ^ 2) atTop (𝓝 (π / 2)) := by
  have h₁ : Tendsto (fun R ↦ ∫ x in 0..2 * R, sinc x) atTop (𝓝 (π / 2)) :=
    Contour.tendsto_integral_sinc_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have h₂ : Tendsto (fun R ↦ sin R * sinc R) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop 0] with R hR
      rw [sinc_of_ne_zero hR.ne', ← mul_div_assoc]
      exact div_nonneg (mul_self_nonneg _) hR.le
    · filter_upwards [eventually_gt_atTop 0] with R hR
      rw [sinc_of_ne_zero hR.ne', ← mul_div_assoc, ← sq, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.2 hR.le) (sin_sq_le_one R)
  simpa using (h₁.sub h₂).congr' <| by
    filter_upwards [eventually_ge_atTop 0] with R hR
    exact (intervalIntegral_sinc_sq_eq hR).symm

/-- $`\int_0^\infty \operatorname{sinc}^2(x) \, dx = \pi / 2`. -/
theorem integral_Ioi_sinc_sq : ∫ x in Ioi 0, sinc x ^ 2 = π / 2 :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 integrable_sinc_sq.integrableOn tendsto_id)
    tendsto_intervalIntegral_sinc_sq_atTop

/-- $`\int_{\mathbb{R}} \operatorname{sinc}^2(x) \, dx = \pi`. -/
theorem integral_sinc_sq : ∫ x, sinc x ^ 2 = π := by
  have h := integral_comp_abs (f := fun x ↦ sinc x ^ 2)
  have hfun : (fun x : ℝ ↦ sinc |x| ^ 2) = fun x ↦ sinc x ^ 2 :=
    funext fun x ↦ by rcases abs_choice x with h | h <;> simp [h]
  simp only [hfun, integral_Ioi_sinc_sq] at h
  linarith

end TauCeti
