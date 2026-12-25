/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Mean square bounds for Lipschitz images

For a $`K`-Lipschitz map $`\varphi` and functions $`X`, $`Y` on a measure space, this file bounds
the second moment and the mean of $`\varphi \circ X - \varphi \circ Y` by the second moment of
$`X - Y`. Second moments are lower Lebesgue integrals of squared extended norms, so no integrability
hypothesis is needed.

## Main results

* {forward}`LipschitzWith.lintegral_eNorm_sub_sq_le`:
  $`\int^{-} \|\varphi(X) - \varphi(Y)\|_e^2 \le K^2 \int^{-} \|X - Y\|_e^2`.
* {forward}`LipschitzWith.lintegral_eNorm_sub_sq_le_mul_sq`: if $`\int^{-} \|X - Y\|_e^2 \le r^2`,
  then $`\int^{-} \|\varphi(X) - \varphi(Y)\|_e^2 \le (K r)^2`.
* {forward}`LipschitzWith.lintegral_eNorm_sub_sq_le_of_le`: if $`X` and $`Y` approximate a common
  $`S` with mean square errors at most $`r^2` and $`s^2`, then
  $`\int^{-} \|\varphi(X) - \varphi(Y)\|_e^2 \le (K (r + s))^2`.
* {forward}`LipschitzWith.eNorm_integral_sub_le`:
  $`\left\|\int (\varphi(X) - \varphi(Y))\right\|_e \le K r \mu(\operatorname{univ})^{1/2}` if
  $`\int^{-} \|X - Y\|_e^2 \le r^2`.
* {forward}`LipschitzWith.abs_integral_sub_le`, {forward}`LipschitzWith.integral_sub_sq_le`: the
  forms for a real function $`\varphi` and real bounds,
  $`\left|\int (\varphi(X) - \varphi(S))\right| \le K \sqrt{a}` on a probability space and
  $`\int (\varphi(X) - \varphi(Y))^2 \le K^2 (\sqrt{a} + \sqrt{b})^2`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace LipschitzWith

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [SeminormedAddCommGroup E] {K : ℝ≥0}

section Seminormed

variable [SeminormedAddCommGroup F] {φ : E → F}

/-- A {lean}`K`-Lipschitz map contracts mean square distances by the factor $`K^2`:
$`\int^{-} \|\varphi(X) - \varphi(Y)\|_e^2 \le K^2 \int^{-} \|X - Y\|_e^2`, for arbitrary functions
{lean}`X` and {lean}`Y`. -/
theorem lintegral_eNorm_sub_sq_le (hφ : LipschitzWith K φ) (X Y : Ω → E) :
    ∫⁻ ω, ‖φ (X ω) - φ (Y ω)‖ₑ ^ 2 ∂μ ≤ (K : ℝ≥0∞) ^ 2 * ∫⁻ ω, ‖X ω - Y ω‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun ω ↦ ?_
  rw [← mul_pow, ← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub]
  exact pow_le_pow_left (hφ (X ω) (Y ω)) 2

/-- A {lean}`K`-Lipschitz map sends a mean square distance bound $`\int^{-} \|X - Y\|_e^2 \le r^2`
to $`\int^{-} \|\varphi(X) - \varphi(Y)\|_e^2 \le (K r)^2`, for arbitrary functions {lean}`X` and
{lean}`Y`. -/
theorem lintegral_eNorm_sub_sq_le_mul_sq (hφ : LipschitzWith K φ) {X Y : Ω → E} {r : ℝ≥0∞}
    (hr : ∫⁻ ω, ‖X ω - Y ω‖ₑ ^ 2 ∂μ ≤ r ^ 2) :
    ∫⁻ ω, ‖φ (X ω) - φ (Y ω)‖ₑ ^ 2 ∂μ ≤ ((K : ℝ≥0∞) * r) ^ 2 := by
  rw [mul_pow]
  exact (hφ.lintegral_eNorm_sub_sq_le X Y).trans (mul_le_mul_right hr _)

/-- Coupled second moments of a Lipschitz image. If {lean}`X` and {lean}`Y` approximate a common
{lean}`S` in mean square, $`\int^{-} \|S - X\|_e^2 \le r^2` and $`\int^{-} \|S - Y\|_e^2 \le s^2`,
then $`\int^{-} \|\varphi(X) - \varphi(Y)\|_e^2 \le (K (r + s))^2` for a {lean}`K`-Lipschitz map
{lean}`φ`. Only the extended norm of the difference $`\varphi S - \varphi Y` needs to be almost
everywhere measurable. -/
theorem lintegral_eNorm_sub_sq_le_of_le (hφ : LipschitzWith K φ) {S X Y : Ω → E}
    (hY : AEMeasurable (fun ω ↦ ‖φ (S ω) - φ (Y ω)‖ₑ) μ) {r s : ℝ≥0∞}
    (hr : ∫⁻ ω, ‖S ω - X ω‖ₑ ^ 2 ∂μ ≤ r ^ 2) (hs : ∫⁻ ω, ‖S ω - Y ω‖ₑ ^ 2 ∂μ ≤ s ^ 2) :
    ∫⁻ ω, ‖φ (X ω) - φ (Y ω)‖ₑ ^ 2 ∂μ ≤ ((K : ℝ≥0∞) * (r + s)) ^ 2 := by
  rw [mul_add]
  refine (lintegral_mono fun ω ↦ pow_le_pow_left ?_ 2).trans
    (TauCeti.lintegral_add_sq_le_of_le hY (hφ.lintegral_eNorm_sub_sq_le_mul_sq hr)
      (hφ.lintegral_eNorm_sub_sq_le_mul_sq hs))
  rw [← sub_sub_sub_cancel_left (φ (Y ω)) (φ (X ω)) (φ (S ω))]
  exact eNorm_sub_le.trans_eq (add_comm _ _)

end Seminormed

/-- The mean of the difference of two Lipschitz images: if $`\int^{-} \|X - Y\|_e^2 \le r^2`, then
$`\left\|\int (\varphi(X) - \varphi(Y))\right\|_e \le K r \mu(\operatorname{univ})^{1/2}` for a
{lean}`K`-Lipschitz map {lean}`φ`. No measurability is assumed. -/
theorem eNorm_integral_sub_le [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F}
    (hφ : LipschitzWith K φ) {X Y : Ω → E} {r : ℝ≥0∞}
    (hr : ∫⁻ ω, ‖X ω - Y ω‖ₑ ^ 2 ∂μ ≤ r ^ 2) :
    ‖∫ ω, (φ (X ω) - φ (Y ω)) ∂μ‖ₑ ≤ K * r * μ Set.univ ^ (2⁻¹ : ℝ) := by
  by_cases hg : AEStronglyMeasurable (fun ω ↦ φ (X ω) - φ (Y ω)) μ
  swap
  · rw [integral_non_aestronglyMeasurable hg, eNorm_zero]
    exact zero_le
  have h2 : (∫⁻ ω, ‖φ (X ω) - φ (Y ω)‖ₑ ^ 2 ∂μ) ^ (2⁻¹ : ℝ) ≤ K * r := by
    rw [ENNReal.rpow_inv_le_iff two_pos, ENNReal.rpow_two]
    exact hφ.lintegral_eNorm_sub_sq_le_mul_sq hr
  -- Hölder's inequality for `‖φ X - φ Y‖ₑ * 1`.
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hg.eNorm
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, one_mul,
    one_div] at hH
  exact (eNorm_integral_le_lintegral_eNorm _).trans (hH.trans (mul_le_mul_left h2 _))

section Real

variable {φ : E → ℝ}

/-- The bias of a Lipschitz functional: on a probability space, if $`\int^{-} \|S - X\|_e^2 \le a`,
then $`\left|\int (\varphi(X) - \varphi(S))\right| \le K \sqrt{a}` for a {lean}`K`-Lipschitz
function {lean}`φ`. No measurability is assumed.
-/
theorem abs_integral_sub_le [IsProbabilityMeasure μ] (hφ : LipschitzWith K φ) {S X : Ω → E}
    {a : ℝ} (ha : ∫⁻ ω, ‖S ω - X ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal a) :
    |∫ ω, (φ (X ω) - φ (S ω)) ∂μ| ≤ K * √a := by
  have hle : ∫⁻ ω, ‖X ω - S ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal √a ^ 2 := by
    simp only [eNorm_sub_rev (X _)]
    exact ha.trans_eq (ENNReal.ofReal_sqrt_sq a).symm
  have hb := hφ.eNorm_integral_sub_le hle
  rw [measure_univ, ENNReal.one_rpow, mul_one, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg] at hb
  rw [← Real.norm_eq_abs, ← toReal_eNorm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb

/-- Coupled second moments of a Lipschitz functional: if $`\int^{-} \|S - X\|_e^2 \le a` and
$`\int^{-} \|S - Y\|_e^2 \le b`, then
$`\int (\varphi(X) - \varphi(Y))^2 \le K^2 (\sqrt{a} + \sqrt{b})^2` for a {lean}`K`-Lipschitz
function {lean}`φ`, provided $`\|\varphi(S) - \varphi(Y)\|_e` is almost everywhere measurable. -/
theorem integral_sub_sq_le (hφ : LipschitzWith K φ) {S X Y : Ω → E}
    (hY : AEMeasurable (fun ω ↦ ‖φ (S ω) - φ (Y ω)‖ₑ) μ) {a b : ℝ}
    (ha : ∫⁻ ω, ‖S ω - X ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal a)
    (hb : ∫⁻ ω, ‖S ω - Y ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal b) :
    ∫ ω, (φ (X ω) - φ (Y ω)) ^ 2 ∂μ ≤ (K : ℝ) ^ 2 * (√a + √b) ^ 2 := by
  have hv := hφ.lintegral_eNorm_sub_sq_le_of_le hY (ha.trans_eq (ENNReal.ofReal_sqrt_sq a).symm)
    (hb.trans_eq (ENNReal.ofReal_sqrt_sq b).symm)
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
    ← ENNReal.ofReal_pow (by positivity)] at hv
  rw [← mul_pow]
  refine (Real.le_norm_self _).trans ((norm_integral_le_lintegral_norm _).trans ?_)
  refine ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) (le_trans (le_of_eq ?_) hv)
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
    ← Real.eNorm_eq_ofReal_abs]

end Real

end LipschitzWith
