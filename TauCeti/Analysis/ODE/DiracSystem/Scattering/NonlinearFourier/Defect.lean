/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NonlinearFourier.Basic
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NumeratorLimit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Plancherel.Limit
import scripts.DocRoles

set_option doc.verso true

/-!
# The defect of the non-linear Fourier transform on the boundary

For a potential $`q` square-integrable on $`[0, \infty)`, the inequality
$`|a(\infty, z)|^2 - |b(\infty, z)|^2 \ge 1` of the upper half-plane passes to the nontangential
boundary values $`a(\infty, x)` ({name}`TauCeti.diracScatteringABoundary`) and
$`b(\infty, x) = q^*(x) a(\infty, x)`, where $`q^*` is the boundary function of the non-linear
Fourier transform ({name}`TauCeti.diracNonlinearFourierBoundary`). For almost every real $`x` this
gives:

* $`|a(\infty, x)|^2 (1 - |q^*(x)|^2) \ge 1`
  ({forward}`TauCeti.ae_one_le_norm_diracScatteringABoundary_sq_mul_one_sub`);
* $`|q^*(x)| < 1` ({forward}`TauCeti.ae_norm_diracNonlinearFourierBoundary_lt_one`);
* $`0 \le -\log(1 - |q^*(x)|^2) \le 2 \log |a(\infty, x)|`
  ({forward}`TauCeti.ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le`).

With the non-linear Plancherel inequality $`\int \log |a(\infty, x)| \, dx \le (\pi/2) \|q\|^2`
({name}`TauCeti.integral_log_norm_diracScatteringABoundary_le`), the defect $`-\log(1 - |q^*|^2)` is
integrable with $`\int -\log(1 - |q^*(x)|^2) \, dx \le \pi \|q\|^2`
({forward}`TauCeti.integrable_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq`,
{forward}`TauCeti.integral_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le`). Equality,
which needs $`|a(\infty, x)|^2 - |b(\infty, x)|^2 = 1` almost everywhere, is the non-linear
Plancherel identity.

## References

* A. Poltoratski, _Pointwise convergence of the non-linear Fourier transform_, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Topology Real

namespace TauCeti

variable {q : ℝ → ℂ}

variable (hq : MemLp q 2 (volume.restrict (Ici 0)))
include hq

/-- For a square-integrable potential and almost every real $`x`,
$`|a(\infty, x)|^2 (1 - |q^*(x)|^2) \ge 1`: the boundary form of
$`|a(\infty, z)|^2 - |b(\infty, z)|^2 \ge 1`. -/
theorem ae_one_le_norm_diracScatteringABoundary_sq_mul_one_sub :
    ∀ᵐ x : ℝ, 1 ≤ ‖diracScatteringABoundary q x‖ ^ 2 *
      (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) := by
  filter_upwards [ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq,
    ae_tendsto_nontangentialFilter_diracScatteringBLimit hq] with x ha hb
  have := nontangentialFilter_neBot one_pos x
  have hlim : Tendsto (fun z ↦ ‖diracScatteringALimit q z‖ ^ 2 - ‖diracScatteringBLimit q z‖ ^ 2)
      (nontangentialFilter 1 x) (𝓝 (‖diracScatteringABoundary q x‖ ^ 2 -
        ‖diracNonlinearFourierBoundary q x * diracScatteringABoundary q x‖ ^ 2)) := by
    rw [diracNonlinearFourierBoundary_def]
    exact ((ha.2 1).norm.pow 2).sub ((hb 1).norm.pow 2)
  have hle : 1 ≤ ‖diracScatteringABoundary q x‖ ^ 2 -
      ‖diracNonlinearFourierBoundary q x * diracScatteringABoundary q x‖ ^ 2 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_nontangentialFilter_abs_re_sub_le 1 x one_pos] with z hz
    exact one_le_norm_diracScatteringALimit_sq_sub_norm_diracScatteringBLimit_sq hq hz.1
  rw [norm_mul, mul_pow] at hle
  linarith

/-- For a square-integrable potential, the boundary function of the non-linear Fourier transform
has $`|q^*(x)| < 1` for almost every $`x`. -/
theorem ae_norm_diracNonlinearFourierBoundary_lt_one :
    ∀ᵐ x : ℝ, ‖diracNonlinearFourierBoundary q x‖ < 1 := by
  filter_upwards [ae_one_le_norm_diracScatteringABoundary_sq_mul_one_sub hq] with x hx
  by_contra h
  have h0 : 1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2 ≤ 0 := by
    nlinarith [norm_nonneg (diracNonlinearFourierBoundary q x)]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖diracScatteringABoundary q x‖) h0]

/-- For a square-integrable potential and almost every real $`x`,
$`0 \le -\log(1 - |q^*(x)|^2) \le 2 \log |a(\infty, x)|`. -/
theorem ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le :
    ∀ᵐ x : ℝ, 0 ≤ -Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) ∧
      -Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) ≤
        2 * Real.log ‖diracScatteringABoundary q x‖ := by
  filter_upwards [ae_one_le_norm_diracScatteringABoundary_sq_mul_one_sub hq,
    ae_norm_diracNonlinearFourierBoundary_lt_one hq] with x hx hlt
  set D := 1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2
  set A := ‖diracScatteringABoundary q x‖
  have hD : 0 < D := by
    have := pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero
    linarith
  have hD1 : D ≤ 1 := by
    have := sq_nonneg ‖diracNonlinearFourierBoundary q x‖
    linarith
  have hA : 0 < A ^ 2 :=
    zero_lt_one.trans_le (hx.trans (mul_le_of_le_one_right (sq_nonneg A) hD1))
  refine ⟨neg_nonneg.2 (Real.log_nonpos hD.le hD1), ?_⟩
  have hlog := Real.log_le_log one_pos hx
  rw [Real.log_one, Real.log_mul hA.ne' hD.ne', Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- For a square-integrable potential, the defect $`-\log(1 - |q^*|^2)` of the boundary function of
the non-linear Fourier transform is integrable on $`\mathbb{R}`. -/
theorem integrable_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq :
    Integrable (fun x ↦ -Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2)) := by
  refine ((integrable_log_norm_diracScatteringABoundary hq).const_mul 2).mono' ?_ ?_
  · exact (Real.measurable_log.comp_aemeasurable (aemeasurable_const.sub
      ((aestronglyMeasurable_diracNonlinearFourierBoundary hq).aemeasurable.norm.pow_const
        2))).neg.aestronglyMeasurable
  · filter_upwards [ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le hq] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2

/-- *The non-linear Plancherel inequality for the boundary function.* For a potential
square-integrable on $`[0, \infty)`,
$`\int_{\mathbb{R}} -\log(1 - |q^*(x)|^2) \, dx \le \pi \int_0^\infty |q|^2`. -/
theorem integral_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le :
    ∫ x, -Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) ≤
      π * ∫ s in Ioi 0, ‖q s‖ ^ 2 := by
  calc ∫ x, -Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2)
      ≤ ∫ x, 2 * Real.log ‖diracScatteringABoundary q x‖ :=
        integral_mono_ae (integrable_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq hq)
          ((integrable_log_norm_diracScatteringABoundary hq).const_mul 2)
          ((ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le hq).mono fun _ hx ↦ hx.2)
    _ = 2 * ∫ x, Real.log ‖diracScatteringABoundary q x‖ := integral_const_mul _ _
    _ ≤ 2 * (π / 2 * ∫ s in Ioi 0, ‖q s‖ ^ 2) := by
        gcongr
        exact integral_log_norm_diracScatteringABoundary_le hq
    _ = π * ∫ s in Ioi 0, ‖q s‖ ^ 2 := by ring

end TauCeti
