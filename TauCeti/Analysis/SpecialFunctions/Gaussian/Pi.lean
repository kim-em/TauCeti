/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Topology.MetricSpace.Pseudo.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Real Gaussian integrals with coordinatewise rates

On $`\mathbb{R}^{\kappa}`, for a finite type $`\kappa`, the Gaussian $`e^{-\sum_i c_i y_i^2}` with
coordinatewise rates $`c_i` is the product of the one-dimensional Gaussians $`e^{-c_i y_i^2}`. By
Fubini ({name}`MeasureTheory.integral_fintype_prod_volume_eq_prod`) and Mathlib's one-dimensional
{name}`integral_gaussian`, its integral is $`\prod_i \sqrt{\pi / c_i}`
({forward}`TauCeti.integral_exp_neg_sum_mul_sq`), and it is integrable when every rate is positive
({forward}`TauCeti.integrable_exp_neg_sum_mul_sq`). Mathlib records the complex version with linear
terms,
{name (scope := "Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform")}`integral_cexp_neg_sum_mul_add`.

Halving every rate multiplies the integral by $`\sqrt{2}^{|\kappa|}`
({forward}`TauCeti.integral_exp_neg_sum_div_two_mul_sq`). Outside the ball of radius $`\rho` around
$`0`, with every rate at least $`c`, half of the decay is spent on the factor $`e^{-c \rho^2 / 2}`:
the Gaussian is at most $`e^{-c \rho^2 / 2}` times the Gaussian of half the rates
({forward}`TauCeti.exp_neg_sum_mul_sq_le_of_notMem_ball`). Together they bound the integral of the
Gaussian outside a ball by $`\sqrt{2}^{|\kappa|} e^{-c \rho^2 / 2}` times its full integral.
-/

public section

namespace TauCeti

open MeasureTheory Real

variable {κ : Type*} [Fintype κ]

/-- *The Gaussian integral with coordinatewise rates*:
$`\int_{\mathbb{R}^{\kappa}} e^{-\sum_i c_i y_i^2} \, dy = \prod_i \sqrt{\pi / c_i}`. -/
theorem integral_exp_neg_sum_mul_sq (c : κ → ℝ) :
    ∫ y : κ → ℝ, Real.exp (-∑ i, c i * y i ^ 2) = ∏ i, √(π / c i) := by
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum, ← neg_mul]
  rw [integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) ↦ Real.exp (-c i * x ^ 2))]
  simp_rw [integral_gaussian]

/-- The Gaussian $`e^{-\sum_i c_i y_i^2}` on $`\mathbb{R}^{\kappa}` is integrable when every rate
$`c_i` is positive. -/
theorem integrable_exp_neg_sum_mul_sq {c : κ → ℝ} (hc : ∀ i, 0 < c i) :
    Integrable fun y : κ → ℝ ↦ Real.exp (-∑ i, c i * y i ^ 2) := by
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum, ← neg_mul]
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun i (x : ℝ) ↦ Real.exp (-c i * x ^ 2))
    fun i ↦ integrable_exp_neg_mul_sq (hc i)

/-- *The Gaussian integral with halved rates*:
$`\int_{\mathbb{R}^{\kappa}} e^{-\sum_i c_i y_i^2 / 2} \, dy = \sqrt{2}^{|\kappa|} \prod_i \sqrt{\pi / c_i}`.
-/
theorem integral_exp_neg_sum_div_two_mul_sq (c : κ → ℝ) :
    ∫ y : κ → ℝ, Real.exp (-∑ i, c i / 2 * y i ^ 2) =
      √2 ^ Fintype.card κ * ∏ i, √(π / c i) := by
  rw [integral_exp_neg_sum_mul_sq, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.sqrt_mul zero_le_two]
  congr 1
  ring

/-- *The Gaussian away from the origin.* Outside the ball of nonnegative radius {lean}`ρ` around
$`0`, the Gaussian $`e^{-\sum_i w_i y_i^2}` with nonnegative rates $`w_i \ge c` is at most
$`e^{-c \rho^2 / 2}` times the Gaussian $`e^{-\sum_i w_i y_i^2 / 2}` of half the rates. -/
theorem exp_neg_sum_mul_sq_le_of_notMem_ball {w : κ → ℝ} {c ρ : ℝ} (hρ : 0 ≤ ρ)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, c ≤ w i) {y : κ → ℝ} (hy : y ∉ Metric.ball 0 ρ) :
    Real.exp (-∑ i, w i * y i ^ 2) ≤
      Real.exp (-(c * ρ ^ 2) / 2) * Real.exp (-∑ i, w i / 2 * y i ^ 2) := by
  have hS : c * ρ ^ 2 ≤ ∑ i, w i * y i ^ 2 := by
    simpa [Real.dist_eq, sq_abs] using mul_sq_le_sum_mul_dist_sq_of_notMem_ball hρ hw hc hy
  have hhalf : ∑ i, w i / 2 * y i ^ 2 = (∑ i, w i * y i ^ 2) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← Real.exp_add, Real.exp_le_exp, hhalf]
  linarith

end TauCeti
