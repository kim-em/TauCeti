/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SecondOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# The residual variance of a linear model

Let $`Y = \mu + \varepsilon` with $`\varepsilon` white noise of variance $`\sigma^2` in a
finite-dimensional real inner product space $`F` of dimension $`n`, and let $`L` be a subspace of
dimension $`p`. The residual sum of squares $`\|Y - P_L Y\|^2` has mean
$`\|\mu - P_L \mu\|^2 + \sigma^2 (n - p)`, which is $`\sigma^2 (n - p)` when the mean $`\mu` lies in
$`L`. For $`\mu \in L`, the fitted value $`P_L Y` has mean squared error $`\sigma^2 p`, and, when
$`n > p`, the residual sum of squares divided by $`n - p` is an unbiased estimator of $`\sigma^2`.
These follow from {name}`TauCeti.IsCenteredWithCovariance.integral_norm_starProjection_add_sq`.

## Main results

* {forward}`TauCeti.IsCenteredWithCovariance.integral_norm_sub_starProjection_sq`: the residual sum
  of squares has mean $`\|\mu - P_L \mu\|^2 + \sigma^2 (n - p)`.
* {forward}`TauCeti.IsCenteredWithCovariance.integral_norm_starProjection_sub_sq`: the fitted value
  has mean squared error $`\sigma^2 p`.
* {forward}`TauCeti.IsCenteredWithCovariance.integral_norm_sub_starProjection_sq_div`: the unbiased
  estimator of $`\sigma^2`.

## References

* C. R. Shalizi, _The Truth About Linear Regression_, draft of 20 October 2025, §16.1 for the
  residual variance.
-/

public section

open MeasureTheory Module

namespace TauCeti.IsCenteredWithCovariance

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → F} {σ : ℝ}

/-- *The residual sum of squares.* For white noise {lean}`ε` of variance $`\sigma^2`, a subspace
{lean}`L` and a mean {lean}`μ`, the residual sum of squares $`\|Y - P_L Y\|^2` of
$`Y = \mu + \varepsilon` has mean $`\|\mu - P_L \mu\|^2 + \sigma^2 (n - p)`, where $`n = \dim F` and
$`p = \dim L`. -/
theorem integral_norm_sub_starProjection_sq
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) (L : Submodule ℝ F) (μ : F) :
    ∫ ω, ‖μ + ε ω - L.starProjection (μ + ε ω)‖ ^ 2 ∂P =
      ‖μ - L.starProjection μ‖ ^ 2 + σ ^ 2 * (finrank ℝ F - finrank ℝ L) := by
  have h' := h.integral_norm_starProjection_add_sq Lᗮ μ
  simp only [Submodule.starProjection_orthogonal_val] at h'
  rw [h', ← L.finrank_add_finrank_orthogonal]
  push_cast
  ring

/-- *The fitted value.* For white noise {lean}`ε` of variance $`\sigma^2` and a mean {lean}`μ` in a
subspace {lean}`L`, the fitted value $`P_L Y` of $`Y = \mu + \varepsilon` has mean squared error
$`\sigma^2 p`, where $`p = \dim L`. -/
theorem integral_norm_starProjection_sub_sq
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) {L : Submodule ℝ F} {μ : F}
    (hμ : μ ∈ L) :
    ∫ ω, ‖L.starProjection (μ + ε ω) - μ‖ ^ 2 ∂P = σ ^ 2 * finrank ℝ L := by
  have h' := h.integral_norm_starProjection_add_sq L 0
  simp only [zero_add, map_zero, norm_zero, zero_pow two_ne_zero, add_zero] at h'
  rw [← h']
  congr 1 with ω
  rw [map_add, L.starProjection_eq_self_iff.2 hμ, add_sub_cancel_left]

/-- *The unbiased estimator of the variance.* For white noise {lean}`ε` of variance $`\sigma^2`, a
mean {lean}`μ` in a subspace {lean}`L` of dimension $`p` and $`n = \dim F > p`, the residual sum of
squares divided by $`n - p` is an unbiased estimator of $`\sigma^2`. -/
theorem integral_norm_sub_starProjection_sq_div
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) {L : Submodule ℝ F} {μ : F}
    (hμ : μ ∈ L) (hL : finrank ℝ L < finrank ℝ F) :
    ∫ ω, ‖μ + ε ω - L.starProjection (μ + ε ω)‖ ^ 2 / (finrank ℝ F - finrank ℝ L) ∂P = σ ^ 2 := by
  have hpos : (0 : ℝ) < finrank ℝ F - finrank ℝ L := sub_pos.2 (by exact_mod_cast hL)
  rw [integral_div, h.integral_norm_sub_starProjection_sq L μ, L.starProjection_eq_self_iff.2 hμ,
    sub_self, norm_zero, zero_pow two_ne_zero, zero_add, mul_div_assoc, div_self hpos.ne', mul_one]

end TauCeti.IsCenteredWithCovariance
