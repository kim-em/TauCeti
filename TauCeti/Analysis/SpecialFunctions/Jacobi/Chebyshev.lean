/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.RingTheory.Polynomial.Jacobi.Chebyshev
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobi measure and norms at the parameters $`-1/2, -1/2`

At $`\alpha = \beta = -1/2` the Jacobi weight $`(1 - x)^{\alpha} (1 + x)^{\beta}` on $`(-1, 1)` is
the Chebyshev weight $`(1 - x^2)^{-1/2}`, and the Jacobi polynomial $`P_n^{(-1/2,-1/2)}` is
$`(1/2)_n / n!` times the Chebyshev polynomial $`T_n`
({name}`Polynomial.jacobi_neg_half_neg_half_eq_T`). This file identifies the Jacobi measure with
Mathlib's Chebyshev measure {name}`Polynomial.Chebyshev.measureT` and computes the norms
{forward_lean}`hₙ = Polynomial.jacobiNormSq (-1/2) (-1/2) n` from Mathlib's Chebyshev integrals:
$`h_0 = \pi` and $`h_n = ((1/2)_n / n!)^2 \pi / 2` for $`n \ge 1`. This is the edge
$`\alpha + \beta = -1` of the norm formula, where the case $`n = 0` is separate.

## Main statements

* {forward}`Polynomial.jacobiMeasure_neg_half_neg_half_eq_measureT`:
  {forward_lean (ns := Polynomial)}`jacobiMeasure (-1/2) (-1/2) = Chebyshev.measureT`.
* {forward}`Polynomial.jacobiNormSq_neg_half_neg_half_zero`: $`h_0 = \pi`.
* {forward}`Polynomial.jacobiNormSq_neg_half_neg_half_succ`:
  $`h_{n+1} = ((1/2)_{n+1} / (n + 1)!)^2 \pi / 2`.

## References

* NIST Digital Library of Mathematical Functions, equation 18.7.3 and Table 18.3.1.
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace Polynomial

/-- *The Jacobi measure at $`-1/2, -1/2` is the Chebyshev measure.* The Jacobi measure
$`(1 - x)^{-1/2} (1 + x)^{-1/2} dx` on $`(-1, 1)` is Mathlib's
{name}`Polynomial.Chebyshev.measureT`, the measure $`dx / \sqrt{1 - x^2}` on $`(-1, 1]`. -/
theorem jacobiMeasure_neg_half_neg_half_eq_measureT :
    jacobiMeasure (-1 / 2) (-1 / 2) = Chebyshev.measureT := by
  rw [TauCeti.chebyshevMeasureT_eq_withDensity, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    jacobiMeasure_def]
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_)
  have h₁ : 0 ≤ 1 - x := by linarith [hx.2]
  have h₂ : 0 ≤ 1 + x := by linarith [hx.1]
  have h₃ : 0 ≤ 1 - x ^ 2 := by nlinarith
  -- both densities are lambda terms applied to `x`; reduce them so that `rw` can match
  beta_reduce
  rw [← mul_rpow h₁ h₂, sqrt_eq_rpow, inv_rpow h₃, ← rpow_neg h₃,
    show (1 - x) * (1 + x) = 1 - x ^ 2 by ring, neg_div]

/-- The norm $`h_0` of the Jacobi polynomials at $`-1/2, -1/2` is $`\pi`, the total mass of the
Chebyshev measure. -/
theorem jacobiNormSq_neg_half_neg_half_zero : jacobiNormSq (-1 / 2) (-1 / 2) 0 = π := by
  rw [jacobiNormSq_zero, show (-1 / 2 : ℝ) + -1 / 2 + 1 = 0 by norm_num,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, rpow_zero, one_mul, beta_one_half_one_half]

/-- The norms $`h_{n+1}` of the Jacobi polynomials at $`-1/2, -1/2` are
$`((1/2)_{n+1} / (n + 1)!)^2 \pi / 2`: the square of the scale in
{name}`Polynomial.jacobi_neg_half_neg_half_eq_C_mul_T` times the norm $`\pi / 2` of $`T_{n+1}` under
{name}`Polynomial.Chebyshev.measureT`. -/
theorem jacobiNormSq_neg_half_neg_half_succ (n : ℕ) :
    jacobiNormSq (-1 / 2) (-1 / 2) (n + 1) =
      ((ascPochhammer ℝ (n + 1)).eval (1 / 2) / (n + 1).factorial) ^ 2 * (π / 2) := by
  have hP := jacobi_neg_half_neg_half_eq_C_mul_T (R := ℝ) (n + 1)
  rw [map_div₀ (algebraMap ℚ ℝ) (eval _ _), ← eval₂_hom (algebraMap ℚ ℝ), ← eval_map,
    ascPochhammer_map] at hP
  simp only [map_div₀, map_neg, map_one, map_ofNat, map_natCast] at hP
  have h := integral_jacobi_mul_jacobi_jacobiMeasure (α := -1 / 2) (β := -1 / 2) (by norm_num)
    (by norm_num) (n + 1) (n + 1)
  simp only [↓reduceIte] at h
  rw [← h, jacobiMeasure_neg_half_neg_half_eq_measureT, hP]
  simp only [eval_mul, eval_C]
  simp_rw [show ∀ a b : ℝ, a * b * (a * b) = a ^ 2 * (b * b) by intros; ring]
  rw [integral_const_mul, Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero n.succ_ne_zero]

end Polynomial
