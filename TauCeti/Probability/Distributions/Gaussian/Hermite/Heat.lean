/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.RingTheory.Polynomial.Hermite.Heat
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Affine
import scripts.DocRoles

set_option doc.verso true

/-!
# Hermite polynomials with a variance parameter against a centred Gaussian

Under the centred Gaussian $`N(0, v)`, the Hermite polynomials $`H_n(x; v)`, given by
{name}`TauCeti.hermiteHeat` applied to $`n` and $`v` whose variance parameter is the variance of the
law are orthogonal, with $`\int H_m(x; v) H_n(x; v) \, dN(0, v) = \delta_{mn} n! v^n`, and
$`H_n(\cdot; v)` has mean zero for $`n \ge 1`. These are the moments of the Wick powers of a
Gaussian random variable. The case $`v = 0` is included: there $`N(0, 0)` is the Dirac mass at $`0`
and $`H_n(x; 0) = x^n`.

The proof scales the standard Gaussian by $`\sqrt{v}`
({name}`TauCeti.Probability.gaussianReal_zero_one_map_const_mul`) and uses
$`H_n(\sqrt{v} z; v) = \sqrt{v}^n \operatorname{He}_n(z)` ({name}`TauCeti.eval_hermiteHeat_sq_mul`)
to reduce to the orthogonality relation {name}`TauCeti.integral_hermite_mul_hermite_gaussianReal` of
the probabilists' Hermite polynomials.

## Main statements

* {forward}`TauCeti.integral_eval_hermiteHeat_mul_eval_hermiteHeat_gaussianReal`: the orthogonality
  relation at variance $`v`.
* {forward}`TauCeti.integral_eval_hermiteHeat_gaussianReal`: the mean of $`H_n(\cdot; v)` under
  $`N(0, v)`.

## References

* D. Nualart, _The Malliavin Calculus and Related Topics_, 2nd ed., Springer, 2006, Lemma 1.1.1,
  p. 5 (the case of a single Gaussian variable, rescaled to variance $`v`).
-/

public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal

namespace TauCeti

/-- *Orthogonality at variance {lean}`v`.* Under the centred Gaussian $`N(0, v)`, the Hermite
polynomials with variance parameter {lean}`v` are orthogonal:
$`\int H_m(x; v) H_n(x; v) \, dN(0, v) = \delta_{mn} n! v^n`. -/
theorem integral_eval_hermiteHeat_mul_eval_hermiteHeat_gaussianReal (m n : ℕ) (v : ℝ≥0) :
    ∫ x, (hermiteHeat m (v : ℝ)).eval x * (hermiteHeat n (v : ℝ)).eval x ∂gaussianReal 0 v =
      if m = n then (n.factorial : ℝ) * (v : ℝ) ^ n else 0 := by
  -- `N(0, v)` is the image of the standard Gaussian under `z ↦ √v z`.
  have hmap := (Probability.gaussianReal_zero_one_map_const_mul √(v : ℝ)
    (Real.sq_sqrt v.coe_nonneg)).symm
  have hscale (k : ℕ) (z : ℝ) :
      (hermiteHeat k (v : ℝ)).eval (√(v : ℝ) * z) = √(v : ℝ) ^ k * aeval z (hermite k) := by
    rw [← eval_hermiteHeat_sq_mul, Real.sq_sqrt v.coe_nonneg]
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hscale]
  have hprod (z : ℝ) : √(v : ℝ) ^ m * aeval z (hermite m) * (√(v : ℝ) ^ n * aeval z (hermite n)) =
      √(v : ℝ) ^ (m + n) * (aeval z (hermite m) * aeval z (hermite n)) := by
    ring
  simp_rw [hprod]
  rw [integral_const_mul, integral_hermite_mul_hermite_gaussianReal]
  split_ifs with hmn
  · subst hmn
    rw [← two_mul, pow_mul, Real.sq_sqrt v.coe_nonneg, mul_comm]
  · rw [mul_zero]

/-- *Mean at variance {lean}`v`.* Under the centred Gaussian $`N(0, v)`, the Hermite polynomial with
variance parameter {lean}`v` has mean $`1` in degree $`0` and mean $`0` in every positive degree. -/
theorem integral_eval_hermiteHeat_gaussianReal (n : ℕ) (v : ℝ≥0) :
    ∫ x, (hermiteHeat n (v : ℝ)).eval x ∂gaussianReal 0 v = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simpa [hn, hn.symm] using integral_eval_hermiteHeat_mul_eval_hermiteHeat_gaussianReal 0 n v

end TauCeti
