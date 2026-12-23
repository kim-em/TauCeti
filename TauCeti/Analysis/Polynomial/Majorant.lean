/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Normed.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficientwise majorants of polynomials

A real polynomial $`P` is a _majorant_ of a polynomial $`p` over a seminormed ring when
$`\|\operatorname{coeff}(p, i)\| \le \operatorname{coeff}(P, i)` for every $`i`. Majorants are
compatible with multiplication: if $`P` majorizes $`p` and $`Q` majorizes $`q`, then $`P \cdot Q`
majorizes $`p \cdot q`, and $`P^l` majorizes $`p^l`. Since $`P` has nonnegative coefficients, its
coefficients are computed without cancellation, so a majorant built from simple factors gives
explicit bounds for the coefficients of a product, for instance of the Taylor coefficients of a
product of linear factors.

## Main results

* {forward}`Polynomial.norm_coeff_mul_le_coeff_mul`: majorants of the factors multiply to a majorant
  of the product.
* {forward}`Polynomial.norm_coeff_pow_le_coeff_pow`: the $`l`-th power of a majorant is a majorant
  of the $`l`-th power.
-/

public section

namespace Polynomial

variable {R : Type*} [SeminormedRing R]

/-- If {lean}`P` and {lean}`Q` majorize {lean}`p` and {lean}`q` coefficientwise, then $`P \cdot Q`
majorizes $`p \cdot q`. -/
theorem norm_coeff_mul_le_coeff_mul {p q : R[X]} {P Q : ℝ[X]}
    (hp : ∀ i, ‖p.coeff i‖ ≤ P.coeff i) (hq : ∀ i, ‖q.coeff i‖ ≤ Q.coeff i) (n : ℕ) :
    ‖(p * q).coeff n‖ ≤ (P * Q).coeff n := by
  rw [coeff_mul, coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hp _) (hq _) (norm_nonneg _) ((norm_nonneg _).trans (hp _)))

/-- If {lean}`P` majorizes {lean}`p` coefficientwise, then $`P^l` majorizes $`p^l`. -/
theorem norm_coeff_pow_le_coeff_pow [NormOneClass R] {p : R[X]} {P : ℝ[X]}
    (hp : ∀ i, ‖p.coeff i‖ ≤ P.coeff i) (l n : ℕ) :
    ‖(p ^ l).coeff n‖ ≤ (P ^ l).coeff n := by
  induction l generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one, coeff_one]
    split_ifs <;> simp
  | succ l ih =>
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_le_coeff_mul ih hp n

end Polynomial
