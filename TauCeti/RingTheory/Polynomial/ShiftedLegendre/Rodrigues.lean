/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Derivative
import scripts.DocRoles

set_option doc.verso true

/-!
# Rodrigues' formula for the Legendre polynomials in the variable $`x`

Mathlib's {forward_lean}`Polynomial.shiftedLegendre n` is the shifted Legendre polynomial
$`P^*_n(y)`, with Rodrigues' formula $`n! \, P^*_n = (d/dy)^n (y^n (1 - y)^n)`
({name}`Polynomial.factorial_mul_shiftedLegendre_eq`). The Legendre polynomial is
$`P_n(x) = P^*_n((1 - x)/2)`. This file transports Rodrigues' formula to the variable $`x`, over any
commutative ring in which $`2` is invertible:

  $`(d/dx)^n (x^2 - 1)^n = 2^n n! P_n(x)` (DLMF 14.7.13 at $`m = 0`, DLMF 18.5.5 for
  $`\alpha = \beta = 0`),

and records the values $`P^*_n(0) = 1` and $`P^*_n(1) = (-1)^n`, that is $`P_n(1) = 1` and
$`P_n(-1) = (-1)^n`.

## Main results

* {forward}`Polynomial.shiftedLegendre_zero`, {forward}`Polynomial.shiftedLegendre_one`: the base
  polynomials.
* {forward}`Polynomial.eval_zero_shiftedLegendre`, {forward}`Polynomial.eval_one_shiftedLegendre`:
  the values at $`0` and $`1`.
* {forward}`Polynomial.iterate_derivative_X_sq_sub_one_pow`: Rodrigues' formula in the variable
  $`x`.

The formula is the polynomial form of the iterated-derivative lemma for the Legendre Rodrigues
numerator in lean-DLMF ([DLMF/OrthogonalPolynomials/LegendreComplexLaplace.lean][LCL]), which
proves it for its own Legendre polynomial by analytic continuation; the proof here is algebraic,
by the substitution $`y = (1 - x)/2`.

[LCL]: https://github.com/bjbraams/lean-DLMF/blob/6f46232bc07d7b645a8a5003a94d2f6ec079dcdf/DLMF/OrthogonalPolynomials/LegendreComplexLaplace.lean
-/

public section

open Nat

namespace Polynomial

/-- The shifted Legendre polynomial of degree zero is $`1`. -/
@[simp]
theorem shiftedLegendre_zero : shiftedLegendre 0 = 1 := by
  simp [shiftedLegendre]

/-- The shifted Legendre polynomial of degree one is $`1 - 2X`. -/
@[simp]
theorem shiftedLegendre_one : shiftedLegendre 1 = 1 - 2 * X := by
  norm_num [shiftedLegendre, Finset.sum_range_succ, sub_eq_add_neg]

/-- The Legendre polynomial of degree one evaluates to its argument when $`2 \ne 0`. -/
theorem legP_one {K : Type*} [Field K] [NeZero (2 : K)] (z : K) :
    ((shiftedLegendre 1).map (Int.castRingHom K)).eval ((1 - z) / 2) = z := by
  simp [mul_div_cancel₀ _ (NeZero.ne (2 : K))]

/-- The shifted Legendre polynomial takes the value $`1` at $`0`, that is $`P_n(1) = 1`. -/
@[simp]
theorem eval_zero_shiftedLegendre (n : ℕ) : (shiftedLegendre n).eval 0 = 1 := by
  simp [← coeff_zero_eq_eval_zero, coeff_shiftedLegendre]

/-- The shifted Legendre polynomial takes the value $`(-1)^n` at $`1`, that is $`P_n(-1) = (-1)^n`.
-/
@[simp]
theorem eval_one_shiftedLegendre (n : ℕ) : (shiftedLegendre n).eval 1 = (-1) ^ n := by
  simpa using shiftedLegendre_eval_symm n (1 : ℤ)

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- *Rodrigues' formula* in the variable $`x` (DLMF 14.7.13 at $`m = 0`):
$`(d/dx)^n (x^2 - 1)^n = 2^n n! P_n(x)`, where $`P_n(x) = P^*_n((1 - x)/2)` is the shifted Legendre
polynomial {lean}`shiftedLegendre n` composed with $`(1 - X)/2`. -/
theorem iterate_derivative_X_sq_sub_one_pow (n : ℕ) :
    derivative^[n] ((X ^ 2 - 1 : R[X]) ^ n) =
      C (2 ^ n * n ! : R) * ((shiftedLegendre n).map (Int.castRingHom R)).comp
        (C ⅟2 * (1 - X)) := by
  have h2 : (C ⅟2 : R[X]) * 2 = 1 := by
    rw [← map_ofNat C 2, ← C_mul, invOf_mul_self, C_1]
  have hq : (C ⅟2 * (1 - X) : R[X]) = C (-⅟2) * X + C ⅟2 := by
    rw [C_neg]; ring
  -- `x² - 1 = -4 y (1 - y)` for `y = (1 - x)/2`.
  have hF : (X ^ 2 - 1 : R[X]) ^ n =
      C ((-4 : R) ^ n) * (X ^ n * (1 - X) ^ n : R[X]).comp (C ⅟2 * (1 - X)) := by
    have h4 : (X ^ 2 - 1 : R[X]) = C (-4) * (C ⅟2 * (1 - X) * (1 - C ⅟2 * (1 - X))) := by
      rw [map_neg, map_ofNat]
      linear_combination (-(2 * C ⅟2 + 1) * (1 - X) ^ 2 + 2 * (1 - X)) * h2
    rw [h4, mul_pow, mul_pow, C_pow]
    simp only [mul_comp, pow_comp, X_comp, sub_comp, one_comp]
  have hR : derivative^[n] (X ^ n * (1 - X) ^ n : R[X]) =
      C (n ! : R) * (shiftedLegendre n).map (Int.castRingHom R) := by
    have := congrArg (map (Int.castRingHom R)) (factorial_mul_shiftedLegendre_eq n)
    rw [Polynomial.map_mul, ← iterate_derivative_map] at this
    simpa using this.symm
  have hc : ((-4 : R) * -⅟2) = 2 := by
    linear_combination (2 : R) * (invOf_mul_self (2 : R))
  rw [hF, iterate_derivative_C_mul, hq, iterate_derivative_comp_C_mul_X_add_C, hR, ← hq]
  simp only [mul_comp, C_comp, ← mul_assoc, ← C_mul, ← mul_pow, hc]

end Polynomial
