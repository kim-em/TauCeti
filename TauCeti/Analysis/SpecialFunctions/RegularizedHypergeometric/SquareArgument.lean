/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import scripts.DocRoles

set_option doc.verso true

/-!
# $`{}_0F_1` at the half-integer parameter $`1/2` with argument $`w^2/4`

The regularized function $`{}_0F_1(; 1/2; w^2/4) = \sum_k (w^2/4)^k / (k! \, \Gamma(k + 1/2))` is
the hyperbolic cosine up to the factor $`\Gamma(1/2) = \sqrt{\pi}`: by
$`\Gamma(k + 1/2) = (2k)! \sqrt{\pi} / (4^k k!)`, its $`k`-th term is
$`w^{2k} / ((2k)! \sqrt{\pi})`.

## Main results

* {forward}`Complex.Gamma_one_half_mul_regularizedHGFun_sq_div_four`:
  $`\Gamma(1/2) \, {}_0F_1(; 1/2; w^2/4) = \cosh(w)`.
* {forward}`Complex.Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four`:
  $`\Gamma(1/2) \, (w/2) \, {}_0F_1(; 3/2; w^2/4) = \sinh(w)`.
-/

public section

open scoped Nat

namespace Complex

/-- $`\Gamma(1/2) \, {}_0F_1(; 1/2; w^2/4) = \cosh(w)`, for the regularized function
$`{}_0F_1(; b; z)` of {forward_lean}`Complex.regularizedHGFun 0 {b}`. -/
theorem Gamma_one_half_mul_regularizedHGFun_sq_div_four (w : ℂ) :
    Gamma (1 / 2) * regularizedHGFun 0 {1 / 2} (w ^ 2 / 4) = cosh w := by
  have hs := (hasSum_regularizedHGFun (a := 0) (b := {1 / 2}) (by simp) (w ^ 2 / 4)).mul_left
    (Gamma (1 / 2))
  refine hs.unique ?_
  convert w.hasSum_cosh using 1
  funext k
  have h0 := Gamma_natCast_add_half_eq_factorial 0
  have hk := Gamma_natCast_add_half_eq_factorial k
  simp only [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero,
    mul_one, div_one] at h0
  have hπ : (√Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h2kf : ((2 * k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [regularizedHGFunCoeff_zero_singleton, add_comm (1 / 2 : ℂ), hk, h0, div_pow, pow_mul]
  field_simp

/-- $`\Gamma(1/2) \, (w/2) \, {}_0F_1(; 3/2; w^2/4) = \sinh(w)`, for the regularized function
$`{}_0F_1(; b; z)` of {forward_lean}`Complex.regularizedHGFun 0 {b}`. -/
theorem Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four (w : ℂ) :
    Gamma (1 / 2) * (w / 2) * regularizedHGFun 0 {3 / 2} (w ^ 2 / 4) = sinh w := by
  have hs := (hasSum_regularizedHGFun (a := 0) (b := {3 / 2}) (by simp) (w ^ 2 / 4)).mul_left
    (Gamma (1 / 2) * (w / 2))
  refine hs.unique ?_
  convert w.hasSum_sinh using 1
  funext k
  have h0 := Gamma_natCast_add_half_eq_factorial 0
  have hk := Gamma_natCast_add_half_eq_factorial (k + 1)
  simp only [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero,
    mul_one, div_one] at h0
  have hπ : (√Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h2kf : ((2 * k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hk' : (3 / 2 : ℂ) + k = ((k + 1 : ℕ) : ℂ) + 1 / 2 := by push_cast; ring
  -- `(2(k + 1))! = (2k + 2)(2k + 1)!` and `(k + 1)! = (k + 1) k!`: write `2(k + 1)` as
  -- `2k + 1 + 1` so that `Nat.factorial_succ` applies
  rw [regularizedHGFunCoeff_zero_singleton, hk', hk, h0, div_pow, ← pow_mul,
    show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1),
    Nat.factorial_succ k, pow_succ w (2 * k)]
  have h2 : (2 * k + 1 + 1 : ℂ) ≠ 0 := by norm_cast
  push_cast
  field_simp
  ring

end Complex
