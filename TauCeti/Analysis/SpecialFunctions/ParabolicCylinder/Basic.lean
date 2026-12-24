/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.HalfInteger
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.RingTheory.Polynomial.Pochhammer
import scripts.DocRoles

set_option doc.verso true

/-!
# The even and odd solutions of Weber's equation

Write $`\mathbf{M}(a, b, z)`, that is
{lean}`fun a b z : ℂ => Complex.regularizedHGFun {a} {b} z`, for Olver's
regularized Kummer function, so that $`\Gamma(b) \mathbf{M}(a, b, z)` is Kummer's function
$`M(a, b, z)` for $`b \notin \{0, -1, -2, \ldots\}`, in particular for the lower parameters
$`b = \tfrac{1}{2}` and $`b = 3/2` used here. This file defines the even and odd solutions of
Weber's equation $`w'' = (z^2/4 + a) w` (DLMF 12.2.2),

$`u_1(a, z) = e^{-z^2/4} \Gamma(\tfrac{1}{2}) \mathbf{M}(a/2 + \tfrac{1}{4}, \tfrac{1}{2}, z^2/2)`,
$`u_2(a, z) = z e^{-z^2/4} \Gamma(3/2) \mathbf{M}(a/2 + \tfrac{3}{4}, 3/2, z^2/2)`

(DLMF 12.7.12–12.7.13), and proves their Kummer-transformed forms and their power series
DLMF 12.4.3–12.4.6, for all complex $`a` and $`z`.

## Main definitions

* {forward}`TauCeti.parabolicCylinderEven`: the even solution $`u_1(a, z)`.
* {forward}`TauCeti.parabolicCylinderOdd`: the odd solution $`u_2(a, z)`.

## Main results

* {forward}`Complex.exp_sq_div_four_mul_exp_neg_sq_div_four`: $`e^{z^2/4} e^{-z^2/4} = 1`.
* {forward}`Complex.exp_neg_sq_div_four_mul_regularizedHGFun`: Kummer's transformation of
  $`e^{-z^2/4} \mathbf{M}(c, b, z^2/2)`, shared by the two solutions.
* {forward}`TauCeti.parabolicCylinderEven_eq_exp_mul`,
  {forward}`TauCeti.parabolicCylinderOdd_eq_exp_mul`: the Kummer-transformed forms
  $`u_1(a, z) = e^{z^2/4} \Gamma(\tfrac{1}{2}) \mathbf{M}(\tfrac{1}{4} - a/2, \tfrac{1}{2}, -z^2/2)`
  and $`u_2(a, z) = z e^{z^2/4} \Gamma(3/2) \mathbf{M}(\tfrac{3}{4} - a/2, 3/2, -z^2/2)` (DLMF
  12.7.12–12.7.13).
* {forward}`TauCeti.hasSum_parabolicCylinderEven`, {forward}`TauCeti.hasSum_parabolicCylinderOdd`:
  the power series DLMF 12.4.3–12.4.4, with the factor $`e^{-z^2/4}`.
* {forward}`TauCeti.hasSum_parabolicCylinderEven_exp_sq_div_four`,
  {forward}`TauCeti.hasSum_parabolicCylinderOdd_exp_sq_div_four`: the power series DLMF
  12.4.5–12.4.6, with the factor $`e^{z^2/4}`.
* {forward}`TauCeti.parabolicCylinderEven_zero_right`,
  {forward}`TauCeti.parabolicCylinderOdd_zero_right`: $`u_1(a, 0) = 1` and $`u_2(a, 0) = 0`.
* {forward}`TauCeti.parabolicCylinderEven_neg_right`,
  {forward}`TauCeti.parabolicCylinderOdd_neg_right`: the parities $`u_1(a, -z) = u_1(a, z)` and
  $`u_2(a, -z) = -u_2(a, z)`.
* {forward}`TauCeti.parabolicCylinderEven_neg_one_half`,
  {forward}`TauCeti.parabolicCylinderOdd_neg_three_halves`,
  {forward}`TauCeti.parabolicCylinderEven_inv_two`: $`u_1(-\tfrac{1}{2}, z) = e^{-z^2/4}`,
  $`u_2(-3/2, z) = z e^{-z^2/4}` and $`u_1(\tfrac{1}{2}, z) = e^{z^2/4}`.
* {forward}`Complex.parabolicCylinderEven_conj`, {forward}`Complex.parabolicCylinderOdd_conj`: both
  solutions commute with complex conjugation of the parameter and the variable.
* {forward}`Complex.parabolicCylinderEven_neg_I_mul`,
  {forward}`Complex.parabolicCylinderOdd_neg_I_mul`: $`u_1(-a, i z) = u_1(a, z)` and
  $`u_2(-a, i z) = i u_2(a, z)`.

## References

* _NIST Digital Library of Mathematical Functions_, [§12.4](https://dlmf.nist.gov/12.4) and
  [§12.7(iv)](https://dlmf.nist.gov/12.7.iv).

The definitions and series are adapted from the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), files
[DLMF/ParabolicCylinder/Basic/Functions.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/ParabolicCylinder/Basic/Functions.lean)
and
[DLMF/ParabolicCylinder/ElementaryProperties.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/ParabolicCylinder/ElementaryProperties.lean),
where they are stated with the unregularized Kummer function.
-/

public section

noncomputable section

open Complex

open scoped Nat ComplexConjugate

namespace Complex

/-- The Weber factors $`e^{z^2/4}` and $`e^{-z^2/4}` are inverse to each other. -/
theorem exp_sq_div_four_mul_exp_neg_sq_div_four (z : ℂ) :
    exp (z ^ 2 / 4) * exp (-z ^ 2 / 4) = 1 := by
  rw [← exp_add, neg_div, add_neg_cancel, exp_zero]

/-- Kummer's transformation $`\mathbf{M}(c, b, w) = e^w \mathbf{M}(b - c, b, -w)` at $`w = z^2/2`,
with the Weber factor $`e^{-z^2/4}`:
$`e^{-z^2/4} \mathbf{M}(c, b, z^2/2) = e^{z^2/4} \mathbf{M}(b - c, b, -z^2/2)`. -/
theorem exp_neg_sq_div_four_mul_regularizedHGFun (c b z : ℂ) :
    exp (-z ^ 2 / 4) * regularizedHGFun {c} {b} (z ^ 2 / 2) =
      exp (z ^ 2 / 4) * regularizedHGFun {b - c} {b} (-(z ^ 2 / 2)) := by
  -- the exponents: `−z²/4 + z²/2 = z²/4`
  have he : -z ^ 2 / 4 + z ^ 2 / 2 = z ^ 2 / 4 := by ring
  rw [regularizedHGFun_singleton_eq_exp_mul, ← mul_assoc, ← exp_add, he]

end Complex

namespace TauCeti

/-- The even solution $`u_1(a, z) = e^{-z^2/4} M(a/2 + \tfrac{1}{4}, \tfrac{1}{2}, z^2/2)` of
Weber's equation (DLMF 12.7.12), with Kummer's function
$`M(a, \tfrac{1}{2}, \cdot) = \Gamma(\tfrac{1}{2}) \mathbf{M}(a, \tfrac{1}{2}, \cdot)`. -/
def parabolicCylinderEven (a z : ℂ) : ℂ :=
  exp (-z ^ 2 / 4) * (Gamma (1 / 2) * regularizedHGFun {a / 2 + 1 / 4} {1 / 2} (z ^ 2 / 2))

/-- The odd solution $`u_2(a, z) = z e^{-z^2/4} M(a/2 + \tfrac{3}{4}, 3/2, z^2/2)` of Weber's
equation (DLMF 12.7.13), with Kummer's function
$`M(a, 3/2, \cdot) = \Gamma(3/2) \mathbf{M}(a, 3/2, \cdot)`. -/
def parabolicCylinderOdd (a z : ℂ) : ℂ :=
  z * exp (-z ^ 2 / 4) * (Gamma (3 / 2) * regularizedHGFun {a / 2 + 3 / 4} {3 / 2} (z ^ 2 / 2))

/-- The defining formula of the even solution $`u_1(a, z)`. -/
theorem parabolicCylinderEven_def (a z : ℂ) :
    parabolicCylinderEven a z =
      exp (-z ^ 2 / 4) * (Gamma (1 / 2) * regularizedHGFun {a / 2 + 1 / 4} {1 / 2} (z ^ 2 / 2)) :=
  (rfl)

/-- The defining formula of the odd solution $`u_2(a, z)`. -/
theorem parabolicCylinderOdd_def (a z : ℂ) :
    parabolicCylinderOdd a z = z * exp (-z ^ 2 / 4) *
      (Gamma (3 / 2) * regularizedHGFun {a / 2 + 3 / 4} {3 / 2} (z ^ 2 / 2)) :=
  (rfl)

/-- The Kummer-transformed form of the even solution (DLMF 12.7.12):
$`u_1(a, z) = e^{z^2/4} M(\tfrac{1}{4} - a/2, \tfrac{1}{2}, -z^2/2)`. -/
theorem parabolicCylinderEven_eq_exp_mul (a z : ℂ) :
    parabolicCylinderEven a z = exp (z ^ 2 / 4) *
      (Gamma (1 / 2) * regularizedHGFun {1 / 4 - a / 2} {1 / 2} (-(z ^ 2 / 2))) := by
  -- the transformed upper parameter
  have hc : (1 / 2 : ℂ) - (a / 2 + 1 / 4) = 1 / 4 - a / 2 := by ring
  rw [parabolicCylinderEven_def, mul_left_comm, exp_neg_sq_div_four_mul_regularizedHGFun, hc,
    mul_left_comm]

/-- The Kummer-transformed form of the odd solution (DLMF 12.7.13):
$`u_2(a, z) = z e^{z^2/4} M(\tfrac{3}{4} - a/2, 3/2, -z^2/2)`. -/
theorem parabolicCylinderOdd_eq_exp_mul (a z : ℂ) :
    parabolicCylinderOdd a z = z * exp (z ^ 2 / 4) *
      (Gamma (3 / 2) * regularizedHGFun {3 / 4 - a / 2} {3 / 2} (-(z ^ 2 / 2))) := by
  -- the transformed upper parameter
  have hc : (3 / 2 : ℂ) - (a / 2 + 3 / 4) = 3 / 4 - a / 2 := by ring
  rw [parabolicCylinderOdd_def, mul_assoc z, mul_assoc z, mul_left_comm (exp _),
    exp_neg_sq_div_four_mul_regularizedHGFun, hc, mul_left_comm (exp _)]

/-- *The power series DLMF 12.4.3* of the even solution:
$`u_1(a, z) = e^{-z^2/4} \sum_k \left(\prod_{r<k} (a + \tfrac{1}{2} + 2r)\right) z^{2k} / (2k)!`. -/
theorem hasSum_parabolicCylinderEven (a z : ℂ) :
    HasSum (fun k : ℕ => exp (-z ^ 2 / 4) * (∏ r ∈ Finset.range k, (a + 1 / 2 + 2 * r)) *
      z ^ (2 * k) / ((2 * k)! : ℂ)) (parabolicCylinderEven a z) := by
  rw [parabolicCylinderEven_def]
  refine ((hasSum_Gamma_one_half_mul_regularizedHGFun (a / 2 + 1 / 4) (z ^ 2 / 2)).mul_left
    (exp (-z ^ 2 / 4))).congr_fun fun k => ?_
  -- the upper parameter is `(a + ½)/2`, and the argument `4 (z²/2) = 2 z²`
  have hc : (a + 1 / 2) / 2 = a / 2 + 1 / 4 := by ring
  have hw : 4 * (z ^ 2 / 2) = 2 * z ^ 2 := by ring
  rw [Finset.prod_congr rfl fun (r : ℕ) _ => add_comm (a + 1 / 2) (2 * (r : ℂ)),
    ← two_pow_mul_ascPochhammer_eval_div_two, hc, hw, mul_pow, pow_mul]
  ring

/-- *The power series DLMF 12.4.4* of the odd solution:
$`u_2(a, z) = e^{-z^2/4} \sum_k \left(\prod_{r<k} (a + 3/2 + 2r)\right) z^{2k+1} / (2k+1)!`. -/
theorem hasSum_parabolicCylinderOdd (a z : ℂ) :
    HasSum (fun k : ℕ => exp (-z ^ 2 / 4) * (∏ r ∈ Finset.range k, (a + 3 / 2 + 2 * r)) *
      z ^ (2 * k + 1) / ((2 * k + 1)! : ℂ)) (parabolicCylinderOdd a z) := by
  rw [parabolicCylinderOdd_def]
  refine ((hasSum_Gamma_three_halves_mul_regularizedHGFun (a / 2 + 3 / 4) (z ^ 2 / 2)).mul_left
    (z * exp (-z ^ 2 / 4))).congr_fun fun k => ?_
  -- the upper parameter is `(a + 3/2)/2`, and the argument `4 (z²/2) = 2 z²`
  have hc : (a + 3 / 2) / 2 = a / 2 + 3 / 4 := by ring
  have hw : 4 * (z ^ 2 / 2) = 2 * z ^ 2 := by ring
  rw [Finset.prod_congr rfl fun (r : ℕ) _ => add_comm (a + 3 / 2) (2 * (r : ℂ)),
    ← two_pow_mul_ascPochhammer_eval_div_two, hc, hw, mul_pow]
  ring

/-- *The power series DLMF 12.4.5* of the even solution, from its Kummer-transformed form:
$`u_1(a, z) = e^{z^2/4} \sum_k \left(\prod_{r<k} (a - \tfrac{1}{2} - 2r)\right) z^{2k} / (2k)!`. -/
theorem hasSum_parabolicCylinderEven_exp_sq_div_four (a z : ℂ) :
    HasSum (fun k : ℕ => exp (z ^ 2 / 4) * (∏ r ∈ Finset.range k, (a - 1 / 2 - 2 * r)) *
      z ^ (2 * k) / ((2 * k)! : ℂ)) (parabolicCylinderEven a z) := by
  rw [parabolicCylinderEven_eq_exp_mul]
  refine ((hasSum_Gamma_one_half_mul_regularizedHGFun (1 / 4 - a / 2) (-(z ^ 2 / 2))).mul_left
    (exp (z ^ 2 / 4))).congr_fun fun k => ?_
  -- the upper parameter is `−(a − ½)/2`, and the argument `4 (−z²/2) = −2 z²`
  have hc : -(a - 1 / 2) / 2 = 1 / 4 - a / 2 := by ring
  have hw : 4 * -(z ^ 2 / 2) = -2 * z ^ 2 := by ring
  rw [prod_range_sub_two_mul, hc, hw, mul_pow, pow_mul]
  ring

/-- *The power series DLMF 12.4.6* of the odd solution, from its Kummer-transformed form:
$`u_2(a, z) = e^{z^2/4} \sum_k \left(\prod_{r<k} (a - 3/2 - 2r)\right) z^{2k+1} / (2k+1)!`. -/
theorem hasSum_parabolicCylinderOdd_exp_sq_div_four (a z : ℂ) :
    HasSum (fun k : ℕ => exp (z ^ 2 / 4) * (∏ r ∈ Finset.range k, (a - 3 / 2 - 2 * r)) *
      z ^ (2 * k + 1) / ((2 * k + 1)! : ℂ)) (parabolicCylinderOdd a z) := by
  rw [parabolicCylinderOdd_eq_exp_mul]
  refine ((hasSum_Gamma_three_halves_mul_regularizedHGFun (3 / 4 - a / 2)
    (-(z ^ 2 / 2))).mul_left (z * exp (z ^ 2 / 4))).congr_fun fun k => ?_
  -- the upper parameter is `−(a − 3/2)/2`, and the argument `4 (−z²/2) = −2 z²`
  have hc : -(a - 3 / 2) / 2 = 3 / 4 - a / 2 := by ring
  have hw : 4 * -(z ^ 2 / 2) = -2 * z ^ 2 := by ring
  rw [prod_range_sub_two_mul, hc, hw, mul_pow]
  ring

/-- The even solution at the origin: $`u_1(a, 0) = 1`. -/
@[simp]
theorem parabolicCylinderEven_zero_right (a : ℂ) : parabolicCylinderEven a 0 = 1 := by
  have hΓ : Gamma (1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  rw [parabolicCylinderEven_def, zero_pow two_ne_zero, zero_div, regularizedHGFun_zero,
    regularizedHGFunCoeff_singleton_zero, mul_inv_cancel₀ hΓ]
  simp

/-- The odd solution at the origin: $`u_2(a, 0) = 0`. -/
@[simp]
theorem parabolicCylinderOdd_zero_right (a : ℂ) : parabolicCylinderOdd a 0 = 0 := by
  simp [parabolicCylinderOdd_def]

/-- The even solution is even in {lean}`z`: $`u_1(a, -z) = u_1(a, z)`. -/
@[simp]
theorem parabolicCylinderEven_neg_right (a z : ℂ) :
    parabolicCylinderEven a (-z) = parabolicCylinderEven a z := by
  simp only [parabolicCylinderEven_def, neg_sq]

/-- The odd solution is odd in {lean}`z`: $`u_2(a, -z) = -u_2(a, z)`. -/
@[simp]
theorem parabolicCylinderOdd_neg_right (a z : ℂ) :
    parabolicCylinderOdd a (-z) = -parabolicCylinderOdd a z := by
  simp only [parabolicCylinderOdd_def, neg_sq, neg_mul]

/-- At $`a = -\tfrac{1}{2}` the series DLMF 12.4.3 terminates:
$`u_1(-\tfrac{1}{2}, z) = e^{-z^2/4}`. -/
@[simp]
theorem parabolicCylinderEven_neg_one_half (z : ℂ) :
    parabolicCylinderEven (-1 / 2) z = exp (-z ^ 2 / 4) := by
  have hΓ : Gamma (1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  -- the upper parameter `−½/2 + ¼` vanishes
  have hc : (-1 / 2 : ℂ) / 2 + 1 / 4 = 0 := by norm_num
  rw [parabolicCylinderEven_def, hc, regularizedHGFun_zero_singleton, mul_inv_cancel₀ hΓ, mul_one]

/-- At $`a = -3/2` the series DLMF 12.4.4 terminates: $`u_2(-3/2, z) = z e^{-z^2/4}`. -/
@[simp]
theorem parabolicCylinderOdd_neg_three_halves (z : ℂ) :
    parabolicCylinderOdd (-3 / 2) z = z * exp (-z ^ 2 / 4) := by
  have hΓ : Gamma (3 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  -- the upper parameter `−3/2/2 + ¾` vanishes
  have hc : (-3 / 2 : ℂ) / 2 + 3 / 4 = 0 := by norm_num
  rw [parabolicCylinderOdd_def, hc, regularizedHGFun_zero_singleton, mul_inv_cancel₀ hΓ, mul_one]

/-- At $`a = \tfrac{1}{2}` the series DLMF 12.4.5 terminates: $`u_1(\tfrac{1}{2}, z) = e^{z^2/4}`.
The parameter is written $`2^{-1}`, the form to which {tactic}`simp` normalizes $`1 / 2`. -/
@[simp]
theorem parabolicCylinderEven_inv_two (z : ℂ) :
    parabolicCylinderEven 2⁻¹ z = exp (z ^ 2 / 4) := by
  have hΓ : Gamma (1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  -- the transformed upper parameter `¼ − ½/2` vanishes
  have hc : (1 / 4 : ℂ) - 2⁻¹ / 2 = 0 := by norm_num
  rw [parabolicCylinderEven_eq_exp_mul, hc, regularizedHGFun_zero_singleton, mul_inv_cancel₀ hΓ,
    mul_one]

end TauCeti

namespace Complex

open TauCeti

/-! ### Conjugation and rotation by $`i` -/

/-- The even solution commutes with complex conjugation:
$`u_1(\operatorname{conj}(a), \operatorname{conj}(z)) = \operatorname{conj}(u_1(a, z))`. -/
theorem parabolicCylinderEven_conj (a z : ℂ) :
    parabolicCylinderEven (conj a) (conj z) = conj (parabolicCylinderEven a z) := by
  have hM := regularizedHGFun_map_conj {a / 2 + 1 / 4} {1 / 2} (z ^ 2 / 2)
  simp only [Multiset.map_singleton, map_add, map_div₀, map_pow, map_one, map_ofNat] at hM
  have hΓ : conj (Gamma (1 / 2)) = Gamma (1 / 2) := by
    rw [← Gamma_conj, map_div₀, map_one, map_ofNat]
  simp only [parabolicCylinderEven_def, map_mul, ← exp_conj, map_div₀, map_neg, map_pow,
    map_ofNat, hΓ, hM]

/-- The odd solution commutes with complex conjugation:
$`u_2(\operatorname{conj}(a), \operatorname{conj}(z)) = \operatorname{conj}(u_2(a, z))`. -/
theorem parabolicCylinderOdd_conj (a z : ℂ) :
    parabolicCylinderOdd (conj a) (conj z) = conj (parabolicCylinderOdd a z) := by
  have hM := regularizedHGFun_map_conj {a / 2 + 3 / 4} {3 / 2} (z ^ 2 / 2)
  simp only [Multiset.map_singleton, map_add, map_div₀, map_pow, map_ofNat] at hM
  have hΓ : conj (Gamma (3 / 2)) = Gamma (3 / 2) := by
    rw [← Gamma_conj, map_div₀, map_ofNat, map_ofNat]
  simp only [parabolicCylinderOdd_def, map_mul, ← exp_conj, map_div₀, map_neg, map_pow,
    map_ofNat, hΓ, hM]

/-- Rotating the variable by $`i` and reversing the parameter fixes the even solution:
$`u_1(-a, i z) = u_1(a, z)`. This is Kummer's transformation (DLMF 12.7.12). -/
theorem parabolicCylinderEven_neg_I_mul (a z : ℂ) :
    parabolicCylinderEven (-a) (I * z) = parabolicCylinderEven a z := by
  -- `(i z)² = −z²`
  have h : (I * z) ^ 2 = -z ^ 2 := by rw [mul_pow, I_sq, neg_one_mul]
  -- Match the upper parameter of the Kummer-transformed solution.
  have hc : -a / 2 + 1 / 4 = 1 / 4 - a / 2 := by ring
  rw [parabolicCylinderEven_def, parabolicCylinderEven_eq_exp_mul, h, neg_neg, hc, neg_div]

/-- Rotating the variable by $`i` and reversing the parameter multiplies the odd solution by $`i`:
$`u_2(-a, i z) = i u_2(a, z)`. This is Kummer's transformation (DLMF 12.7.13). -/
theorem parabolicCylinderOdd_neg_I_mul (a z : ℂ) :
    parabolicCylinderOdd (-a) (I * z) = I * parabolicCylinderOdd a z := by
  -- `(i z)² = −z²`
  have h : (I * z) ^ 2 = -z ^ 2 := by rw [mul_pow, I_sq, neg_one_mul]
  -- Match the upper parameter of the Kummer-transformed solution.
  have hc : -a / 2 + 3 / 4 = 3 / 4 - a / 2 := by ring
  rw [parabolicCylinderOdd_def, parabolicCylinderOdd_eq_exp_mul, h, neg_neg, hc, neg_div,
    mul_assoc I z, mul_assoc I (z * _)]

end Complex
