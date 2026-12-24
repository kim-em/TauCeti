/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# Contiguous relations and derivative of the regularized Kummer function

Mathlib represents Olver's regularized confluent hypergeometric function
$`\mathbf{M}(a, b, z) = \sum_{n \ge 0} (a)_n z^n / (n! \Gamma(b + n))` as
{forward_lean}`Complex.regularizedHGFun {a} {b} z`. Because $`1 / \Gamma` is entire on $`\mathbb{C}`
(with Mathlib's convention $`\Gamma(-n) = 0`), $`\mathbf{M}(a, b, z)` is entire in $`z` for every
pair of complex parameters $`a` and $`b`, including nonpositive integer values of $`b`.

This file establishes the derivative
$`\partial\mathbf{M}(a, b, z)/\partial z = a \mathbf{M}(a + 1, b + 1, z)`, the contiguous relations
of $`\mathbf{M}(a, b, z)` in $`a` and $`b`, and Kummer's differential equation, unconditionally for
all $`a, b, z : \mathbb{C}`. In particular,
{forward (full := Complex.regularizedHGFun_one_singleton_eq_inv_Gamma_add_mul)}`regularizedHGFun_one_singleton_eq_inv_Gamma_add_mul`,
{forward (full := Complex.regularizedHGFun_singleton_sub_mul)}`regularizedHGFun_singleton_sub_mul`,
and
{forward (full := Complex.regularizedHGFun_singleton_sub_mul_add_one_left)}`regularizedHGFun_singleton_sub_mul_add_one_left`
drive the three-term recurrence for the explicit Kummer solution of the incomplete Gamma continued
fraction (DLMF 8.9.1).

## Main results

* {forward}`Complex.regularizedHGFun_zero_singleton` — $`\mathbf{M}(0, b, z) = (\Gamma b)^{-1}`.
* {forward}`Complex.hasDerivAt_regularizedHGFun_singleton`,
  {forward}`Complex.deriv_regularizedHGFun_singleton` —
  $`\partial\mathbf{M}(a, b, z)/\partial z = a \mathbf{M}(a + 1, b + 1, z)` (DLMF 13.3.15).
* {forward}`Complex.regularizedHGFun_one_singleton_eq_inv_Gamma_add_mul` —
  $`\mathbf{M}(1, b, z) = (\Gamma b)^{-1} + z \mathbf{M}(1, b + 1, z)`, the one-parameter case of
  {name}`Complex.regularizedHGFun_one_left_eq_inv_prod_add_mul`.
* {forward}`Complex.regularizedHGFun_add_one_singleton_sub` —
  $`\mathbf{M}(a + 1, b, z) - \mathbf{M}(a, b, z) = z \mathbf{M}(a + 1, b + 1, z)` (DLMF 13.3.4).
* {forward}`Complex.regularizedHGFun_singleton_eq_sub_mul_add_mul` —
  $`\mathbf{M}(a, b, z) = (b - a) \mathbf{M}(a, b + 1, z) + a \mathbf{M}(a + 1, b + 1, z)` (DLMF
  13.3.3).
* {forward}`Complex.regularizedHGFun_singleton_sub_mul` —
  $`\mathbf{M}(a, b, z) - b \mathbf{M}(a, b + 1, z) = a z \mathbf{M}(a + 1, b + 2, z)`.
* {forward}`Complex.regularizedHGFun_singleton_sub_mul_add_one_left` —
  $`\mathbf{M}(a, b, z) - b \mathbf{M}(a + 1, b + 1, z) = (a - b) z \mathbf{M}(a + 1, b + 2, z)`.
* {forward}`Complex.regularizedHGFun_singleton_ode` — Kummer's equation
  $`z w'' + (b - z) w' - a w = 0` for $`w = \mathbf{M}(a, b, \cdot)` (DLMF 13.2.1).

## References

* _NIST Digital Library of Mathematical Functions_, [§13.2](https://dlmf.nist.gov/13.2) and
  [§13.3](https://dlmf.nist.gov/13.3).
-/

public section

noncomputable section

open Polynomial
open scoped Nat

namespace Complex

/-- The coefficients of the regularized Kummer series
$`\mathbf{M}(a, b, z) = \operatorname{regularizedHGFun}(\{a\}, \{b\}, z)` are
$`(a)_n / (n! \Gamma(b + n))`. -/
theorem regularizedHGFunCoeff_singleton (a b : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {a} {b} n = (ascPochhammer ℂ n).eval a / (n ! * Gamma (b + n)) := by
  simp [regularizedHGFunCoeff]

/-- The constant term of the regularized Kummer series $`\mathbf{M}(a, b, z)` is $`(\Gamma b)^{-1}`.
-/
@[simp]
theorem regularizedHGFunCoeff_singleton_zero (a b : ℂ) :
    regularizedHGFunCoeff {a} {b} 0 = (Gamma b)⁻¹ := by
  simp [regularizedHGFunCoeff]

/-- At the upper parameter $`0` the Kummer series terminates after its constant term:
$`\mathbf{M}(0, b, z) = (\Gamma b)^{-1}` for all {lean}`b` and {lean}`z`. -/
@[simp]
theorem regularizedHGFun_zero_singleton (b z : ℂ) : regularizedHGFun {0} {b} z = (Gamma b)⁻¹ := by
  rw [regularizedHGFun_of_zero_mem (Multiset.mem_singleton_self 0), Multiset.map_singleton,
    Multiset.prod_singleton]

/-- The derivative of the regularized Kummer function in its argument (DLMF 13.3.15):
$`\partial\mathbf{M}(a, b, z)/\partial z = a \mathbf{M}(a + 1, b + 1, z)`, valid for all complex
{lean}`a`, {lean}`b`, and {lean}`z`. -/
theorem hasDerivAt_regularizedHGFun_singleton (a b z : ℂ) :
    HasDerivAt (regularizedHGFun {a} {b}) (a * regularizedHGFun {a + 1} {b + 1} z) z := by
  simpa using hasDerivAt_regularizedHGFun (a := {a}) (b := {b}) (z := z)
    (by simp [radius_regularizedHGFunSeries_eq_top])

/-- The derivative of $`\mathbf{M}(a, b, \cdot)` as a function:
$`\operatorname{deriv}(\mathbf{M}(a, b, \cdot)) = a \mathbf{M}(a + 1, b + 1, \cdot)`. -/
@[simp]
theorem deriv_regularizedHGFun_singleton (a b : ℂ) :
    deriv (regularizedHGFun {a} {b}) = fun z => a * regularizedHGFun {a + 1} {b + 1} z :=
  funext fun z => (hasDerivAt_regularizedHGFun_singleton a b z).deriv

/-- Contiguous relation incrementing the upper parameter of $`\mathbf{M}` (DLMF 13.3.4):
$`\mathbf{M}(a + 1, b, z) - \mathbf{M}(a, b, z) = z \mathbf{M}(a + 1, b + 1, z)`, for all
$`a, b, z : \mathbb{C}`. -/
theorem regularizedHGFun_add_one_singleton_sub (a b z : ℂ) :
    regularizedHGFun {a + 1} {b} z - regularizedHGFun {a} {b} z =
      z * regularizedHGFun {a + 1} {b + 1} z := by
  have h := (hasSum_regularizedHGFun (by simp) z).unique <|
    hasSum_regularizedHGFunCoeff_shift_top (a₀ := a) (b₀ := b) (a := 0) (b := 0)
      (hasSum_regularizedHGFun (by simp) z) (hasSum_regularizedHGFun (by simp) z)
  simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at h
  linear_combination -h

/-- Shifting the lower parameter in $`\mathbf{M}(1, b, z) = \sum z^n / \Gamma(b + n)` splits off the
constant term: $`\mathbf{M}(1, b, z) = (\Gamma b)^{-1} + z \mathbf{M}(1, b + 1, z)`, for all
$`b, z : \mathbb{C}`.
-/
theorem regularizedHGFun_one_singleton_eq_inv_Gamma_add_mul (b z : ℂ) :
    regularizedHGFun {1} {b} z = (Gamma b)⁻¹ + z * regularizedHGFun {1} {b + 1} z := by
  simpa using regularizedHGFun_one_left_eq_inv_prod_add_mul (b := {b}) (by simp) z

/-- Three-term parameter relation of $`\mathbf{M}` with no {lean}`z` factor (DLMF 13.3.3):
$`\mathbf{M}(a, b, z) = (b - a) \mathbf{M}(a, b + 1, z) + a \mathbf{M}(a + 1, b + 1, z)`, for all
$`a, b, z : \mathbb{C}`. -/
theorem regularizedHGFun_singleton_eq_sub_mul_add_mul (a b z : ℂ) :
    regularizedHGFun {a} {b} z =
      (b - a) * regularizedHGFun {a} {b + 1} z + a * regularizedHGFun {a + 1} {b + 1} z :=
  (hasSum_regularizedHGFun (by simp) z).unique <|
    hasSum_regularizedHGFunCoeff_shift_bottom (a := 0) (b := 0)
      (hasSum_regularizedHGFun (by simp) z) (hasSum_regularizedHGFun (by simp) z)

/-- Contiguous relation combining $`\mathbf{M}(a, b, z)` and $`\mathbf{M}(a, b + 1, z)`:
$`\mathbf{M}(a, b, z) - b \mathbf{M}(a, b + 1, z) = a z \mathbf{M}(a + 1, b + 2, z)`, for all
$`a, b, z : \mathbb{C}`. -/
theorem regularizedHGFun_singleton_sub_mul (a b z : ℂ) :
    regularizedHGFun {a} {b} z - b * regularizedHGFun {a} {b + 1} z =
      a * z * regularizedHGFun {a + 1} {b + 2} z := by
  have h1 := regularizedHGFun_add_one_singleton_sub a (b + 1) z
  have h2 := regularizedHGFun_singleton_eq_sub_mul_add_mul a b z
  rw [show b + 1 + 1 = b + 2 by ring] at h1
  linear_combination h2 + a * h1

/-- Contiguous relation combining $`\mathbf{M}(a, b, z)` and $`\mathbf{M}(a + 1, b + 1, z)`:
$`\mathbf{M}(a, b, z) - b \mathbf{M}(a + 1, b + 1, z) = (a - b) z \mathbf{M}(a + 1, b + 2, z)`, for
all $`a, b, z : \mathbb{C}`. -/
theorem regularizedHGFun_singleton_sub_mul_add_one_left (a b z : ℂ) :
    regularizedHGFun {a} {b} z - b * regularizedHGFun {a + 1} {b + 1} z =
      (a - b) * z * regularizedHGFun {a + 1} {b + 2} z := by
  have h1 := regularizedHGFun_add_one_singleton_sub a (b + 1) z
  have h2 := regularizedHGFun_singleton_sub_mul a b z
  have hb : b + 1 + 1 = b + 2 := by ring
  rw [hb] at h1
  linear_combination h2 - b * h1

/-- *Kummer's equation* (DLMF 13.2.1): $`w = \mathbf{M}(a, b, \cdot)` satisfies
$`z w''(z) + (b - z) w'(z) - a w(z) = 0`, for all $`a, b, z : \mathbb{C}`. -/
theorem regularizedHGFun_singleton_ode (a b z : ℂ) :
    z * deriv^[2] (regularizedHGFun {a} {b}) z + (b - z) * deriv (regularizedHGFun {a} {b}) z -
      a * regularizedHGFun {a} {b} z = 0 := by
  have h2 : deriv^[2] (regularizedHGFun {a} {b}) z =
      a * ((a + 1) * regularizedHGFun {a + 1 + 1} {b + 1 + 1} z) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, deriv_regularizedHGFun_singleton]
    exact ((hasDerivAt_regularizedHGFun_singleton (a + 1) (b + 1) z).const_mul a).deriv
  have h1 := regularizedHGFun_singleton_sub_mul (a + 1) b z
  have h3 := regularizedHGFun_add_one_singleton_sub a b z
  have hb : b + 1 + 1 = b + 2 := by ring
  rw [h2, deriv_regularizedHGFun_singleton, hb]
  linear_combination (-a) * h1 + a * h3

end Complex
