/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic and numerical properties of the golden ratio

The golden ratio $`\varphi` and its conjugate $`\psi` are the two roots of $`X^2 - X - 1`. This file
records the complex root multiset of this polynomial, which is used to compute with the conjugates
of $`\varphi`, for instance to show that $`\varphi` is a Pisot number and that the Mahler measure of
$`X^2 - X - 1` is $`\varphi`. It also records the identity $`\varphi^{-1} = \varphi - 1`, which
keeps computations with $`\varphi^{-1}` inside $`\mathbb{Z}[\varphi]`, the Fibonacci recurrence for
the powers of $`\varphi^{-1}`, the integer and fractional parts of $`\varphi` (so that $`\varphi` is
a fixed point of the Gauss map), the evaluation {forward}`TauCeti.goldenEval` of
$`\mathbb{Z}[\varphi] =` {lean}`QuadraticAlgebra ℤ 1 1` at $`\varphi`, the elementary bound
$`\log \varphi < 1 / 2` ($`\varphi^2 < e`), and the lower bound
$`1 \le |q \cdot \varphi - p| \cdot |q \cdot \psi - p|` for integers $`p` and $`q` that are not both
zero, which holds because the product is the nonzero integer $`p^2 - p \cdot q - q^2`. Since
$`q \cdot \psi - p = q \cdot \varphi - p - q \cdot \sqrt{5}`, this gives the bound
$`1 \le x \cdot (x + |q| \cdot \sqrt{5})` on $`x = |q \cdot \varphi - p|`.

## Main results

* {forward}`TauCeti.floor_goldenRatio`, {forward}`TauCeti.fract_goldenRatio`,
  {forward}`TauCeti.inv_fract_goldenRatio`: $`\lfloor\varphi\rfloor = 1`,
  {lean}`Int.fract Real.goldenRatio = Real.goldenRatio - 1`, and $`\varphi` is a fixed point of the
  Gauss map {lean}`fun x : ℝ => (Int.fract x)⁻¹`.
* {forward}`TauCeti.aroots_X_sq_sub_X_sub_one`: the complex roots of $`X^2 - X - 1` are $`\varphi`
  and $`\psi`.
* {forward}`TauCeti.inv_goldenRatio_eq_goldenRatio_sub_one`, {forward}`TauCeti.inv_goldenRatio_sq`,
  {forward}`TauCeti.sqrt_one_sub_inv_goldenRatio`: $`\varphi^{-1} = \varphi - 1`,
  $`{\varphi^{-1}}^2 = 1 - \varphi^{-1}` and $`\sqrt{1 - \varphi^{-1}} = \varphi^{-1}`.
* {forward}`TauCeti.inv_goldenRatio_pow_add_two_add_pow_add_one`,
  {forward}`TauCeti.goldenRatio_sq_mul_inv_goldenRatio_pow_add_two`:
  $`{\varphi^{-1}}^{n + 2} + {\varphi^{-1}}^{n + 1} = {\varphi^{-1}}^n` and
  $`\varphi^2 \cdot {\varphi^{-1}}^{n + 2} = {\varphi^{-1}}^n`.
* {forward}`TauCeti.inv_goldenRatio_pow_lt_pow_of_lt`: the powers of $`\varphi^{-1}` are strictly
  decreasing.
* {forward}`TauCeti.goldenEval_apply`: the evaluation at $`\varphi` sends $`a + b \omega` to
  $`a + b \varphi`.
* {forward}`Nat.goldenRatio_pow_le_mul_fib_succ`:
  {forward_lean (ns := Nat)}`φ ^ n ≤ φ * fib (n + 1)`.
* {forward}`TauCeti.log_goldenRatio_lt_one_half`: {lean}`Real.log Real.goldenRatio < 1 / 2`.
* {forward}`TauCeti.one_le_abs_mul_goldenRatio_sub_mul_abs_mul_goldenConj_sub`: for integers $`p`
  and $`q` that are not both zero, $`1 \le |q \cdot \varphi - p| \cdot |q \cdot \psi - p|`.
* {forward}`TauCeti.one_le_abs_mul_goldenRatio_sub_mul_add`: for integers $`p` and $`q` that are not
  both zero, $`1 \le |q \cdot \varphi - p| \cdot (|q \cdot \varphi - p| + |q| \cdot \sqrt{5})`.
* {forward}`TauCeti.le_goldenRatio_mul_of_sq_sub_sqrt_five_mul_add_sq_nonpos`: for $`0 \le x`, the
  inequality $`y^2 - \sqrt{5} \cdot x \cdot y + x^2 \le 0` gives $`y \le \varphi \cdot x`.
* {forward}`TauCeti.two_mul_cos_pi_div_five_eq_goldenRatio`:
  {forward_lean}`2 * Real.cos (Real.pi / 5) = φ`.
* {forward}`TauCeti.two_mul_cos_four_pi_div_five_eq_neg_goldenRatio`,
  {forward}`TauCeti.two_mul_cos_two_pi_div_five_eq_neg_goldenConj`:
  {forward_lean}`2 * Real.cos (4 * π / 5) = -φ` and {forward_lean}`2 * Real.cos (2 * π / 5) = -ψ`.
* {forward}`TauCeti.ofReal_goldenRatio`, {forward}`TauCeti.ofReal_goldenConj`: the complex images of
  $`\varphi` and $`\psi` are $`(1 + \sqrt{5}) / 2` and $`(1 - \sqrt{5}) / 2`.
-/

public section

open Polynomial
open scoped Real

namespace TauCeti

open scoped goldenRatio

/-- The inverse of the golden ratio is $`\varphi^{-1} = \varphi - 1`. -/
theorem inv_goldenRatio_eq_goldenRatio_sub_one : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
  ring

/-- The square of the inverse of the golden ratio is $`{\varphi^{-1}}^2 = 1 - \varphi^{-1}`. -/
theorem inv_goldenRatio_sq : φ⁻¹ ^ 2 = 1 - φ⁻¹ := by
  rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]
  ring

/-- The square root of $`1 - \varphi^{-1}` is the inverse $`\varphi^{-1}` of the golden ratio. -/
theorem sqrt_one_sub_inv_goldenRatio : √(1 - φ⁻¹) = φ⁻¹ := by
  rw [← inv_goldenRatio_sq, Real.sqrt_sq (inv_pos.2 Real.goldenRatio_pos).le]

/-- The powers of $`\varphi^{-1}` satisfy the Fibonacci recurrence:
$`{\varphi^{-1}}^{n + 2} + {\varphi^{-1}}^{n + 1} = {\varphi^{-1}}^n`. -/
theorem inv_goldenRatio_pow_add_two_add_pow_add_one (n : ℕ) :
    φ⁻¹ ^ (n + 2) + φ⁻¹ ^ (n + 1) = φ⁻¹ ^ n := by
  rw [Real.inv_goldenRatio]
  linear_combination (-ψ) ^ n * Real.goldenConj_sq

/-- Multiplying by $`\varphi^2` lowers a power of $`\varphi^{-1}` by two:
$`\varphi^2 \cdot {\varphi^{-1}}^{n + 2} = {\varphi^{-1}}^n`. -/
theorem goldenRatio_sq_mul_inv_goldenRatio_pow_add_two (n : ℕ) :
    φ ^ 2 * φ⁻¹ ^ (n + 2) = φ⁻¹ ^ n := by
  rw [inv_pow, inv_pow]
  field_simp [Real.goldenRatio_ne_zero]
  ring

/-- The powers of $`\varphi^{-1}` are strictly decreasing: $`{\varphi^{-1}}^j < {\varphi^{-1}}^i`
for $`i < j`. -/
theorem inv_goldenRatio_pow_lt_pow_of_lt {i j : ℕ} (h : i < j) : φ⁻¹ ^ j < φ⁻¹ ^ i :=
  pow_lt_pow_right_of_lt_one₀ (inv_pos.2 Real.goldenRatio_pos)
    (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio) h

/-- Evaluation of $`\mathbb{Z}[\varphi] =` {lean}`QuadraticAlgebra ℤ 1 1`, whose generator $`\omega`
satisfies $`\omega^2 = 1 + \omega`, at the golden ratio. -/
noncomputable def goldenEval : QuadraticAlgebra ℤ 1 1 →ₐ[ℤ] ℝ :=
  QuadraticAlgebra.lift ⟨φ, by rw [one_smul, one_smul, ← sq, Real.goldenRatio_sq, add_comm]⟩

@[simp]
theorem goldenEval_apply (z : QuadraticAlgebra ℤ 1 1) : goldenEval z = z.re + z.im * φ := by
  simp [goldenEval, QuadraticAlgebra.lift_apply_apply]

/-- The integer part of the golden ratio is $`1`. -/
@[simp]
theorem floor_goldenRatio : ⌊Real.goldenRatio⌋ = 1 :=
  Int.floor_eq_iff.mpr ⟨by simpa using Real.one_lt_goldenRatio.le, by
    norm_num; linarith [Real.goldenRatio_lt_two]⟩

/-- The fractional part of the golden ratio is $`\varphi - 1`. -/
theorem fract_goldenRatio : Int.fract Real.goldenRatio = Real.goldenRatio - 1 := by
  simp [Int.fract]

/-- The golden ratio is a fixed point of the Gauss map {lean}`fun x : ℝ => (Int.fract x)⁻¹`. -/
theorem inv_fract_goldenRatio : (Int.fract Real.goldenRatio)⁻¹ = Real.goldenRatio := by
  rw [fract_goldenRatio, ← inv_goldenRatio_eq_goldenRatio_sub_one, inv_inv]

/-- The complex roots of $`X^2 - X - 1` are the golden ratio $`\varphi` and its conjugate $`\psi`.
-/
theorem aroots_X_sq_sub_X_sub_one :
    (X ^ 2 - X - 1 : ℤ[X]).aroots ℂ = {(Real.goldenRatio : ℂ), (Real.goldenConj : ℂ)} := by
  have hP : (X ^ 2 - X - 1 : ℤ[X]) = C 1 * X ^ 2 + C (-1) * X + C (-1) := by
    simp [sub_eq_add_neg]
  rw [hP, aroots_quadratic_eq_pair_iff_of_ne_zero' (by simp), map_neg, map_one, neg_neg, div_one,
    div_one]
  exact ⟨mod_cast Real.goldenRatio_add_goldenConj, mod_cast Real.goldenRatio_mul_goldenConj⟩

/-- The Fibonacci numbers grow at least geometrically with ratio the golden ratio:
{forward_lean (ns := Nat)}`φ ^ n ≤ φ * fib (n + 1)`, that is,
{forward_lean (ns := Nat)}`φ ^ (n - 1) ≤ fib (n + 1)` for $`n \ge 1`. -/
theorem _root_.Nat.goldenRatio_pow_le_mul_fib_succ (n : ℕ) : φ ^ n ≤ φ * Nat.fib (n + 1) := by
  cases n with
  | zero => simpa using Real.one_lt_goldenRatio.le
  | succ n =>
    rw [← Real.goldenRatio_mul_fib_succ_add_fib, Nat.fib_add_two]
    push_cast
    nlinarith [Real.one_lt_goldenRatio, (Nat.cast_nonneg (Nat.fib n) : (0 : ℝ) ≤ _)]

/-- The natural logarithm of the golden ratio is strictly less than $`1 / 2`. -/
theorem log_goldenRatio_lt_one_half : Real.log Real.goldenRatio < 1 / 2 := by
  have hφ_sq : Real.goldenRatio ^ 2 < Real.exp 1 := by
    have h21 : Real.goldenRatio ^ 2 < 21 / 8 := by
      have h5 : √(5 : ℝ) < 9 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      rw [Real.goldenRatio_sq, Real.goldenRatio]; linarith
    exact h21.trans (by linarith [Real.exp_one_gt_d9])
  have h := (Real.log_lt_log_iff (pow_pos Real.goldenRatio_pos 2) (Real.exp_pos 1)).mpr hφ_sq
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_exp] at h
  linarith

/-- For integers {lean}`p` and {lean}`q` that are not both zero, the product of
$`|q \cdot \varphi - p|` and $`|q \cdot \psi - p|` is at least $`1`, where $`\psi` is the conjugate
of $`\varphi`. -/
theorem one_le_abs_mul_goldenRatio_sub_mul_abs_mul_goldenConj_sub {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) :
    1 ≤ |q * φ - p| * |q * ψ - p| := by
  -- `q * x - p` vanishes for no irrational `x`: this is `p ≠ 0` when `q = 0`
  have hne : ∀ {x : ℝ}, Irrational x → (q : ℝ) * x - p ≠ 0 := fun {x} hx ↦ by
    rcases eq_or_ne q 0 with rfl | hq
    · simpa using h
    · exact sub_ne_zero.mpr ((hx.intCast_mul hq).ne_int p)
  have hprod : ((q : ℝ) * φ - p) * (q * ψ - p) = ((p ^ 2 - p * q - q ^ 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination (q : ℝ) ^ 2 * Real.goldenRatio_mul_goldenConj -
      (p * q : ℝ) * Real.goldenRatio_add_goldenConj
  have h0 : p ^ 2 - p * q - q ^ 2 ≠ 0 := fun h0 ↦
    mul_ne_zero (hne Real.goldenRatio_irrational) (hne Real.goldenConj_irrational)
      (by rw [hprod, h0, Int.cast_zero])
  rw [← abs_mul, hprod, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h0

/-- For integers {lean}`p` and {lean}`q` that are not both zero, $`x = |q \cdot \varphi - p|`
satisfies $`1 \le x \cdot (x + |q| \cdot \sqrt{5})`. This bounds the approximation error $`x` from
below in terms of $`|q|`. -/
theorem one_le_abs_mul_goldenRatio_sub_mul_add {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) :
    1 ≤ |q * φ - p| * (|q * φ - p| + |(q : ℝ)| * √5) := by
  have hy : (q : ℝ) * ψ - p = q * φ - p - q * √5 := by
    rw [← Real.goldenRatio_sub_goldenConj]
    ring
  have hle : |(q : ℝ) * ψ - p| ≤ |q * φ - p| + |(q : ℝ)| * √5 :=
    calc |(q : ℝ) * ψ - p| = |q * φ - p - q * √5| := by rw [hy]
      _ ≤ |q * φ - p| + |(q : ℝ) * √5| := abs_sub _ _
      _ = |q * φ - p| + |(q : ℝ)| * √5 := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 5)]
  exact (one_le_abs_mul_goldenRatio_sub_mul_abs_mul_goldenConj_sub h).trans
    (mul_le_mul_of_nonneg_left hle (abs_nonneg _))

/-- For $`0 \le x`, the inequality $`y^2 - \sqrt{5} \cdot x \cdot y + x^2 \le 0` gives
$`y \le \varphi \cdot x`: the roots of $`t^2 - \sqrt{5} \cdot t + 1` are $`\varphi` and
$`\varphi - 1`. -/
theorem le_goldenRatio_mul_of_sq_sub_sqrt_five_mul_add_sq_nonpos {x y : ℝ} (hx : 0 ≤ x)
    (h : y ^ 2 - √5 * x * y + x ^ 2 ≤ 0) : y ≤ φ * x := by
  have hs2 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : (y - φ * x) * (y - (φ - 1) * x) = y ^ 2 - √5 * x * y + x ^ 2 := by
    rw [Real.goldenRatio]
    linear_combination (x ^ 2 / 4) * hs2
  by_contra hc
  have h₁ : 0 < y - φ * x := sub_pos.2 (not_le.1 hc)
  have h₂ : 0 < y - (φ - 1) * x := by nlinarith
  nlinarith [mul_pos h₁ h₂]

/-- $`2 \cdot \cos (\pi / 5)` equals the golden ratio $`\varphi`. -/
theorem two_mul_cos_pi_div_five_eq_goldenRatio :
    2 * Real.cos (Real.pi / 5) = Real.goldenRatio := by
  rw [Real.goldenRatio]
  norm_num [Real.cos_pi_div_five]
  ring

/-- $`2 \cdot \cos (4\pi / 5)` equals $`-\varphi`. -/
theorem two_mul_cos_four_pi_div_five_eq_neg_goldenRatio :
    2 * Real.cos (4 * Real.pi / 5) = -Real.goldenRatio := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, mul_neg,
    two_mul_cos_pi_div_five_eq_goldenRatio]

/-- $`2 \cdot \cos (2\pi / 5)` equals $`-\psi`, for the conjugate $`\psi` of the golden ratio. -/
theorem two_mul_cos_two_pi_div_five_eq_neg_goldenConj :
    2 * Real.cos (2 * Real.pi / 5) = -Real.goldenConj := by
  rw [mul_div_assoc, Real.cos_two_mul, Real.cos_pi_div_five, Real.goldenConj]
  linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)

/-- The complex image of the golden ratio is $`(1 + \sqrt{5}) / 2`. -/
theorem ofReal_goldenRatio : (Real.goldenRatio : ℂ) = (1 + (√5 : ℂ)) / 2 := by
  rw [Real.goldenRatio]
  push_cast
  ring

/-- The complex image of the conjugate of the golden ratio is $`(1 - \sqrt{5}) / 2`. -/
theorem ofReal_goldenConj : (Real.goldenConj : ℂ) = (1 - (√5 : ℂ)) / 2 := by
  rw [Real.goldenConj]
  push_cast
  ring

end TauCeti
