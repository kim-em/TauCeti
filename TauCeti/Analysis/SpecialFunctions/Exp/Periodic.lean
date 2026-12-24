/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The periods of $`\exp(\pi(i) \cdot)` and $`\exp(2 \pi i \cdot)`, and branches of the logarithm

Mathlib characterises equality of complex exponentials by {name}`Complex.exp_eq_exp_iff_exists_int`:
$`\exp x = \exp y` if and only if $`x - y \in 2 \pi i \mathbb{Z}`. This file records the forms of
the sufficient condition used for the factors $`\exp(\pi(i, x))` of theta series and modular forms,
where the period is $`2` in the variable $`x`, and for the additive character
$`e(x) = \exp(2 \pi i x)`, where the period is $`1`. Conversely, if $`\exp(\pi(x, i))` is real for a
real number $`x`, then $`x` is an integer, and the parity of $`x` is the sign of $`\exp(\pi(x, i))`.
Multiplying by an integer power of $`q = \exp(2 \pi i \tau)` shifts the coefficient of $`\tau` in
$`\exp(2 \pi i (x(\tau) + y))`; for real $`x` and $`y` and $`\tau` off the real axis, this
exponential is $`1` only when $`x = 0` and $`y` is an integer. For every complex $`\tau`, $`q` is
the square of $`\exp(\pi(i, \tau))` and has norm $`\exp(-2 \pi \operatorname{Im} \tau)`, from which
the norm of $`\exp(2 \pi i (x(\tau) + y))` follows for real $`x`; and $`x \mapsto \exp(2 \pi i x)`
is a surjective homomorphism from $`\mathbb{C}` onto the units of $`\mathbb{C}` with kernel
$`\mathbb{Z}`.

Two logarithms of the same number differ by $`2 \pi i k` for an integer $`k`, so dividing them by
$`2 \pi i` and using them as coefficients of a vector $`v` changes the result by $`k \cdot v`. Near
$`z_0^m`, the expression $`\log z_0 + (1 / m) \log (t / z_0^m)` is a logarithm of an $`m`-th root of
$`t`; it is continuous in $`t` near $`z_0^m`, unlike the principal root. Likewise
$`\log z_0 + \log (t / z_0)` is a logarithm of $`t`, continuous in $`t` near $`z_0`.

## Main declarations

* {forward}`Complex.exp_pi_mul_I_mul_eq_of_sub_eq`: $`\exp(\pi(i, a)) = \exp(\pi(i, b))` whenever
  $`a - b` is an even integer.
* {forward}`Complex.neg_one_zpow_eq_exp_intCast_mul_pi_mul_I`: $`(-1)^n = \exp (n \pi i)` for an
  integer $`n`; {forward}`Complex.exp_intCast_mul_pi_mul_I`,
  {forward}`Complex.exp_neg_intCast_mul_pi_mul_I`: $`\exp (\pm n \pi i) = (-1)^n`.
* {forward}`Complex.exists_int_eq_of_exp_pi_mul_I_eq`: if $`\exp(\pi(x, i))` is real for real $`x`,
  then $`x` is an integer $`k` and $`\exp (\pi x i) = (-1)^k`.
* {forward}`Complex.exp_two_pi_mul_I_mul_add_intCast`: $`\exp(2 \pi i (z + k)) = \exp(2 \pi i z)`
  for an integer $`k`.
* {forward}`Complex.exp_two_pi_mul_I_mul_eq_one_iff`: $`\exp(2 \pi i z) = 1` iff $`z` is an integer.
* {forward}`Complex.exp_neg_two_pi_mul_I_mul_add_intCast`:
  $`\exp (-(2 \pi i (z + k))) = \exp (-(2 \pi i z))` for an integer $`k`.
* {forward}`Complex.exp_neg_two_pi_mul_I_mul_intCast_add_mul_I`:
  $`\exp(-2 \pi i (k + y(i))) = \exp(2 \pi y)` for an integer $`k` and real $`y`.
* {forward}`Complex.exp_neg_two_pi_mul_I_mul_eq_one_iff`: $`\exp(-2 \pi i z) = 1` iff $`z` is an
  integer.
* {forward}`Complex.exp_neg_two_pi_mul_I_mul_ne_one_of_im_ne_zero`,
  {forward}`Complex.exp_neg_two_pi_mul_I_mul_ne_one_of_re_mem_Ioo`,
  {forward}`Complex.exp_neg_two_pi_mul_I_mul_intCast_add_ne_one_of_abs_re_lt_one`: pole-exclusion
  lemmas for $`\exp(-2 \pi i z) - 1` off the real axis, strictly between integers, and near an
  integer.
* {forward}`Complex.exp_two_pi_mul_I_mul_pow`: $`(\exp (2\pi i a))^n = \exp (2\pi i n a)` for
  $`a : \mathbb{C}` and $`n : \mathbb{N}`.
* {forward}`Complex.exists_int_eq_mul_of_exp_two_pi_mul_I_pow_eq_one`: if
  $`\exp (2 \pi i r)^n = 1`, then $`n \cdot r` is an integer, including $`n = 0`.
* {forward}`Complex.exists_int_eq_mul_mem_Ico_of_exp_two_pi_mul_I_pow_eq_one`: for
  $`0 \le r < 1` and positive $`t`, that integer lies in $`[0, t)`.
* {forward}`Complex.exp_two_pi_mul_I_mul_zpow_mul_exp`:
  $`\exp(2 \pi i \tau)^k \exp(2 \pi i (x \tau + y)) = \exp(2 \pi i ((k + x) \tau + y))` for an
  integer $`k` and arbitrary complex $`x`, $`y` and $`\tau`.
* {forward}`Complex.norm_exp_two_pi_mul_I_mul_ofReal`: $`\|\exp (2 \pi i x)\| = 1` for real $`x`.
* {forward}`Complex.norm_exp_two_pi_mul_ofReal_mul_I`: the same with the factors ordered
  $`2 \pi x i`.
* {forward}`Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq`:
  $`\exp (2 \pi i \tau) = \exp (\pi i \tau)^2`.
* {forward}`Complex.norm_exp_two_pi_mul_I_mul`: $`\|q\| = \exp (-2 \pi \operatorname{Im} \tau)` for
  $`q = \exp(2 \pi i \tau)`.
* {forward}`Complex.norm_exp_two_pi_mul_I_mul_ofReal_mul_add`: for real $`x` and complex $`y`,
  $`\|\exp (2 \pi i (x \tau + y))\| = \exp (-2 \pi \operatorname{Im} y) \|q\|^x`;
  {forward}`Complex.norm_exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal` is the case of real $`y`, where
  the norm is $`\|q\|^x`.
* {forward}`Complex.norm_one_sub_exp_two_pi_mul_I_mul_ofReal`:
  $`\|1 - \exp (2 \pi i y)\| = |2 \sin (\pi y)|` for real $`y`.
* {forward}`Complex.exp_two_pi_mul_I_mul_ofReal_eq_one_iff`: $`\exp(2 \pi i x) = 1` for real $`x` if
  and only if $`x` is an integer.
* {forward}`Complex.exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal_eq_one_iff`: for real $`x` and $`y`
  and $`\operatorname{Im} \tau \ne 0`, $`\exp(2 \pi i (x(\tau) + y)) = 1` if and only if $`x = 0`
  and $`y` is an integer.
* {forward}`Complex.exists_div_two_pi_I_smul_eq_add_zsmul`: if $`\exp a = \exp b`, then
  $`(a / 2 \pi i) \bullet v = (b / 2 \pi i) \bullet v + k \bullet v` for an integer $`k`.
* {forward}`Complex.exp_log_add_inv_mul_log_div_pow`: $`\exp (\log z_0 + (1 / m) \log (t / z_0^m))`
  is an $`m`-th root of every $`t \ne 0`.
* {forward}`Complex.exp_log_add_log_div`: $`\log z_0 + \log (t / z_0)` is a logarithm of every
  $`t \ne 0`.
* {forward}`TauCeti.expTwoPiIMulHom`: the exponential $`x \mapsto \exp(2 \pi i x)` as a homomorphism
  from $`\mathbb{C}` onto the units of $`\mathbb{C}`, written additively
  ({forward}`TauCeti.surjective_expTwoPiIMulHom`), with kernel $`\mathbb{Z}`
  ({forward}`TauCeti.ker_expTwoPiIMulHom`).
* {forward}`Complex.eq_of_exp_eq_of_abs_im_sub_lt`, {forward}`Complex.eq_of_exp_eq_of_norm_sub_lt`:
  local injectivity of $`\exp` when $`|\operatorname{Im}(a - b)| < 2 \pi` or $`\|a - b\| < 2 \pi`.
* {forward}`Complex.exp_ne_exp_neg`: an exponential differs from its reciprocal away from
  $`\pi i \mathbb{Z}`.
* {forward}`Function.forall_add_eq_cexp_mul_iff_exists_periodic`: a function has exponential
  multiplier under translation iff it factors as an exponential times a periodic function (Floquet
  form).
-/

public section

open Real

namespace Complex

/-- $`\exp(\pi(i, a)) = \exp(\pi(i, b))` whenever $`a - b` is an even integer. -/
theorem exp_pi_mul_I_mul_eq_of_sub_eq {a b : ℂ} {m : ℤ} (h : a - b = 2 * m) :
    cexp (π * I * a) = cexp (π * I * b) :=
  exp_eq_exp_iff_exists_int.mpr ⟨m, by linear_combination (π * I) * h⟩

/-- The sign $`(-1)^n` as an exponential: $`(-1)^n = \exp (n \pi i)` for an integer {lean}`n`. -/
theorem neg_one_zpow_eq_exp_intCast_mul_pi_mul_I (n : ℤ) : (-1 : ℂ) ^ n = cexp (n * (π * I)) := by
  rw [exp_intCast_mul, exp_pi_mul_I]

/-- $`\exp (n \pi i) = (-1)^n` for an integer {lean}`n`. -/
theorem exp_intCast_mul_pi_mul_I (n : ℤ) : cexp (n * π * I) = (-1) ^ n := by
  rw [neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, mul_assoc]

/-- $`\exp (-(n \pi i)) = (-1)^n` for an integer {lean}`n`. -/
theorem exp_neg_intCast_mul_pi_mul_I (n : ℤ) : cexp (-(n * π * I)) = (-1) ^ n := by
  rw [exp_neg, exp_intCast_mul_pi_mul_I, ← inv_zpow, inv_neg_one]

/-- If $`\exp(\pi(x, i))` is a real number {lean}`u` for a real number {lean}`x`, then {lean}`x` is
an integer $`k` with $`(-1)^k = u`. -/
theorem exists_int_eq_of_exp_pi_mul_I_eq {x u : ℝ} (h : cexp (↑(π * x) * I) = u) :
    ∃ k : ℤ, x = k ∧ ((k.negOnePow : ℤ) : ℝ) = u := by
  have hsin : Real.sin (π * x) = 0 := by
    rw [← exp_ofReal_mul_I_im, h, ofReal_im]
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
  have hx : x = k := by
    have := Real.pi_pos.ne'
    field_simp at hk
    linarith
  refine ⟨k, hx, ?_⟩
  have h2 : cexp (↑(π * x) * I) = (k.negOnePow : ℤ) := by
    rw [hx, show (↑(π * (k : ℝ)) : ℂ) * I = k * (π * I) by push_cast; ring, exp_intCast_mul,
      exp_pi_mul_I, Int.cast_negOnePow ℂ k]
  exact_mod_cast h2.symm.trans h

/-- $`e(z + k) = e(z)` for $`e(z) = \exp(2 \pi i z)` and an integer {lean}`k`. -/
@[simp]
theorem exp_two_pi_mul_I_mul_add_intCast (z : ℂ) (k : ℤ) :
    cexp (2 * π * I * (z + k)) = cexp (2 * π * I * z) := by
  rw [mul_add, exp_add, mul_comm (2 * π * I) (k : ℂ), exp_int_mul_two_pi_mul_I, mul_one]

/-- $`\exp(2 \pi i z) = 1` if and only if {lean}`z` is an integer. -/
theorem exp_two_pi_mul_I_mul_eq_one_iff {z : ℂ} :
    cexp (2 * π * I * z) = 1 ↔ ∃ m : ℤ, z = m := by
  refine ⟨fun h => ?_, fun ⟨m, hm⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := exp_eq_one_iff.mp h
    exact ⟨k, mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination hk)⟩
  · rw [hm, mul_comm (2 * π * I : ℂ), exp_int_mul_two_pi_mul_I]

/-- $`\exp (-(2 \pi i (z + k))) = \exp (-(2 \pi i z))` for an integer {lean}`k`. -/
@[simp]
theorem exp_neg_two_pi_mul_I_mul_add_intCast (z : ℂ) (k : ℤ) :
    cexp (-(2 * π * I * (z + k))) = cexp (-(2 * π * I * z)) := by
  have hsplit : -(2 * π * I * (z + k)) = (-k : ℤ) * (2 * π * I) + -(2 * π * I * z) := by
    push_cast; ring
  rw [hsplit, exp_add, exp_int_mul_two_pi_mul_I, one_mul]

/-- Along a vertical line at an integer abscissa {lean}`k`,
$`\exp(-2 \pi i (k + i(y))) = \exp(2 \pi y)`. -/
@[simp]
theorem exp_neg_two_pi_mul_I_mul_intCast_add_mul_I (k : ℤ) (y : ℝ) :
    cexp (-(2 * π * I * ((k : ℂ) + (y : ℂ) * I))) = (Real.exp (2 * π * y) : ℂ) := by
  rw [add_comm (k : ℂ), exp_neg_two_pi_mul_I_mul_add_intCast]
  have hy : -(2 * π * I * ((y : ℂ) * I)) = ((2 * π * y : ℝ) : ℂ) := by
    calc -(2 * π * I * ((y : ℂ) * I)) = -2 * (π : ℂ) * (y : ℂ) * (I * I) := by ring
      _ = ((2 * π * y : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
  rw [hy, ofReal_exp]

/-- $`\exp(-2 \pi i z) = 1` if and only if {lean}`z` is an integer. -/
theorem exp_neg_two_pi_mul_I_mul_eq_one_iff {z : ℂ} :
    cexp (-2 * π * I * z) = 1 ↔ ∃ m : ℤ, z = m := by
  have hneg : (-2 * π * I : ℂ) * z = 2 * π * I * (-z) := by ring
  rw [hneg, exp_two_pi_mul_I_mul_eq_one_iff]
  exact ⟨fun ⟨m, hm⟩ => ⟨-m, by push_cast; linear_combination -hm⟩,
    fun ⟨m, hm⟩ => ⟨-m, by push_cast; linear_combination -hm⟩⟩

/-- $`\exp(-2 \pi i z) \ne 1` off the real axis. -/
theorem exp_neg_two_pi_mul_I_mul_ne_one_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    cexp (-2 * π * I * z) ≠ 1 := fun h => by
  obtain ⟨m, rfl⟩ := exp_neg_two_pi_mul_I_mul_eq_one_iff.mp h
  exact hz (intCast_im m)

/-- $`\exp(-2 \pi i z) \ne 1` whenever $`\operatorname{Re} z` lies strictly between two consecutive
integers. -/
theorem exp_neg_two_pi_mul_I_mul_ne_one_of_re_mem_Ioo {z : ℂ} (j : ℤ)
    (hz : z.re ∈ Set.Ioo (j : ℝ) (j + 1)) : cexp (-2 * π * I * z) ≠ 1 := fun h => by
  obtain ⟨m, rfl⟩ := exp_neg_two_pi_mul_I_mul_eq_one_iff.mp h
  have h1 : (j : ℝ) < m := by simpa using hz.1
  have h2 : (m : ℝ) < (j + 1 : ℤ) := by push_cast; simpa using hz.2
  have : j < m := by exact_mod_cast h1
  have : m < j + 1 := by exact_mod_cast h2
  omega

/-- If $`w \ne 0` and $`|\operatorname{Re} w| < 1`, then {lean}`w` is not an integer, so
$`\exp (-2 \pi i (k + w)) \ne 1`. In particular this holds for $`0 < \|w\| < 1`. -/
theorem exp_neg_two_pi_mul_I_mul_intCast_add_ne_one_of_abs_re_lt_one (k : ℤ) {w : ℂ}
    (hw0 : w ≠ 0) (hw1 : |w.re| < 1) : cexp (-2 * π * I * ((k : ℂ) + w)) ≠ 1 := by
  simp only [add_comm (k : ℂ), neg_mul, exp_neg_two_pi_mul_I_mul_add_intCast]
  simp only [← neg_mul]
  intro h
  obtain ⟨m, rfl⟩ := exp_neg_two_pi_mul_I_mul_eq_one_iff.mp h
  rw [intCast_re] at hw1
  exact hw0 (by exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast hw1))

/-- Raising $`e^{2\pi i a}` to a natural power {lean}`n` multiplies the exponent by {lean}`n`. -/
theorem exp_two_pi_mul_I_mul_pow (a : ℂ) (n : ℕ) :
    cexp (2 * π * I * a) ^ n = cexp (2 * π * I * n * a) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  ring

/-- $`q^k e^{2 \pi i (x \tau + y)} = e^{2 \pi i ((k + x) \tau + y)}` for $`q = e^{2\pi i \tau}`, an
integer {lean}`k` and arbitrary complex {lean}`x`, {lean}`y` and {lean}`τ`: multiplying by an
integer power of $`q` shifts the coefficient of {lean}`τ`. -/
theorem exp_two_pi_mul_I_mul_zpow_mul_exp (k : ℤ) (x y τ : ℂ) :
    cexp (2 * π * I * τ) ^ k * cexp (2 * π * I * (x * τ + y)) =
      cexp (2 * π * I * ((k + x) * τ + y)) := by
  rw [← exp_intCast_mul, ← exp_add]
  ring_nf

/-- $`\|e(x)\| = 1` for $`e(x) = \exp(2 \pi i x)` and real {lean}`x`. -/
@[simp]
theorem norm_exp_two_pi_mul_I_mul_ofReal (x : ℝ) : ‖cexp (2 * π * I * x)‖ = 1 := by
  simp [norm_exp]

/-- $`\|\exp (2 \pi x i)\| = 1` for real {lean}`x`: {name}`norm_exp_two_pi_mul_I_mul_ofReal` with
the factors in the order of the holonomies $`\exp(2 \pi \theta i)` of flat lines. -/
theorem norm_exp_two_pi_mul_ofReal_mul_I (x : ℝ) : ‖cexp (2 * π * x * I)‖ = 1 := by
  rw [mul_right_comm, norm_exp_two_pi_mul_I_mul_ofReal]

/-- $`q = \exp(2 \pi i \tau)` is the square of $`\exp(\pi(i, \tau))`, for every complex {lean}`τ`.
-/
theorem exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq (τ : ℂ) :
    cexp (2 * π * I * τ) = cexp (π * I * τ) ^ 2 := by
  rw [← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- $`\|q\| = \exp (-2 \pi \operatorname{Im} \tau)` for $`q = \exp(2 \pi i \tau)` and every complex
{lean}`τ`. -/
theorem norm_exp_two_pi_mul_I_mul (τ : ℂ) :
    ‖cexp (2 * π * I * τ)‖ = Real.exp (-(2 * π * τ.im)) := by
  simp [norm_exp]

/-- $`\|\exp (2 \pi i (x \tau + y))\| = \exp (-2 \pi \operatorname{Im} y) \|q\|^x` for
$`q = \exp(2 \pi i \tau)`, real {lean}`x` and complex {lean}`y` and {lean}`τ`. -/
theorem norm_exp_two_pi_mul_I_mul_ofReal_mul_add (x : ℝ) (y τ : ℂ) :
    ‖cexp (2 * π * I * (x * τ + y))‖ =
      Real.exp (-(2 * π * y.im)) * ‖cexp (2 * π * I * τ)‖ ^ x := by
  rw [norm_exp, norm_exp_two_pi_mul_I_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  simp
  ring

/-- $`\|\exp (2 \pi i (x \tau + y))\| = \|q\|^x` for $`q = \exp(2 \pi i \tau)`, real {lean}`x` and
{lean}`y` and complex {lean}`τ`. -/
theorem norm_exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal (x y : ℝ) (τ : ℂ) :
    ‖cexp (2 * π * I * (x * τ + y))‖ = ‖cexp (2 * π * I * τ)‖ ^ x := by
  simp [norm_exp_two_pi_mul_I_mul_ofReal_mul_add]

/-- $`\|1 - \exp (2 \pi i y)\| = |2 \sin (\pi y)|` for real {lean}`y`. -/
theorem norm_one_sub_exp_two_pi_mul_I_mul_ofReal (y : ℝ) :
    ‖1 - cexp (2 * π * I * y)‖ = |2 * Real.sin (π * y)| := by
  -- Express the exponent as `I * ofReal (2 * π * y)` to match `norm_exp_I_mul_ofReal_sub_one`.
  have harg : (2 : ℂ) * π * I * y = I * ((2 * π * y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [norm_sub_rev, harg, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  ring_nf

/-- $`\exp(2 \pi i x) = 1` for real {lean}`x` if and only if {lean}`x` is an integer. -/
theorem exp_two_pi_mul_I_mul_ofReal_eq_one_iff (x : ℝ) :
    cexp (2 * π * I * x) = 1 ↔ ∃ n : ℤ, x = n := by
  rw [exp_two_pi_mul_I_mul_eq_one_iff (z := (x : ℂ))]
  exact_mod_cast Iff.rfl

/-- If the shift exponential has {lean}`n`-th power one, then $`n \cdot r` has an integral lift.
This also applies to $`n = 0`. -/
theorem exists_int_eq_mul_of_exp_two_pi_mul_I_pow_eq_one (n : ℕ) (r : ℝ)
    (h : Complex.exp (2 * Real.pi * Complex.I * r) ^ n = 1) :
    ∃ z : ℤ, (n : ℝ) * r = z := by
  rw [exp_two_pi_mul_I_mul_pow] at h
  exact (exp_two_pi_mul_I_mul_ofReal_eq_one_iff _).mp (by simpa [mul_assoc] using h)

/-- For the normalized representative $`0 \le r < 1`, the integral lift lies in the canonical
residue interval $`0 \le z < t`. -/
theorem exists_int_eq_mul_mem_Ico_of_exp_two_pi_mul_I_pow_eq_one (t : ℕ+) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : Complex.exp (2 * Real.pi * Complex.I * r) ^ (t : ℕ) = 1) :
    ∃ z : ℤ, (t : ℝ) * r = z ∧ 0 ≤ z ∧ z < t := by
  obtain ⟨z, hz⟩ := exists_int_eq_mul_of_exp_two_pi_mul_I_pow_eq_one (t : ℕ) r h
  refine ⟨z, hz, ?_, ?_⟩
  · have hz0 : (0 : ℝ) ≤ z := by
      rw [← hz]
      exact mul_nonneg (by positivity) hr0
    exact_mod_cast hz0
  · have hzlt : (z : ℝ) < t := by
      rw [← hz]
      nlinarith [show (0 : ℝ) < t by positivity]
    exact_mod_cast hzlt

/-- Off the real axis, $`\exp(2 \pi i (x(\tau) + y)) = 1` for real {lean}`x` and {lean}`y` if and
only if $`x = 0` and {lean}`y` is an integer: the imaginary part $`x \operatorname{Im} \tau` of
$`x \tau + y` must vanish. This holds in both the upper and the lower half-plane. -/
theorem exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal_eq_one_iff {x y : ℝ} {τ : ℂ}
    (hτ : τ.im ≠ 0) : cexp (2 * π * I * (x * τ + y)) = 1 ↔ x = 0 ∧ ∃ k : ℤ, y = k := by
  rw [exp_two_pi_mul_I_mul_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hx, k, hy⟩ ↦ ⟨k, by simp [hx, hy]⟩⟩
  have hx : x = 0 := by simpa [hτ] using congrArg im hk
  exact ⟨hx, k, by simpa [hx] using congrArg re hk⟩

/-- Two logarithms of the same number, divided by $`2 \pi i`, differ by an integer; so the vectors
$`(a / 2 \pi i) \bullet v` and $`(b / 2 \pi i) \bullet v` differ by an integer multiple of
{lean}`v`. -/
theorem exists_div_two_pi_I_smul_eq_add_zsmul {E : Type*} [AddCommGroup E] [Module ℂ E]
    {a b : ℂ} (h : exp a = exp b) (v : E) :
    ∃ k : ℤ, (a / (2 * π * I)) • v = (b / (2 * π * I)) • v + k • v := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  rw [hk, ← Int.cast_smul_eq_zsmul ℂ, ← add_smul, add_div, mul_div_cancel_right₀ _ h2]

/-- A branch of the {lean}`m`-th root near $`z_0^m`: $`\exp (\log z_0 + (1 / m) \log (t / z_0^m))`
is an {lean}`m`-th root of every $`t \ne 0`. -/
theorem exp_log_add_inv_mul_log_div_pow {m : ℕ} [NeZero m] {z₀ t : ℂ} (hz₀ : z₀ ≠ 0)
    (ht : t ≠ 0) : exp (log z₀ + (m : ℂ)⁻¹ * log (t / z₀ ^ m)) ^ m = t := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  rw [← exp_natCast_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hm, one_mul, exp_add,
    exp_natCast_mul, exp_log hz₀, exp_log (div_ne_zero ht (pow_ne_zero m hz₀)),
    mul_div_cancel₀ _ (pow_ne_zero m hz₀)]

/-- A branch of the logarithm near $`z_0 \ne 0`: {lean}`log z₀ + log (t / z₀)` is a logarithm of
every $`t \ne 0`. Unlike the principal logarithm, it is holomorphic near {lean}`z₀` even when
{lean}`z₀` lies on the branch cut
({name (scope := "TauCeti.Analysis.SpecialFunctions.Complex.Log.Deriv")}`Complex.contDiffAt_log_add_log_div`).
-/
theorem exp_log_add_log_div {z₀ t : ℂ} (hz₀ : z₀ ≠ 0) (ht : t ≠ 0) :
    exp (log z₀ + log (t / z₀)) = t := by
  rw [exp_add, exp_log hz₀, exp_log (div_ne_zero ht hz₀), mul_div_cancel₀ _ hz₀]

/-- Two complex numbers with equal exponentials whose imaginary parts differ by strictly less than
the period $`2 \pi` are equal. -/
theorem eq_of_exp_eq_of_abs_im_sub_lt {a b : ℂ} (h : exp a = exp b)
    (him : |(a - b).im| < 2 * π) : a = b := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp h
  have him' : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
    have hsub : (a - b).im = k * (2 * π) := by simp [sub_eq_iff_eq_add'.mpr hk]
    simpa [hsub, abs_mul, abs_of_pos two_pi_pos] using him
  have hk0 : k = 0 :=
    Int.abs_lt_one_iff.mp (by exact_mod_cast lt_of_mul_lt_mul_right him' two_pi_pos.le)
  simp [hk, hk0]

/-- Two complex numbers within distance $`2 \pi` with equal exponentials are equal. -/
theorem eq_of_exp_eq_of_norm_sub_lt {a b : ℂ} (h : exp a = exp b)
    (hnorm : ‖a - b‖ < 2 * π) : a = b :=
  eq_of_exp_eq_of_abs_im_sub_lt h ((abs_im_le_norm (a - b)).trans_lt hnorm)

/-- A complex exponential equals its reciprocal only at integer multiples of $`\pi i`. -/
theorem exp_ne_exp_neg {z : ℂ} (hz : ∀ n : ℤ, z ≠ n * (π * I)) :
    exp z ≠ exp (-z) := by
  intro h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  exact hz n (by linear_combination hn / 2)

end Complex

namespace TauCeti

open Complex

/-- The exponential $`x \mapsto \exp(2 \pi i x)` as a homomorphism from $`\mathbb{C}` to the units
of $`\mathbb{C}`, written additively. -/
noncomputable def expTwoPiIMulHom : ℂ →+ Additive ℂˣ :=
  expMonoidHom.toHomUnits.toAdditiveLeft.comp (AddMonoidHom.mulLeft (2 * π * I))

/-- {name}`TauCeti.expTwoPiIMulHom` sends {lean}`x` to $`\exp(2 \pi i x)`. -/
@[simp]
theorem expTwoPiIMulHom_apply (x : ℂ) :
    expTwoPiIMulHom x = .ofMul (Units.mk0 (cexp (2 * π * I * x)) (exp_ne_zero _)) :=
  Units.ext rfl

/-- Every unit $`t` of $`\mathbb{C}` is $`\exp(2 \pi i x)` for some $`x`, namely
$`x = \log t / (2 \pi i)`. -/
theorem surjective_expTwoPiIMulHom : Function.Surjective expTwoPiIMulHom := by
  intro t
  refine ⟨log (t.toMul : ℂ) / (2 * π * I), ?_⟩
  rw [expTwoPiIMulHom_apply, ← ofMul_toMul t]
  congr 1
  ext
  simp [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log t.toMul.ne_zero]

/-- The kernel of {name}`TauCeti.expTwoPiIMulHom` is $`\mathbb{Z}`, i.e.,
{lean}`AddSubgroup.zmultiples (1 : ℂ)`. -/
@[simp]
theorem ker_expTwoPiIMulHom : expTwoPiIMulHom.ker = AddSubgroup.zmultiples (1 : ℂ) := by
  ext x
  rw [AddMonoidHom.mem_ker, expTwoPiIMulHom_apply, ofMul_eq_zero, Units.ext_iff,
    Units.val_mk0, Units.val_one, exp_two_pi_mul_I_mul_eq_one_iff, AddSubgroup.mem_zmultiples_iff]
  simp [eq_comm]

end TauCeti

namespace Function

open Complex

/-- *Floquet form.* A function satisfies $`u(x + T) = e^{i T \nu} u(x)` for all $`x` iff it is
$`e^{i \nu x} P(x)` with $`P` {lean}`T`-periodic. -/
theorem forall_add_eq_cexp_mul_iff_exists_periodic {T : ℝ} {u : ℝ → ℂ} {ν : ℂ} :
    (∀ x, u (x + T) = cexp (T * I * ν) * u x) ↔
      ∃ P : ℝ → ℂ, Function.Periodic P T ∧ ∀ x, u x = cexp (I * ν * x) * P x := by
  constructor
  · intro h
    refine ⟨fun x ↦ cexp (-(I * ν * x)) * u x, fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [h x, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · rintro ⟨P, hP, hu⟩ x
    rw [hu, hu, hP x, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

end Function
