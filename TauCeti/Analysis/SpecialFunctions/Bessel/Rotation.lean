/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Bessel.Hankel
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi
import scripts.DocRoles

set_option doc.verso true

/-!
# Bessel functions across the cut: rotation of the argument and conjugation

With the principal power, $`J_{\nu}(z) = (z / 2)^{\nu} \mathbf{F}(\nu + 1, -(z / 2)^2)` and
$`I_{\nu}(z) = (z / 2)^{\nu} \mathbf{F}(\nu + 1, (z / 2)^2)`, where the regularized series
$`\mathbf{F}` is entire and depends on $`z` only through $`z^2`. So a rotation of the argument by a
multiple of $`\pi` changes $`J_{\nu}` and $`I_{\nu}` only through the power $`(z / 2)^{\nu}`:

$`J_{\nu}(z e^{m\pi i}) = e^{m\nu\pi i} J_{\nu}(z)`,
$`I_{\nu}(z e^{m\pi i}) = e^{m\nu\pi i} I_{\nu}(z)` (DLMF 10.11.1, 10.34.1),

for an integer $`m` and every $`z` for which $`z e^{m\pi i}` has the principal argument
$`\arg z + m\pi`. In terms of $`-z`, which is the only nontrivial case for principal values:
$`J_{\nu}(-z) = e^{\nu\pi i} J_{\nu}(z)` for $`\arg z \le 0`, and
$`J_{\nu}(-z) = e^{-\nu\pi i} J_{\nu}(z)` for $`0 < \arg z`, and likewise for $`I_{\nu}`. On the
negative real axis, where $`\arg z = \pi`, this gives the values of $`J_{\nu}` and $`I_{\nu}` on the
cut in terms of those on the positive real axis.

Since $`Y_{\nu} = (J_{\nu} \cos \nu\pi - J_{-\nu}) / \sin \nu\pi` off the integers, the rotation of
$`J_{\pm\nu}` gives that of $`Y_{\nu}`, which picks up a multiple of $`J_{\nu}`:

$`Y_{\nu}(z e^{m\pi i}) = e^{-m\nu\pi i} Y_{\nu}(z) + 2i \sin(m\nu\pi) \cot(\nu\pi) J_{\nu}(z)`
(DLMF 10.11.2).

In terms of $`-z` this is
$`Y_{\nu}(-z) = e^{\mp\nu\pi i} Y_{\nu}(z) \pm 2i \cos(\nu\pi) J_{\nu}(z)`, with the upper signs for
$`\arg z \le 0` and the lower signs for $`0 < \arg z`. Both sides of this form are entire in $`\nu`,
so it holds at the integer orders too, by continuity in the order; at an integer order $`n` it gives
$`Y_n(z e^{m\pi i}) = (-1)^{mn} (Y_n(z) + 2im J_n(z))` (DLMF 10.11.6). The Hankel functions
$`H^{(1)}_{\nu} = J_{\nu} + i Y_{\nu}` and $`H^{(2)}_{\nu} = J_{\nu} - i Y_{\nu}` follow: for
instance $`H^{(1)}_{\nu}(-z) = -e^{-\nu\pi i} H^{(2)}_{\nu}(z)` for $`\arg z \le 0` and
$`H^{(2)}_{\nu}(-z) = -e^{\nu\pi i} H^{(1)}_{\nu}(z)` for $`0 < \arg z` (DLMF 10.11.5). For
$`z \ne 0`, the hypothesis that $`z e^{m\pi i}` has the principal argument $`\arg z + m\pi` allows
only $`m \in \{-1, 0, 1\}`
({name}`TauCeti.eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I`), so $`z e^{m\pi i}` is
$`z` or $`-z`.

Conjugation: $`J`, $`Y` and $`I` at the conjugate order and the conjugate argument are the
conjugates of their values, off the negative real axis; for a real order this is
$`J_{\nu}(\operatorname{conj} z) = \operatorname{conj} J_{\nu}(z)` and likewise for $`Y_{\nu}` and
$`I_{\nu}` (DLMF 10.11.9, 10.34.7). For an integer order the formulas for $`J_n` and $`I_n` hold for
every $`z`. Conjugation exchanges the two Hankel functions (DLMF 10.11.9).

## Main results

* {forward}`Complex.besselJ_mul_exp_int_mul_pi_mul_I`,
  {forward}`Complex.besselI_mul_exp_int_mul_pi_mul_I`: DLMF 10.11.1 and 10.34.1;
  {forward}`Complex.besselJ_intCast_mul_exp_int_mul_pi_mul_I`: DLMF 10.11.1 at an integer order,
  $`J_n(z e^{m\pi i}) = (-1)^{mn} J_n(z)`, for every $`z`.
* {forward}`Complex.besselJ_neg_of_arg_nonpos`, {forward}`Complex.besselJ_neg_of_arg_pos`,
  {forward}`Complex.besselI_neg_of_arg_nonpos`, {forward}`Complex.besselI_neg_of_arg_pos`: the same
  in terms of $`-z`, for every complex order (for an integer order see
  {name}`Complex.besselJ_int_neg` in Mathlib and {name}`Complex.besselI_int_neg` in
  {module}`TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI`).
* {forward}`Complex.besselY_mul_exp_int_mul_pi_mul_I`: DLMF 10.11.2, off the integer orders;
  {forward}`Complex.besselY_intCast_mul_exp_int_mul_pi_mul_I`: DLMF 10.11.6, at an integer order.
* {forward}`Complex.besselY_neg_of_arg_nonpos`, {forward}`Complex.besselY_neg_of_arg_pos`: the same
  in terms of $`-z`, for every complex order.
* {forward}`Complex.sin_mul_hankelH1_mul_exp_int_mul_pi_mul_I`,
  {forward}`Complex.sin_mul_hankelH2_mul_exp_int_mul_pi_mul_I`: DLMF 10.11.3 and 10.11.4, for every
  order; {forward}`Complex.hankelH1_intCast_mul_exp_int_mul_pi_mul_I`,
  {forward}`Complex.hankelH2_intCast_mul_exp_int_mul_pi_mul_I`: DLMF 10.11.7 and 10.11.8, at an
  integer order.
* {forward}`Complex.hankelH1_neg_of_arg_nonpos`, {forward}`Complex.hankelH2_neg_of_arg_pos`: DLMF
  10.11.5; {forward}`Complex.hankelH2_neg_of_arg_nonpos`,
  {forward}`Complex.hankelH1_neg_of_arg_pos`: the other Hankel function at $`-z`.
* {forward}`Complex.besselJ_conj`, {forward}`Complex.besselY_conj`, {forward}`Complex.besselI_conj`:
  conjugation of the order and the argument together, off the negative real axis;
  {forward}`Complex.besselJ_ofReal_conj`, {forward}`Complex.besselY_ofReal_conj`,
  {forward}`Complex.besselI_ofReal_conj` for a real order (DLMF 10.11.9, 10.34.7).
* {forward}`Complex.besselJ_intCast_conj`, {forward}`Complex.besselI_intCast_conj`: for an integer
  order, at every argument.
* {forward}`Complex.hankelH1_conj`, {forward}`Complex.hankelH2_conj`: conjugation exchanges
  $`H^{(1)}` and $`H^{(2)}`, off the negative real axis (DLMF 10.11.9).

## References

* _NIST Digital Library of Mathematical Functions_, 10.11.1–10.11.9, 10.34.1 and 10.34.7,
  {url}`https://dlmf.nist.gov/10.11`, {url}`https://dlmf.nist.gov/10.34`.
* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974, Ch. 2, (9.10),
  p. 57, Ch. 7, (4.13)–(4.14), p. 239, Ex. 5.3, p. 244, and Ex. 8.2, p. 253.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.22), p. 232, and (9.27), p. 233.
-/

public section

open scoped Real ComplexConjugate

namespace Complex

/-! ### Rotation of the argument by a multiple of $`\pi` -/

/-- The power $`(z e^{m\pi i} / 2)^{\nu}` is $`e^{m\nu\pi i} (z / 2)^{\nu}` when $`z e^{m\pi i}` has
the principal argument $`\arg z + m\pi`. -/
private theorem mul_exp_int_mul_pi_mul_I_div_two_cpow (ν : ℂ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    (z * exp (m * π * I) / 2) ^ ν = exp (m * ν * π * I) * (z / 2) ^ ν := by
  have harg : arg (z / 2 * exp ((m * π : ℝ) * I)) = arg (z / 2) + m * π := by
    rw [div_mul_eq_mul_div, arg_div_ofNat, arg_div_ofNat]
    push_cast
    exact h
  have hpow := TauCeti.mul_exp_mul_I_cpow_of_arg_eq harg ν
  push_cast at hpow
  rw [mul_div_right_comm, hpow]
  congr 2
  ring

/-- The square $`(z e^{m\pi i} / 2)^2` is $`(z / 2)^2`. -/
private theorem mul_exp_int_mul_pi_mul_I_div_two_sq (z : ℂ) (m : ℤ) :
    (z * exp (m * π * I) / 2) ^ 2 = (z / 2) ^ 2 := by
  rw [div_pow, mul_pow, ← exp_natCast_mul, show ((2 : ℕ) : ℂ) * (m * π * I) = m * (2 * π * I) by
    push_cast; ring, exp_int_mul_two_pi_mul_I, mul_one, div_pow]

/-- *DLMF 10.11.1*: $`J_{\nu}(z e^{m\pi i}) = e^{m\nu\pi i} J_{\nu}(z)` for an integer {lean}`m`,
whenever $`z e^{m\pi i}` has the principal argument $`\arg z + m\pi`. -/
theorem besselJ_mul_exp_int_mul_pi_mul_I (ν : ℂ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselJ ν (z * exp (m * π * I)) = exp (m * ν * π * I) * besselJ ν z := by
  rw [besselJ_def]
  -- Unfold the applications of the function in `besselJ_def`.
  simp only
  rw [mul_exp_int_mul_pi_mul_I_div_two_sq, mul_exp_int_mul_pi_mul_I_div_two_cpow ν h, mul_assoc]

/-- *DLMF 10.34.1*: $`I_{\nu}(z e^{m\pi i}) = e^{m\nu\pi i} I_{\nu}(z)` for an integer {lean}`m`,
whenever $`z e^{m\pi i}` has the principal argument $`\arg z + m\pi`. -/
theorem besselI_mul_exp_int_mul_pi_mul_I (ν : ℂ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselI ν (z * exp (m * π * I)) = exp (m * ν * π * I) * besselI ν z := by
  rw [besselI_def, besselI_def, mul_exp_int_mul_pi_mul_I_div_two_sq,
    mul_exp_int_mul_pi_mul_I_div_two_cpow ν h, mul_assoc]

/-- $`J_{\nu}(-z) = e^{\nu\pi i} J_{\nu}(z)` for {lean}`arg z ≤ 0` (DLMF 10.11.1 with $`m = 1`). For
$`z \ne 0`, $`-z` has the principal argument {lean}`arg z + π`. The formula also holds at $`z = 0`,
and on the positive real axis, where $`-z` is on the cut. -/
theorem besselJ_neg_of_arg_nonpos (ν : ℂ) {z : ℂ} (hz : arg z ≤ 0) :
    besselJ ν (-z) = exp (ν * π * I) * besselJ ν z := by
  simp only [besselJ_def, neg_div, neg_sq, mul_assoc,
    TauCeti.neg_cpow_of_arg_nonpos (z := z / 2) (by rwa [arg_div_ofNat])]

/-- $`J_{\nu}(-z) = e^{-\nu\pi i} J_{\nu}(z)` for {lean}`0 < arg z`, so that $`-z` has the principal
argument $`\arg z - \pi` (DLMF 10.11.1 with $`m = -1`). This includes the negative real axis. -/
theorem besselJ_neg_of_arg_pos (ν : ℂ) {z : ℂ} (hz : 0 < arg z) :
    besselJ ν (-z) = exp (-(ν * π * I)) * besselJ ν z := by
  simp only [besselJ_def, neg_div, neg_sq, mul_assoc,
    TauCeti.neg_cpow_of_arg_pos (z := z / 2) (by rwa [arg_div_ofNat])]

/-- $`I_{\nu}(-z) = e^{\nu\pi i} I_{\nu}(z)` for {lean}`arg z ≤ 0` (DLMF 10.34.1 with $`m = 1`). For
$`z \ne 0`, $`-z` has the principal argument {lean}`arg z + π`. The formula also holds at $`z = 0`,
and on the positive real axis, where $`-z` is on the cut. -/
theorem besselI_neg_of_arg_nonpos (ν : ℂ) {z : ℂ} (hz : arg z ≤ 0) :
    besselI ν (-z) = exp (ν * π * I) * besselI ν z := by
  simp only [besselI_def, neg_div, neg_sq, mul_assoc,
    TauCeti.neg_cpow_of_arg_nonpos (z := z / 2) (by rwa [arg_div_ofNat])]

/-- $`I_{\nu}(-z) = e^{-\nu\pi i} I_{\nu}(z)` for {lean}`0 < arg z`, so that $`-z` has the principal
argument $`\arg z - \pi` (DLMF 10.34.1 with $`m = -1`). This includes the negative real axis. -/
theorem besselI_neg_of_arg_pos (ν : ℂ) {z : ℂ} (hz : 0 < arg z) :
    besselI ν (-z) = exp (-(ν * π * I)) * besselI ν z := by
  simp only [besselI_def, neg_div, neg_sq, mul_assoc,
    TauCeti.neg_cpow_of_arg_pos (z := z / 2) (by rwa [arg_div_ofNat])]

/-! ### Rotation of $`Y_{\nu}` and of the Hankel functions -/

/-- $`Y_{\nu}(-z) = e^{-\nu\pi i} Y_{\nu}(z) + 2i \cos(\nu\pi) J_{\nu}(z)` for $`z \ne 0` with
{lean}`arg z ≤ 0` (DLMF 10.11.2 with $`m = 1`), for every complex order. This includes the positive
real axis, where $`-z` is on the cut. -/
theorem besselY_neg_of_arg_nonpos (ν : ℂ) {z : ℂ} (hz₀ : z ≠ 0) (hz : arg z ≤ 0) :
    besselY ν (-z) = exp (-(ν * π * I)) * besselY ν z + 2 * I * cos (ν * π) * besselJ ν z := by
  -- Both sides are continuous in `ν`, so it suffices to check the identity off the integers.
  have hJ : Continuous fun ν : ℂ => besselJ ν z := (differentiable_besselJ_left hz₀).continuous
  have hY : Continuous fun ν : ℂ => besselY ν z := (differentiable_besselY_left hz₀).continuous
  have hY' : Continuous fun ν : ℂ => besselY ν (-z) :=
    (differentiable_besselY_left (neg_ne_zero.mpr hz₀)).continuous
  have hg : Continuous fun ν : ℂ =>
      exp (-(ν * π * I)) * besselY ν z + 2 * I * cos (ν * π) * besselJ ν z := by
    fun_prop
  refine congrFun (eq_of_forall_ne_intCast hY' hg fun ν hν => ?_) ν
  have hν' : ν ∈ integerComplement := mem_integerComplement_of_forall_ne_intCast hν
  have hs : sin (ν * π) ≠ 0 := mul_comm (π : ℂ) ν ▸ sin_pi_mul_ne_zero hν'
  simp only [besselY_eq_div_sin hν', besselJ_neg_of_arg_nonpos _ hz]
  simp only [← neg_mul, exp_mul_I]
  simp only [neg_mul, cos_neg, sin_neg]
  field_simp
  ring

/-- $`Y_{\nu}(-z) = e^{\nu\pi i} Y_{\nu}(z) - 2i \cos(\nu\pi) J_{\nu}(z)` for {lean}`0 < arg z`
(DLMF 10.11.2 with $`m = -1`), for every complex order. This includes the negative real axis. -/
theorem besselY_neg_of_arg_pos (ν : ℂ) {z : ℂ} (hz : 0 < arg z) :
    besselY ν (-z) = exp (ν * π * I) * besselY ν z - 2 * I * cos (ν * π) * besselJ ν z := by
  have hz₀ : z ≠ 0 := ne_of_apply_ne arg (by simpa using hz.ne')
  -- Both sides are continuous in `ν`, so it suffices to check the identity off the integers.
  have hJ : Continuous fun ν : ℂ => besselJ ν z := (differentiable_besselJ_left hz₀).continuous
  have hY : Continuous fun ν : ℂ => besselY ν z := (differentiable_besselY_left hz₀).continuous
  have hY' : Continuous fun ν : ℂ => besselY ν (-z) :=
    (differentiable_besselY_left (neg_ne_zero.mpr hz₀)).continuous
  have hg : Continuous fun ν : ℂ =>
      exp (ν * π * I) * besselY ν z - 2 * I * cos (ν * π) * besselJ ν z := by
    fun_prop
  refine congrFun (eq_of_forall_ne_intCast hY' hg fun ν hν => ?_) ν
  have hν' : ν ∈ integerComplement := mem_integerComplement_of_forall_ne_intCast hν
  have hs : sin (ν * π) ≠ 0 := mul_comm (π : ℂ) ν ▸ sin_pi_mul_ne_zero hν'
  simp only [besselY_eq_div_sin hν', besselJ_neg_of_arg_pos _ hz]
  simp only [← neg_mul, exp_mul_I]
  simp only [neg_mul, neg_neg, cos_neg, sin_neg]
  field_simp
  ring

/-- *DLMF 10.11.2*: off the integer orders,
$`Y_{\nu}(z e^{m\pi i}) = e^{-m\nu\pi i} Y_{\nu}(z) + 2i \sin(m\nu\pi) \cot(\nu\pi) J_{\nu}(z)` for
an integer {lean}`m`, whenever $`z e^{m\pi i}` has the principal argument $`\arg z + m\pi`. At an
integer order see {forward}`Complex.besselY_intCast_mul_exp_int_mul_pi_mul_I`. -/
theorem besselY_mul_exp_int_mul_pi_mul_I {ν : ℂ} (hν : ν ∈ integerComplement) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselY ν (z * exp (m * π * I)) = exp (-(m * ν * π * I)) * besselY ν z +
      2 * I * sin (m * ν * π) * cot (ν * π) * besselJ ν z := by
  have hs : sin (ν * π) ≠ 0 := mul_comm (π : ℂ) ν ▸ sin_pi_mul_ne_zero hν
  rw [besselY_eq_div_sin hν, besselY_eq_div_sin hν, besselJ_mul_exp_int_mul_pi_mul_I ν h,
    besselJ_mul_exp_int_mul_pi_mul_I (-ν) h, cot_eq_cos_div_sin]
  simp only [← neg_mul, exp_mul_I]
  simp only [neg_mul, mul_neg, cos_neg, sin_neg]
  field_simp
  ring

/-- *DLMF 10.11.6*: at an integer order {lean}`n`,
$`Y_n(z e^{m\pi i}) = (-1)^{mn} (Y_n(z) + 2im J_n(z))` for an integer {lean}`m`, whenever
$`z e^{m\pi i}` has the principal argument $`\arg z + m\pi`. -/
theorem besselY_intCast_mul_exp_int_mul_pi_mul_I (n : ℤ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselY n (z * exp (m * π * I)) =
      (-1) ^ (m * n) * (besselY n z + 2 * I * m * besselJ n z) := by
  rcases TauCeti.eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I h with
    rfl | ⟨rfl, hz₀, hz, hneg⟩ | ⟨rfl, hz, hneg⟩
  · simp
  · rw [hneg, besselY_neg_of_arg_nonpos _ hz₀ hz, exp_neg_intCast_mul_pi_mul_I,
      cos_int_mul_pi]
    simp only [one_mul, Int.cast_one]
    ring
  · rw [hneg, besselY_neg_of_arg_pos _ hz, exp_intCast_mul_pi_mul_I, cos_int_mul_pi, zpow_mul,
      zpow_neg_one, inv_neg_one]
    push_cast
    ring

/-- $`2 \cos x = e^{xi} + e^{-xi}`, with the negation outside the product $`x i`. -/
private theorem two_cos_eq_exp_add_exp_neg (x : ℂ) :
    2 * cos x = exp (x * I) + exp (-(x * I)) := by
  rw [two_cos, neg_mul]

/-- *DLMF 10.11.5*: $`H^{(1)}_{\nu}(-z) = -e^{-\nu\pi i} H^{(2)}_{\nu}(z)` for $`z \ne 0` with
{lean}`arg z ≤ 0`, so that $`-z` is $`z e^{\pi i}` with the principal argument {lean}`arg z + π`,
for every complex order. -/
theorem hankelH1_neg_of_arg_nonpos (ν : ℂ) {z : ℂ} (hz₀ : z ≠ 0) (hz : arg z ≤ 0) :
    hankelH1 ν (-z) = -exp (-(ν * π * I)) * hankelH2 ν z := by
  rw [hankelH1_def, hankelH2_def, besselJ_neg_of_arg_nonpos ν hz,
    besselY_neg_of_arg_nonpos ν hz₀ hz]
  linear_combination (2 * cos (ν * π) * besselJ ν z) * I_sq -
    besselJ ν z * two_cos_eq_exp_add_exp_neg (ν * π)

/-- $`H^{(2)}_{\nu}(-z) = e^{\nu\pi i} H^{(1)}_{\nu}(z) + 2 \cos(\nu\pi) H^{(2)}_{\nu}(z)` for
$`z \ne 0` with {lean}`arg z ≤ 0` (DLMF 10.11.4 with $`m = 1`), for every complex order. -/
theorem hankelH2_neg_of_arg_nonpos (ν : ℂ) {z : ℂ} (hz₀ : z ≠ 0) (hz : arg z ≤ 0) :
    hankelH2 ν (-z) = exp (ν * π * I) * hankelH1 ν z + 2 * cos (ν * π) * hankelH2 ν z := by
  rw [hankelH1_def, hankelH2_def, hankelH2_def, besselJ_neg_of_arg_nonpos ν hz,
    besselY_neg_of_arg_nonpos ν hz₀ hz]
  linear_combination (-2 * cos (ν * π) * besselJ ν z) * I_sq +
    I * besselY ν z * two_cos_eq_exp_add_exp_neg (ν * π)

/-- $`H^{(1)}_{\nu}(-z) = e^{-\nu\pi i} H^{(2)}_{\nu}(z) + 2 \cos(\nu\pi) H^{(1)}_{\nu}(z)` for
{lean}`0 < arg z` (DLMF 10.11.3 with $`m = -1`), for every complex order. -/
theorem hankelH1_neg_of_arg_pos (ν : ℂ) {z : ℂ} (hz : 0 < arg z) :
    hankelH1 ν (-z) = exp (-(ν * π * I)) * hankelH2 ν z + 2 * cos (ν * π) * hankelH1 ν z := by
  rw [hankelH1_def, hankelH1_def, hankelH2_def, besselJ_neg_of_arg_pos ν hz,
    besselY_neg_of_arg_pos ν hz]
  linear_combination (-2 * cos (ν * π) * besselJ ν z) * I_sq -
    I * besselY ν z * two_cos_eq_exp_add_exp_neg (ν * π)

/-- *DLMF 10.11.5*: $`H^{(2)}_{\nu}(-z) = -e^{\nu\pi i} H^{(1)}_{\nu}(z)` for {lean}`0 < arg z`, so
that $`-z` is $`z e^{-\pi i}` with the principal argument $`\arg z - \pi`, for every complex order.
-/
theorem hankelH2_neg_of_arg_pos (ν : ℂ) {z : ℂ} (hz : 0 < arg z) :
    hankelH2 ν (-z) = -exp (ν * π * I) * hankelH1 ν z := by
  rw [hankelH1_def, hankelH2_def, besselJ_neg_of_arg_pos ν hz, besselY_neg_of_arg_pos ν hz]
  linear_combination (2 * cos (ν * π) * besselJ ν z) * I_sq -
    besselJ ν z * two_cos_eq_exp_add_exp_neg (ν * π)

/-- *DLMF 10.11.3*:
$`\sin(\nu\pi) H^{(1)}_{\nu}(z e^{m\pi i}) = -\sin((m - 1)\nu\pi) H^{(1)}_{\nu}(z) - e^{-\nu\pi i} \sin(m\nu\pi) H^{(2)}_{\nu}(z)`
for an integer {lean}`m`, whenever $`z e^{m\pi i}` has the principal argument $`\arg z + m\pi`, for
every complex order. -/
theorem sin_mul_hankelH1_mul_exp_int_mul_pi_mul_I (ν : ℂ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    sin (ν * π) * hankelH1 ν (z * exp (m * π * I)) =
      -sin ((m - 1) * ν * π) * hankelH1 ν z -
        exp (-(ν * π * I)) * sin (m * ν * π) * hankelH2 ν z := by
  rcases TauCeti.eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I h with
    rfl | ⟨rfl, hz₀, hz, hneg⟩ | ⟨rfl, hz, hneg⟩
  · simp
  · rw [hneg, hankelH1_neg_of_arg_nonpos ν hz₀ hz]
    simp only [Int.cast_one, one_mul, neg_mul, sub_self, zero_mul, sin_zero]
    ring
  · rw [hneg, hankelH1_neg_of_arg_pos ν hz]
    simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, one_mul, neg_mul, sub_mul, sin_sub,
      sin_neg, cos_neg]
    ring

/-- *DLMF 10.11.4*:
$`\sin(\nu\pi) H^{(2)}_{\nu}(z e^{m\pi i}) = e^{\nu\pi i} \sin(m\nu\pi) H^{(1)}_{\nu}(z) + \sin((m + 1)\nu\pi) H^{(2)}_{\nu}(z)`
for an integer {lean}`m`, whenever $`z e^{m\pi i}` has the principal argument $`\arg z + m\pi`, for
every complex order. -/
theorem sin_mul_hankelH2_mul_exp_int_mul_pi_mul_I (ν : ℂ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    sin (ν * π) * hankelH2 ν (z * exp (m * π * I)) =
      exp (ν * π * I) * sin (m * ν * π) * hankelH1 ν z +
        sin ((m + 1) * ν * π) * hankelH2 ν z := by
  rcases TauCeti.eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I h with
    rfl | ⟨rfl, hz₀, hz, hneg⟩ | ⟨rfl, hz, hneg⟩
  · simp
  · rw [hneg, hankelH2_neg_of_arg_nonpos ν hz₀ hz]
    simp only [Int.cast_one, one_mul, add_mul, sin_add]
    ring
  · rw [hneg, hankelH2_neg_of_arg_pos ν hz]
    simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, one_mul, neg_mul, add_mul, sin_add,
      sin_neg, cos_neg]
    ring

/-- *DLMF 10.11.1 at an integer order*: $`J_n(z e^{m\pi i}) = (-1)^{mn} J_n(z)` for integers
{lean}`n` and {lean}`m`. Since $`J_n` is entire and $`z e^{m\pi i} = \pm z`, this holds for every
{lean}`z`, with no condition on the argument of $`z e^{m\pi i}`. -/
theorem besselJ_intCast_mul_exp_int_mul_pi_mul_I (n : ℤ) (z : ℂ) (m : ℤ) :
    besselJ n (z * exp (m * π * I)) = (-1) ^ (m * n) * besselJ n z := by
  rw [exp_intCast_mul_pi_mul_I, zpow_mul]
  rcases Int.even_or_odd m with hm | hm
  · simp [hm.neg_one_zpow]
  · simp [hm.neg_one_zpow, besselJ_int_neg]

/-- *DLMF 10.11.7*: at an integer order {lean}`n`,
$`H^{(1)}_n(z e^{m\pi i}) = (-1)^{mn-1} ((m - 1) H^{(1)}_n(z) + m H^{(2)}_n(z))` for an integer
{lean}`m`, whenever $`z e^{m\pi i}` has the principal argument $`\arg z + m\pi`. -/
theorem hankelH1_intCast_mul_exp_int_mul_pi_mul_I (n : ℤ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    hankelH1 n (z * exp (m * π * I)) =
      (-1) ^ (m * n - 1) * ((m - 1) * hankelH1 n z + m * hankelH2 n z) := by
  rw [hankelH1_def, hankelH1_def, hankelH2_def, besselJ_intCast_mul_exp_int_mul_pi_mul_I n z m,
    besselY_intCast_mul_exp_int_mul_pi_mul_I n h, zpow_sub₀ (by norm_num), zpow_one]
  linear_combination (2 * m * besselJ n z * (-1) ^ (m * n)) * I_sq

/-- *DLMF 10.11.8*: at an integer order {lean}`n`,
$`H^{(2)}_n(z e^{m\pi i}) = (-1)^{mn} (m H^{(1)}_n(z) + (m + 1) H^{(2)}_n(z))` for an integer
{lean}`m`, whenever $`z e^{m\pi i}` has the principal argument $`\arg z + m\pi`. -/
theorem hankelH2_intCast_mul_exp_int_mul_pi_mul_I (n : ℤ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    hankelH2 n (z * exp (m * π * I)) =
      (-1) ^ (m * n) * (m * hankelH1 n z + (m + 1) * hankelH2 n z) := by
  rw [hankelH2_def, hankelH1_def, hankelH2_def, besselJ_intCast_mul_exp_int_mul_pi_mul_I n z m,
    besselY_intCast_mul_exp_int_mul_pi_mul_I n h]
  linear_combination (-2 * m * besselJ n z * (-1) ^ (m * n)) * I_sq

/-! ### Conjugation -/

/-- The power $`(z / 2)^{\nu}` commutes with conjugation of {lean}`z` and {lean}`ν` together, off
the negative real axis. -/
private theorem conj_div_two_cpow_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    (conj z / 2) ^ conj ν = conj ((z / 2) ^ ν) := by
  have h := conj_cpow (z / 2) (conj ν) (by rwa [arg_div_ofNat])
  rwa [map_div₀, map_ofNat, conj_conj] at h

/-- $`J` at the conjugate order and the conjugate argument is the conjugate of $`J`, off the
negative real axis:
$`J_{\operatorname{conj} \nu}(\operatorname{conj} z) = \operatorname{conj} J_{\nu}(z)`. -/
theorem besselJ_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    besselJ (conj ν) (conj z) = conj (besselJ ν z) := by
  have hF := regularizedHGFun_zero_singleton_conj (ν + 1) (-(z / 2) ^ 2)
  simp only [map_add, map_one, map_neg, map_pow, map_div₀, map_ofNat] at hF
  rw [besselJ_def]
  simp only [map_mul, conj_div_two_cpow_conj ν hz, hF]

/-- {name}`I` at the conjugate order and the conjugate argument is the conjugate of {name}`I`, off
the negative real axis:
$`I_{\operatorname{conj} \nu}(\operatorname{conj} z) = \operatorname{conj} I_{\nu}(z)`. -/
theorem besselI_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    besselI (conj ν) (conj z) = conj (besselI ν z) := by
  have hF := regularizedHGFun_zero_singleton_conj (ν + 1) ((z / 2) ^ 2)
  simp only [map_add, map_one, map_pow, map_div₀, map_ofNat] at hF
  simp only [besselI_def, map_mul, conj_div_two_cpow_conj ν hz, hF]

/-- $`Y` at the conjugate order and the conjugate argument is the conjugate of $`Y`, off the
negative real axis:
$`Y_{\operatorname{conj} \nu}(\operatorname{conj} z) = \operatorname{conj} Y_{\nu}(z)`. -/
theorem besselY_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    besselY (conj ν) (conj z) = conj (besselY ν z) := by
  by_cases hν : ∃ n : ℤ, (n : ℂ) = ν
  · -- At an integer order, conjugate the derivatives of `J` in the order.
    obtain ⟨n, rfl⟩ := hν
    have hfun : (fun μ ↦ besselJ μ (conj z)) = conj ∘ (fun μ ↦ besselJ μ z) ∘ conj := by
      funext μ
      simpa using besselJ_conj (conj μ) hz
    rw [map_intCast, besselY_intCast, besselY_intCast, hfun, deriv_conj_conj]
    simp
  · have hν' : ν ∈ integerComplement := mem_integerComplement_iff.mpr hν
    have hν'' : conj ν ∈ integerComplement := mem_integerComplement_iff.mpr
      fun ⟨n, h⟩ ↦ hν ⟨n, by simpa using congrArg conj h⟩
    rw [besselY_eq_div_sin hν'', besselY_eq_div_sin hν', ← map_neg, besselJ_conj ν hz,
      besselJ_conj (-ν) hz]
    simp [← cos_conj, ← sin_conj]

/-- *DLMF 10.11.9 for $`J`*: for a real order {lean}`ν`,
$`J_{\nu}(\operatorname{conj} z) = \operatorname{conj} J_{\nu}(z)` off the negative real axis. -/
theorem besselJ_ofReal_conj (ν : ℝ) {z : ℂ} (hz : arg z ≠ π) :
    besselJ ν (conj z) = conj (besselJ ν z) := by
  simpa using besselJ_conj ν hz

/-- *DLMF 10.11.9 for $`Y`*: for a real order {lean}`ν`,
$`Y_{\nu}(\operatorname{conj} z) = \operatorname{conj} Y_{\nu}(z)` off the negative real axis. -/
theorem besselY_ofReal_conj (ν : ℝ) {z : ℂ} (hz : arg z ≠ π) :
    besselY ν (conj z) = conj (besselY ν z) := by
  simpa using besselY_conj ν hz

/-- *DLMF 10.34.7 for {name}`I`*: for a real order {lean}`ν`,
$`I_{\nu}(\operatorname{conj} z) = \operatorname{conj} I_{\nu}(z)` off the negative real axis. -/
theorem besselI_ofReal_conj (ν : ℝ) {z : ℂ} (hz : arg z ≠ π) :
    besselI ν (conj z) = conj (besselI ν z) := by
  simpa using besselI_conj ν hz

/-- For an integer order, $`J_n(\operatorname{conj} z) = \operatorname{conj} J_n(z)` at every
{lean}`z`. -/
theorem besselJ_intCast_conj (n : ℤ) (z : ℂ) : besselJ n (conj z) = conj (besselJ n z) := by
  wlog! hn : 0 ≤ n
  · have h := this (-n) z (by omega)
    rw [Int.cast_neg, besselJ_neg_int, besselJ_neg_int, map_mul, map_zpow₀, map_neg,
      map_one] at h
    exact mul_left_cancel₀ (zpow_ne_zero _ (by norm_num)) h
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hF := regularizedHGFun_zero_singleton_conj ((k : ℂ) + 1) (-(z / 2) ^ 2)
  simp only [map_add, map_one, map_neg, map_pow, map_div₀, map_ofNat, map_natCast] at hF
  rw [besselJ_def]
  simp only [Int.cast_natCast, cpow_natCast, map_mul, map_pow, map_div₀, map_ofNat, hF]

/-- For an integer order, $`I_n(\operatorname{conj} z) = \operatorname{conj} I_n(z)` at every
{lean}`z`. -/
theorem besselI_intCast_conj (n : ℤ) (z : ℂ) : besselI n (conj z) = conj (besselI n z) := by
  wlog! hn : 0 ≤ n
  · have h := this (-n) z (by omega)
    rwa [Int.cast_neg, besselI_neg_int, besselI_neg_int] at h
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hF := regularizedHGFun_zero_singleton_conj ((k : ℂ) + 1) ((z / 2) ^ 2)
  simp only [map_add, map_one, map_pow, map_div₀, map_ofNat, map_natCast] at hF
  simp only [besselI_def, Int.cast_natCast, cpow_natCast, map_mul, map_pow, map_div₀, map_ofNat,
    hF]

/-- $`H^{(1)}` at the conjugate order and the conjugate argument is the conjugate of $`H^{(2)}`, off
the negative real axis:
$`H^{(1)}_{\operatorname{conj} \nu}(\operatorname{conj} z) = \operatorname{conj} H^{(2)}_{\nu}(z)`
(DLMF 10.11.9). -/
theorem hankelH1_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    hankelH1 (conj ν) (conj z) = conj (hankelH2 ν z) := by
  rw [hankelH1_def, hankelH2_def, besselJ_conj ν hz, besselY_conj ν hz, map_sub, map_mul, conj_I]
  ring

/-- $`H^{(2)}` at the conjugate order and the conjugate argument is the conjugate of $`H^{(1)}`, off
the negative real axis:
$`H^{(2)}_{\operatorname{conj} \nu}(\operatorname{conj} z) = \operatorname{conj} H^{(1)}_{\nu}(z)`
(DLMF 10.11.9). -/
theorem hankelH2_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    hankelH2 (conj ν) (conj z) = conj (hankelH1 ν z) := by
  rw [hankelH2_def, hankelH1_def, besselJ_conj ν hz, besselY_conj ν hz, map_add, map_mul, conj_I]
  ring

end Complex
