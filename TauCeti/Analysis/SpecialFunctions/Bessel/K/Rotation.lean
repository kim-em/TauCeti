/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.IntegerCompl
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Bessel.Rotation
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import scripts.DocRoles

set_option doc.verso true

/-!
# $`K_{\nu}` across the cut: rotation of the argument and conjugation

Off the integers, $`K_{\nu} = \tfrac{1}{2}\pi (I_{-\nu} - I_{\nu}) / \sin \nu\pi`, and a rotation of
the argument by a multiple of $`\pi` multiplies $`I_{\pm\nu}` by $`e^{\pm m\nu\pi i}` (DLMF 10.34.1,
{name}`Complex.besselI_mul_exp_int_mul_pi_mul_I`). So $`K_{\nu}` picks up a multiple of $`I_{\nu}`:

$`K_{\nu}(z e^{m\pi i}) = e^{-m\nu\pi i} K_{\nu}(z) - \pi i \sin(m\nu\pi) \csc(\nu\pi) I_{\nu}(z)`
(DLMF 10.34.2),

for an integer $`m` and every $`z` for which $`z e^{m\pi i}` has the principal argument
$`\arg z + m\pi`. In terms of $`-z`, which is the only nontrivial case for principal values, this is
$`K_{\nu}(-z) = e^{\mp\nu\pi i} K_{\nu}(z) \mp \pi i I_{\nu}(z)`, with the upper signs for
$`\arg z \le 0` and the lower signs for $`0 < \arg z`. Both sides of this form are entire in $`\nu`,
so it holds at the integer orders too, by continuity in the order; at an integer order $`n` it gives

$`K_n(z e^{m\pi i}) = (-1)^{mn} K_n(z) + (-1)^{n(m-1)-1} m\pi i I_n(z)`          (DLMF 10.34.5).

Conjugation: $`K` at the conjugate order and the conjugate argument is the conjugate of $`K`, off
the negative real axis; for a real order this is
$`K_{\nu}(\operatorname{conj} z) = \operatorname{conj} K_{\nu}(z)` (DLMF 10.34.7). It follows from
the same property of $`I_{\nu}` ({name}`Complex.besselI_conj`) off the integers, and by continuity
in the order at the integers.

## Main results

* {forward}`Complex.besselK_neg_of_arg_nonpos`, {forward}`Complex.besselK_neg_of_arg_pos`:
  $`K_{\nu}(-z)`, for every complex order.
* {forward}`Complex.besselK_mul_exp_int_mul_pi_mul_I`: DLMF 10.34.2, off the integer orders;
  {forward}`Complex.besselK_intCast_mul_exp_int_mul_pi_mul_I`: DLMF 10.34.5, at an integer order.
* {forward}`Complex.besselK_conj`, {forward}`Complex.besselK_ofReal_conj`: conjugation, off the
  negative real axis (DLMF 10.34.7).

## References

* _NIST Digital Library of Mathematical Functions_, 10.34.2, 10.34.5 and 10.34.7,
  {url}`https://dlmf.nist.gov/10.34`.
* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974, Ch. 7, Ex. 8.2,
  p. 253.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.32), p. 233.
-/

public section

open scoped Real ComplexConjugate

namespace Complex

/-! ### Rotation of the argument by a multiple of $`\pi` -/

/-- $`K_{\nu}(-z) = e^{-\nu\pi i} K_{\nu}(z) - \pi i I_{\nu}(z)` for $`z \ne 0` with
{lean}`arg z ≤ 0` (DLMF 10.34.2 with $`m = 1`), for every complex order. This includes the positive
real axis, where $`-z` is on the cut. -/
theorem besselK_neg_of_arg_nonpos (ν : ℂ) {z : ℂ} (hz₀ : z ≠ 0) (hz : arg z ≤ 0) :
    besselK ν (-z) = exp (-(ν * π * I)) * besselK ν z - π * I * besselI ν z := by
  -- Both sides are continuous in `ν`, so it suffices to check the identity off the integers.
  have hI : Continuous fun ν : ℂ => besselI ν z := (differentiable_besselI_left hz₀).continuous
  have hK : Continuous fun ν : ℂ => besselK ν z := (differentiable_besselK_left z).continuous
  have hK' : Continuous fun ν : ℂ => besselK ν (-z) :=
    (differentiable_besselK_left (-z)).continuous
  have hg : Continuous fun ν : ℂ => exp (-(ν * π * I)) * besselK ν z - π * I * besselI ν z := by
    fun_prop
  refine congrFun (eq_of_forall_ne_intCast hK' hg fun ν hν => ?_) ν
  have hs : sin (π * ν) ≠ 0 :=
    sin_pi_mul_ne_zero (mem_integerComplement_of_forall_ne_intCast hν)
  simp only [besselK_eq_div_sin hν, besselI_neg_of_arg_nonpos _ hz]
  simp only [← neg_mul, exp_mul_I]
  simp only [neg_mul, cos_neg, sin_neg]
  field_simp
  ring

/-- $`K_{\nu}(-z) = e^{\nu\pi i} K_{\nu}(z) + \pi i I_{\nu}(z)` for {lean}`0 < arg z` (DLMF 10.34.2
with $`m = -1`), for every complex order. This includes the negative real axis. -/
theorem besselK_neg_of_arg_pos (ν : ℂ) {z : ℂ} (hz : 0 < arg z) :
    besselK ν (-z) = exp (ν * π * I) * besselK ν z + π * I * besselI ν z := by
  have hz₀ : z ≠ 0 := ne_of_apply_ne arg (by simpa using hz.ne')
  -- Both sides are continuous in `ν`, so it suffices to check the identity off the integers.
  have hI : Continuous fun ν : ℂ => besselI ν z := (differentiable_besselI_left hz₀).continuous
  have hK : Continuous fun ν : ℂ => besselK ν z := (differentiable_besselK_left z).continuous
  have hK' : Continuous fun ν : ℂ => besselK ν (-z) :=
    (differentiable_besselK_left (-z)).continuous
  have hg : Continuous fun ν : ℂ => exp (ν * π * I) * besselK ν z + π * I * besselI ν z := by
    fun_prop
  refine congrFun (eq_of_forall_ne_intCast hK' hg fun ν hν => ?_) ν
  have hs : sin (π * ν) ≠ 0 :=
    sin_pi_mul_ne_zero (mem_integerComplement_of_forall_ne_intCast hν)
  simp only [besselK_eq_div_sin hν, besselI_neg_of_arg_pos _ hz]
  simp only [← neg_mul, exp_mul_I]
  simp only [neg_mul, neg_neg, cos_neg, sin_neg]
  field_simp
  ring

/-- *DLMF 10.34.2*: off the integer orders,
$`K_{\nu}(z e^{m\pi i}) = e^{-m\nu\pi i} K_{\nu}(z) - \pi i \sin(m\nu\pi) \csc(\nu\pi) I_{\nu}(z)`
for an integer {lean}`m`, whenever $`z e^{m\pi i}` has the principal argument $`\arg z + m\pi`. At
an integer order see {forward}`Complex.besselK_intCast_mul_exp_int_mul_pi_mul_I`. -/
theorem besselK_mul_exp_int_mul_pi_mul_I {ν : ℂ} (hν : ν ∈ integerComplement) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselK ν (z * exp (m * π * I)) = exp (-(m * ν * π * I)) * besselK ν z -
      π * I * sin (m * ν * π) / sin (ν * π) * besselI ν z := by
  have hν' := integerComplement.ne_intCast hν
  rw [besselK_eq_div_sin hν', besselK_eq_div_sin hν', besselI_mul_exp_int_mul_pi_mul_I ν h,
    besselI_mul_exp_int_mul_pi_mul_I (-ν) h]
  simp only [← neg_mul, exp_mul_I]
  simp only [neg_mul, mul_neg, cos_neg, sin_neg]
  field_simp
  ring

/-- *DLMF 10.34.5*: at an integer order {lean}`n`,
$`K_n(z e^{m\pi i}) = (-1)^{mn} K_n(z) + (-1)^{n(m-1)-1} m\pi i I_n(z)` for an integer {lean}`m`,
whenever $`z e^{m\pi i}` has the principal argument $`\arg z + m\pi`. -/
theorem besselK_intCast_mul_exp_int_mul_pi_mul_I (n : ℤ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselK n (z * exp (m * π * I)) =
      (-1) ^ (m * n) * besselK n z + (-1) ^ (n * (m - 1) - 1) * m * π * I * besselI n z := by
  rcases TauCeti.eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I h with
    rfl | ⟨rfl, hz₀, hz, hneg⟩ | ⟨rfl, hz, hneg⟩
  · simp
  · rw [hneg, besselK_neg_of_arg_nonpos _ hz₀ hz, exp_neg_intCast_mul_pi_mul_I,
      show n * ((1 : ℤ) - 1) - 1 = -1 by ring, zpow_neg_one, inv_neg_one]
    simp only [one_mul, Int.cast_one]
    ring
  · rw [hneg, besselK_neg_of_arg_pos _ hz, exp_intCast_mul_pi_mul_I,
      Odd.neg_one_zpow (n := n * ((-1 : ℤ) - 1) - 1) ⟨-n - 1, by ring⟩, zpow_mul, zpow_neg_one,
      inv_neg_one]
    push_cast
    ring

/-! ### Conjugation -/

/-- $`K` at the conjugate order and the conjugate argument is the conjugate of $`K`, off the
negative real axis:
$`K_{\operatorname{conj} \nu}(\operatorname{conj} z) = \operatorname{conj} K_{\nu}(z)`. -/
theorem besselK_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    besselK (conj ν) (conj z) = conj (besselK ν z) := by
  -- Both sides are continuous in `ν`, so it suffices to check the identity off the integers.
  have hf : Continuous fun ν : ℂ => besselK (conj ν) (conj z) :=
    (differentiable_besselK_left (conj z)).continuous.comp continuous_conj
  have hg : Continuous fun ν : ℂ => conj (besselK ν z) :=
    continuous_conj.comp (differentiable_besselK_left z).continuous
  refine congrFun (eq_of_forall_ne_intCast hf hg fun ν hν => ?_) ν
  have hν' : ∀ n : ℤ, conj ν ≠ n := fun n hn => hν n (by simpa using congrArg conj hn)
  rw [besselK_eq_div_sin hν', besselK_eq_div_sin hν, ← map_neg, besselI_conj ν hz,
    besselI_conj (-ν) hz]
  simp only [map_div₀, map_mul, map_sub, conj_ofReal, map_ofNat, ← sin_conj]

/-- *DLMF 10.34.7 for $`K`*: for a real order {lean}`ν`,
$`K_{\nu}(\operatorname{conj} z) = \operatorname{conj} K_{\nu}(z)` off the negative real axis. -/
theorem besselK_ofReal_conj (ν : ℝ) {z : ℂ} (hz : arg z ≠ π) :
    besselK ν (conj z) = conj (besselK ν z) := by
  simpa using besselK_conj ν hz

end Complex
