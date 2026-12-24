/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Pow
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import scripts.DocRoles

set_option doc.verso true

/-!
# Elementary Jacobi functions

At the parameters $`(\alpha, \beta) = (-1/2, -1/2)`, $`(1/2, -1/2)` and $`(1/2, 1/2)` the Jacobi
function $`\varphi_\lambda^{(\alpha,\beta)}(t)` is elementary:

* $`\varphi_\lambda^{(-1/2,-1/2)}(t) = \cos \lambda t`, the spherical function of the real line;
* $`\varphi_\lambda^{(1/2,-1/2)}(t) = \sin \lambda t / (\lambda \sinh t)`, the spherical function of
  real hyperbolic $`3`-space;
* $`\varphi_\lambda^{(1/2,1/2)}(t) = 2 \sin \lambda t / (\lambda \sinh 2t)`.

The definition {name}`Complex.jacobiFunction` evaluates the Gauss function through Pfaff's
transformation, which here reads
$`\varphi_\lambda(t) = (\cosh^2 t)^{-a} \Gamma(\alpha + 1) \mathbf{F}(a, \alpha + 1 - b; \alpha + 1; \tanh^2 t)`
with $`a = (\rho + i\lambda)/2`, $`b = (\rho - i\lambda)/2`. At these parameters the Gauss function
is one of $`\mathbf{F}(a', a' + 1/2; c; \tanh^2 t)` with $`c = 1/2` or $`3/2` (after exchanging the
upper parameters in the last case), given in terms of $`(1 \pm \tanh t)^{\ldots}` by DLMF 15.4.7 and
15.4.9 on the unit disc
({name}`Complex.Gamma_one_half_mul_regularizedGaussHGFun_add_one_half_one_half_sq`,
{name}`Complex.Gamma_one_half_mul_mul_regularizedGaussHGFun_add_one_half_three_halves_sq`), and
$`(1 \pm \tanh t)^q = (\cosh t)^{-q} e^{\pm qt}` ({name}`Complex.one_add_ofReal_tanh_cpow`,
{name}`Complex.one_sub_ofReal_tanh_cpow`).

The two sine formulas are also stated multiplied out
($`\lambda \sinh t \, \varphi_\lambda(t) = \sin \lambda t` and
$`\lambda \sinh 2t \, \varphi_\lambda(t) = 2 \sin \lambda t`), which hold for every complex
$`\lambda` and real $`t`.

## Main results

* {forward}`Complex.jacobiFunction_cos`: $`\varphi_\lambda^{(-1/2,-1/2)}(t) = \cos \lambda t`.
* {forward}`Complex.mul_sinh_mul_jacobiFunction_one_half_neg_one_half`,
  {forward}`Complex.jacobiFunction_sin`:
  $`\varphi_\lambda^{(1/2,-1/2)}(t) = \sin \lambda t / (\lambda \sinh t)`.
* {forward}`Complex.mul_sinh_two_mul_mul_jacobiFunction_one_half_one_half`,
  {forward}`Complex.jacobiFunction_one_half_one_half`:
  $`\varphi_\lambda^{(1/2,1/2)}(t) = 2 \sin \lambda t / (\lambda \sinh 2t)`.

## References

* DLMF, _NIST Digital Library of Mathematical Functions_, 15.4.7, 15.4.9, 15.8.1 and 15.9.11.
* A. Wawrzyńczyk, _Group Representations and Special Functions_, §11.3, (11.3.1).
-/

public section

namespace Complex

/-- *The Fourier case*: $`\varphi_\lambda^{(-1/2,-1/2)}(t) = \cos \lambda t`, the spherical function
of the real line, for every complex $`\lambda` and real {lean}`t`. -/
theorem jacobiFunction_cos (lam : ℂ) (t : ℝ) :
    jacobiFunction (-1 / 2) (-1 / 2) lam t = cos (lam * t) := by
  have ha : ((-1 / 2 : ℂ) + -1 / 2 + 1 + I * lam) / 2 = I * lam / 2 := by ring
  have hb : (-1 / 2 : ℂ) + 1 - ((-1 / 2 : ℂ) + -1 / 2 + 1 - I * lam) / 2 =
      I * lam / 2 + 1 / 2 := by ring
  have hc : (-1 / 2 : ℂ) + 1 = 1 / 2 := by norm_num
  rw [jacobiFunction_eq_exp_mul_regularizedGaussHGFun_tanh_sq, ha, hb, hc,
    Gamma_one_half_mul_regularizedGaussHGFun_add_one_half_one_half_sq _
      (norm_ofReal_tanh_lt_one t),
    one_add_ofReal_tanh_cpow, one_sub_ofReal_tanh_cpow, cos, add_comm]
  simp only [mul_div_assoc', mul_add, ← mul_assoc, ← exp_add]
  congr 3 <;> ring

/-- Pfaff's form of the Jacobi functions with $`\alpha = 1/2` and $`\beta = \mp1/2` in elementary
terms: with $`a' = (1 + i\lambda)/2` the Gauss function is
$`\mathbf{F}(a', a' + 1/2; 3/2; \tanh^2 t)`, and DLMF 15.4.9 turns
$`-i\lambda \tanh t \, (\cosh^2 t)^{-s} \Gamma(3/2) \mathbf{F}(a', a' + 1/2; 3/2; \tanh^2 t)` into
$`-i (\cosh t)^{-(2s - i\lambda)} \sin \lambda t`. -/
private theorem neg_I_mul_tanh_mul_exp_mul_Gamma_three_halves_mul_regularizedGaussHGFun
    (lam s : ℂ) (t : ℝ) :
    -(I * lam) * Real.tanh t * (exp (-(2 * Real.log (Real.cosh t)) * s) *
      (Gamma (3 / 2) * regularizedGaussHGFun ((1 + I * lam) / 2) ((1 + I * lam) / 2 + 1 / 2)
        (3 / 2) ((Real.tanh t : ℂ) ^ 2))) =
      -I * exp (-((2 * s - I * lam) * Real.log (Real.cosh t))) * sin (lam * t) := by
  have hF := Gamma_one_half_mul_mul_regularizedGaussHGFun_add_one_half_three_halves_sq
    ((1 + I * lam) / 2) (norm_ofReal_tanh_lt_one t)
  rw [show 1 - 2 * ((1 + I * lam) / 2) = -(I * lam) by ring] at hF
  -- The two powers of `1 ± tanh t` combine with the prefactor into
  -- `(cosh t)^{-(2s - iλ)} e^{∓iλt}`.
  have e₁ : exp (-(2 * Real.log (Real.cosh t)) * s) * (1 + (Real.tanh t : ℂ)) ^ (-(I * lam)) =
      exp (-((2 * s - I * lam) * Real.log (Real.cosh t))) * exp (-(lam * t) * I) := by
    rw [one_add_ofReal_tanh_cpow, ← mul_assoc, ← exp_add]
    congr 2 <;> ring
  have e₂ : exp (-(2 * Real.log (Real.cosh t)) * s) * (1 - (Real.tanh t : ℂ)) ^ (-(I * lam)) =
      exp (-((2 * s - I * lam) * Real.log (Real.cosh t))) * exp ((lam * t) * I) := by
    rw [one_sub_ofReal_tanh_cpow, ← mul_assoc, ← exp_add]
    congr 2 <;> ring
  rw [Gamma_three_halves_eq_Gamma_one_half_div_two, sin]
  linear_combination (1 / 2 : ℂ) * exp (-(2 * Real.log (Real.cosh t)) * s) * hF +
    (1 / 2 : ℂ) * e₁ - (1 / 2 : ℂ) * e₂ +
    (1 / 2 : ℂ) * exp (-((2 * s - I * lam) * Real.log (Real.cosh t))) *
      (exp (-(lam * t) * I) - exp ((lam * t) * I)) * I_sq

/-- *The case of real hyperbolic $`3`-space*, multiplied out:
$`\lambda \sinh t \, \varphi_\lambda^{(1/2,-1/2)}(t) = \sin \lambda t` for every complex $`\lambda`
and real {lean}`t`. -/
theorem mul_sinh_mul_jacobiFunction_one_half_neg_one_half (lam : ℂ) (t : ℝ) :
    lam * Real.sinh t * jacobiFunction (1 / 2) (-1 / 2) lam t = sin (lam * t) := by
  have ha : ((1 / 2 : ℂ) + -1 / 2 + 1 + I * lam) / 2 = (1 + I * lam) / 2 := by ring
  have hb : (1 / 2 : ℂ) + 1 - ((1 / 2 : ℂ) + -1 / 2 + 1 - I * lam) / 2 =
      (1 + I * lam) / 2 + 1 / 2 := by ring
  have hc : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
  have h := neg_I_mul_tanh_mul_exp_mul_Gamma_three_halves_mul_regularizedGaussHGFun lam
    ((1 + I * lam) / 2) t
  rw [show 2 * ((1 + I * lam) / 2) - I * lam = 1 by ring, one_mul] at h
  rw [jacobiFunction_eq_exp_mul_regularizedGaussHGFun_tanh_sq, ha, hb, hc]
  set φ := exp (-(2 * Real.log (Real.cosh t)) * ((1 + I * lam) / 2)) *
    (Gamma (3 / 2) * regularizedGaussHGFun ((1 + I * lam) / 2) ((1 + I * lam) / 2 + 1 / 2)
      (3 / 2) ((Real.tanh t : ℂ) ^ 2))
  have hexp := exp_neg_natCast_mul_log_mul_pow (ofReal_ne_zero.2 (Real.cosh_pos t).ne') 1
  rw [← ofReal_log (Real.cosh_pos t).le, Nat.cast_one, one_mul, pow_one] at hexp
  have htanh : (Real.tanh t : ℂ) * Real.cosh t = Real.sinh t := mod_cast Real.tanh_mul_cosh t
  linear_combination (I * Real.cosh t) * h - lam * φ * htanh + sin (lam * t) * hexp +
    (lam * Real.tanh t * Real.cosh t * φ -
      Real.cosh t * exp (-(Real.log (Real.cosh t) : ℂ)) * sin (lam * t)) * I_sq

/-- *The case of real hyperbolic $`3`-space*:
$`\varphi_\lambda^{(1/2,-1/2)}(t) = \sin \lambda t / (\lambda \sinh t)` for $`\lambda \ne 0` and
$`t \ne 0`. -/
theorem jacobiFunction_sin {lam : ℂ} (hlam : lam ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    jacobiFunction (1 / 2) (-1 / 2) lam t = sin (lam * t) / (lam * Real.sinh t) := by
  have hs : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sinh_ne_zero.2 ht)
  rw [eq_div_iff (mul_ne_zero hlam hs), mul_comm,
    mul_sinh_mul_jacobiFunction_one_half_neg_one_half]

/-- The Jacobi function with $`(\alpha, \beta) = (1/2, 1/2)`, multiplied out:
$`\lambda \sinh 2t \, \varphi_\lambda^{(1/2,1/2)}(t) = 2 \sin \lambda t` for every complex
$`\lambda` and real {lean}`t`. -/
theorem mul_sinh_two_mul_mul_jacobiFunction_one_half_one_half (lam : ℂ) (t : ℝ) :
    lam * Real.sinh (2 * t) * jacobiFunction (1 / 2) (1 / 2) lam t = 2 * sin (lam * t) := by
  have ha : ((1 / 2 : ℂ) + 1 / 2 + 1 + I * lam) / 2 = (1 + I * lam) / 2 + 1 / 2 := by ring
  have hb : (1 / 2 : ℂ) + 1 - ((1 / 2 : ℂ) + 1 / 2 + 1 - I * lam) / 2 = (1 + I * lam) / 2 := by
    ring
  have hc : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
  have h := neg_I_mul_tanh_mul_exp_mul_Gamma_three_halves_mul_regularizedGaussHGFun lam
    ((1 + I * lam) / 2 + 1 / 2) t
  rw [show 2 * ((1 + I * lam) / 2 + 1 / 2) - I * lam = 2 by ring] at h
  -- Here the Gauss function is `𝐅(a' + 1/2, a'; 3/2; tanh² t)` with `a' = (1 + iλ)/2`.
  rw [jacobiFunction_eq_exp_mul_regularizedGaussHGFun_tanh_sq, ha, hb, hc,
    regularizedGaussHGFun_symm ((1 + I * lam) / 2 + 1 / 2)]
  set φ := exp (-(2 * Real.log (Real.cosh t)) * ((1 + I * lam) / 2 + 1 / 2)) *
    (Gamma (3 / 2) * regularizedGaussHGFun ((1 + I * lam) / 2) ((1 + I * lam) / 2 + 1 / 2)
      (3 / 2) ((Real.tanh t : ℂ) ^ 2))
  have hexp := exp_neg_natCast_mul_log_mul_pow (ofReal_ne_zero.2 (Real.cosh_pos t).ne') 2
  rw [← ofReal_log (Real.cosh_pos t).le, Nat.cast_ofNat] at hexp
  have htanh : (Real.tanh t : ℂ) * Real.cosh t = Real.sinh t := mod_cast Real.tanh_mul_cosh t
  rw [Real.sinh_two_mul, ofReal_mul, ofReal_mul, ofReal_ofNat]
  linear_combination (2 * I * (Real.cosh t : ℂ) ^ 2) * h -
    2 * lam * Real.cosh t * φ * htanh + 2 * sin (lam * t) * hexp +
    2 * (lam * Real.tanh t * (Real.cosh t : ℂ) ^ 2 * φ -
      (Real.cosh t : ℂ) ^ 2 * exp (-(2 * (Real.log (Real.cosh t) : ℂ))) * sin (lam * t)) * I_sq

/-- The Jacobi function with $`(\alpha, \beta) = (1/2, 1/2)`:
$`\varphi_\lambda^{(1/2,1/2)}(t) = 2 \sin \lambda t / (\lambda \sinh 2t)` for $`\lambda \ne 0` and
$`t \ne 0`. -/
theorem jacobiFunction_one_half_one_half {lam : ℂ} (hlam : lam ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    jacobiFunction (1 / 2) (1 / 2) lam t = 2 * sin (lam * t) / (lam * Real.sinh (2 * t)) := by
  have hs : (Real.sinh (2 * t) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sinh_ne_zero.2 (mul_ne_zero two_ne_zero ht))
  rw [eq_div_iff (mul_ne_zero hlam hs), mul_comm,
    mul_sinh_two_mul_mul_jacobiFunction_one_half_one_half]

end Complex
