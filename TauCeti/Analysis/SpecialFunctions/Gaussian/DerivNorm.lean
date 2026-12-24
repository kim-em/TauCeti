/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^2` norm of the derivative of a Gaussian on $`\mathbb{R}`

For the Gaussian $`g(x) = \exp(-b x^2)` on $`\mathbb{R}`, $`0 < \operatorname{Re} b`, the derivative
is $`g' = -2 b x g` ({name}`SchwartzMap.lineDerivOp_gaussian`) and
$`|g|^2 = \exp(-2 \operatorname{Re} b \, x^2)`, so the second Gaussian moment gives
$`\|g'\|_{L^2}^2 = \sqrt{\pi / (2 \operatorname{Re} b)} \, |b|^2 / \operatorname{Re} b`. Together
with the squared $`L^2` norm $`\sqrt{\pi / (2 \operatorname{Re} b)}` of $`g`
({name}`TauCeti.norm_toLp_gaussian_sq`), this evaluates the weak-derivative norm
$`\|g\|_{L^2}^2 + \|g'\|_{L^2}^2 = \sqrt{\pi / (2 \operatorname{Re} b)} \, (1 + |b|^2 / \operatorname{Re} b)`.

## Main results

* {forward}`TauCeti.norm_toLp_lineDerivOp_one_gaussian_sq`:
  $`\|g'\|_{L^2}^2 = \sqrt{\pi / (2 \operatorname{Re} b)} \, |b|^2 / \operatorname{Re} b`.
* {forward}`TauCeti.norm_toLp_gaussian_sq_add_norm_toLp_lineDerivOp_one_gaussian_sq`:
  $`\|g\|_{L^2}^2 + \|g'\|_{L^2}^2 = \sqrt{\pi / (2 \operatorname{Re} b)} \, (1 + |b|^2 / \operatorname{Re} b)`.
-/

public section

noncomputable section

open MeasureTheory
open scoped SchwartzMap LineDeriv Real

namespace TauCeti

/-- *The $`L^2` norm of the derivative of a Gaussian.* For $`g(x) = \exp(-b x^2)` on $`\mathbb{R}`,
$`0 < \operatorname{Re} b`,
$`\|g'\|_{L^2}^2 = \int |\partial_x \exp(-b x^2)|^2 \, dx = \sqrt{\pi / (2 \operatorname{Re} b)} \, |b|^2 / \operatorname{Re} b`.
-/
theorem norm_toLp_lineDerivOp_one_gaussian_sq {b : ℂ} (hb : 0 < b.re) :
    ‖(∂_{(1 : ℝ)} (SchwartzMap.gaussian (V := ℝ) hb : 𝓢(ℝ, ℂ))).toLp 2‖ ^ 2 =
      √(π / (2 * b.re)) * (‖b‖ ^ 2 / b.re) := by
  rw [SchwartzMap.norm_toLp_sq]
  have h (x : ℝ) : ‖∂_{(1 : ℝ)} (SchwartzMap.gaussian (V := ℝ) hb : 𝓢(ℝ, ℂ)) x‖ ^ 2 =
      4 * ‖b‖ ^ 2 * (x ^ (2 * 1) * Real.exp (-(2 * b.re) * x ^ 2)) := by
    -- `∂ₓ g = -2b x g`, and `|g|² = exp (-2 Re b x²)`; the power `x ^ (2 * 1)` matches the
    -- case `m = 1` of `integral_pow_two_mul_mul_exp_neg_mul_sq`.
    rw [SchwartzMap.lineDerivOp_gaussian, smul_apply,
      SchwartzMap.innerMulGaussian_apply, ← SchwartzMap.gaussian_apply hb]
    simp only [smul_eq_mul, norm_mul, mul_pow, SchwartzMap.norm_gaussian_apply_sq]
    norm_num
  rw [funext h, integral_const_mul, integral_pow_two_mul_mul_exp_neg_mul_sq]
  simp only [mul_one, Nat.factorial_two, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one, pow_one]
  field_simp
  ring

/-- *The $`W^{1,2}` norm of a Gaussian.* For $`g(x) = \exp(-b x^2)` on $`\mathbb{R}`,
$`0 < \operatorname{Re} b`,
$`\|g\|_{L^2}^2 + \|g'\|_{L^2}^2 = \sqrt{\pi / (2 \operatorname{Re} b)} \, (1 + |b|^2 / \operatorname{Re} b)`.
Compared with
{name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.Gaussian")}`TauCeti.norm_toBesselPotentialSpaceCLM_one_gaussian_sq`,
the derivative term carries the factor $`(2\pi)^2`. -/
theorem norm_toLp_gaussian_sq_add_norm_toLp_lineDerivOp_one_gaussian_sq {b : ℂ}
    (hb : 0 < b.re) :
    ‖(SchwartzMap.gaussian (V := ℝ) hb).toLp 2‖ ^ 2 +
        ‖(∂_{(1 : ℝ)} (SchwartzMap.gaussian (V := ℝ) hb : 𝓢(ℝ, ℂ))).toLp 2‖ ^ 2 =
      √(π / (2 * b.re)) * (1 + ‖b‖ ^ 2 / b.re) := by
  rw [norm_toLp_gaussian_sq, Module.finrank_self, Nat.cast_one, ← Real.sqrt_eq_rpow,
    norm_toLp_lineDerivOp_one_gaussian_sq]
  ring

end TauCeti
