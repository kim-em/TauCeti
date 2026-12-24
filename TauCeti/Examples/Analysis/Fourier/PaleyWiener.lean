/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PaleyWiener
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for Paley–Wiener functions

* _The indicator density._ For $`\varphi = 1_{[-t, t]}` the Paley–Wiener function is $`2 \sin(tz)/z`
  ({name}`TauCeti.paleyWienerFunction_one`), and Plancherel's identity
  $`\|F\|^2_{L^2(\mathbb{R})} = 2\pi \|\varphi\|^2_{L^2(-t, t)} = 2\pi \cdot 2t` becomes the
  classical integral $`\int_{\mathbb{R}} (\sin(tx)/x)^2 \, dx = \pi t`
  ({forward (full := TauCeti.Examples.PaleyWiener.integral_sin_mul_div_sq)}`integral_sin_mul_div_sq`).
* _The trivial interval._ $`PW_0 = \{0\}` ({name}`TauCeti.paleyWienerFunction_zero_left`).
* _The kernel on the real line._ For real $`\lambda` the reproducing kernel at $`\lambda` is
  $`k_t(\lambda, \lambda) = t/\pi` ({name}`TauCeti.paleyWienerKernel_ofReal_self`), so
  $`\|k_t(\lambda, \cdot)\|^2_{L^2(\mathbb{R})} = t/\pi` for $`t \ge 0`
  ({name}`TauCeti.integral_norm_paleyWienerKernel_ofReal_sq`).
-/

public section

open MeasureTheory Complex
open scoped ComplexConjugate Real

namespace TauCeti.Examples.PaleyWiener

/-- *The indicator density.* Plancherel's identity for the Paley–Wiener function $`2 \sin(tz)/z`
of $`\varphi = 1_{[-t, t]}` gives $`\int_{\mathbb{R}} (\sin(tx)/x)^2 \, dx = \pi t`. -/
theorem integral_sin_mul_div_sq {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, (Real.sin (t * x) / x) ^ 2 = π * t := by
  have h := integral_norm_paleyWienerFunction_sq ht (φ := 1) (memLp_const 1)
  simp only [Pi.one_apply, norm_one, one_pow, intervalIntegral.integral_const, sub_neg_eq_add,
    smul_eq_mul, mul_one] at h
  have hae : (fun x : ℝ ↦ ‖paleyWienerFunction t 1 x‖ ^ 2) =ᵐ[volume]
      fun x ↦ 4 * (Real.sin (t * x) / x) ^ 2 := by
    filter_upwards [Measure.ae_ne volume 0] with x hx
    have hF : paleyWienerFunction t 1 x = ((2 * Real.sin (t * x) / x : ℝ) : ℂ) := by
      rw [paleyWienerFunction_one t (ofReal_ne_zero.2 hx)]
      push_cast
      ring
    rw [hF, norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [integral_congr_ae hae, integral_const_mul] at h
  linarith

end TauCeti.Examples.PaleyWiener
