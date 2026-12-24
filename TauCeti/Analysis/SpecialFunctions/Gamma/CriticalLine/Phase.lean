/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Conjugation
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The phase of $`\Gamma` on the line $`\operatorname{Re} s = \tfrac{1}{2}`

This file defines the continuous phase $`\varphi_2(a) = \operatorname{ph} \Gamma(\tfrac{1}{2} + ia)`
with $`\varphi_2(0) = 0` (DLMF 12.14.7),

$$`\varphi_2(a) = \int_0^a \operatorname{Re} \psi\bigl(\tfrac12 + it\bigr)\, dt,`

and proves $`\Gamma(\tfrac{1}{2} + ia) = |\Gamma(\tfrac{1}{2} + ia)| e^{i\varphi_2(a)}`. Together
with the modulus
{name (scope := "TauCeti.Analysis.SpecialFunctions.Gamma.CriticalLine.Basic")}`Complex.norm_Gamma_sq_of_re_eq_one_half`
($`|\Gamma(\tfrac{1}{2} + ia)|^2 = \pi / \cosh(\pi a)`), this gives the polar form of $`\Gamma` on
the line $`\operatorname{Re} s = \tfrac{1}{2}`.

## Main declarations

* {forward}`Real.gammaHalfPhase`: the phase $`\varphi_2`, with defining equation
  {forward}`Real.gammaHalfPhase_def`.
* {forward}`Real.gammaHalfPhase_eq_im_logGamma`:
  $`\varphi_2(a) = \operatorname{Im} \log \Gamma(\tfrac{1}{2} + ia)`, for the normalized logarithm
  {name}`TauCeti.logGamma`.
* {forward}`Real.Gamma_one_half_add_mul_I`:
  $`\Gamma(\tfrac{1}{2} + ia) = |\Gamma(\tfrac{1}{2} + ia)| e^{i\varphi_2(a)}`.
* {forward}`Real.hasDerivAt_gammaHalfPhase`:
  $`\varphi_2'(a) = \operatorname{Re} \psi(\tfrac{1}{2} + ia)`.
* {forward}`Real.gammaHalfPhase_zero`, {forward}`Real.gammaHalfPhase_neg`,
  {forward}`Real.deriv_gammaHalfPhase_zero`: $`\varphi_2(0) = 0`, $`\varphi_2` is odd, and
  $`\varphi_2'(0) = \psi(\tfrac{1}{2}) = -\gamma - 2 \log 2`.

## Implementation notes

Since $`\frac{d}{da} \log \Gamma(\tfrac{1}{2} + ia) = i \psi(\tfrac{1}{2} + ia)`, the fundamental
theorem of calculus identifies $`\varphi_2(a)` with
$`\operatorname{Im} \log \Gamma(\tfrac{1}{2} + ia)`, where $`\log \Gamma` is the normalized
logarithm {name}`TauCeti.logGamma`, real on the positive axis. Exponentiating
$`\log \Gamma = \operatorname{Re} \log \Gamma + i \operatorname{Im} \log \Gamma` gives the phase
identity. The oddness of $`\varphi_2` uses {name}`Complex.digamma_conj` (in
{module}`TauCeti.Analysis.SpecialFunctions.Gamma.Conjugation`).

The real-argument declarations live in the root {name}`Real` namespace.

The phase identity is adapted from the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/ParabolicCylinder/Weber/Solutions.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/ParabolicCylinder/Weber/Solutions.lean).
-/

public section

noncomputable section

open Complex TauCeti

open scoped ComplexConjugate Real

namespace Real

/-- The line $`\operatorname{Re} s = \tfrac{1}{2}` lies in the slit plane. -/
private theorem one_half_add_mul_I_mem_slitPlane (a : ℝ) : (1 / 2 + a * I : ℂ) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by simp))

/-- The continuous phase $`\varphi_2(a) = \operatorname{ph} \Gamma(\tfrac{1}{2} + ia)` with
$`\varphi_2(0) = 0` (DLMF 12.14.7),
$`\varphi_2(a) = \int_0^a \operatorname{Re} \psi(\tfrac{1}{2} + it)\, dt`. -/
def gammaHalfPhase (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..a, (Complex.digamma (1 / 2 + t * I)).re

/-- The defining equation of $`\varphi_2`:
$`\varphi_2(a) = \int_0^a \operatorname{Re} \psi(\tfrac{1}{2} + it)\, dt`. -/
theorem gammaHalfPhase_def (a : ℝ) :
    gammaHalfPhase a = ∫ t in (0 : ℝ)..a, (Complex.digamma (1 / 2 + t * I)).re :=
  (rfl)

/-- $`\varphi_2'(a) = \operatorname{Re} \psi(\tfrac{1}{2} + ia)`. -/
theorem hasDerivAt_gammaHalfPhase (a : ℝ) :
    HasDerivAt gammaHalfPhase (Complex.digamma (1 / 2 + a * I)).re a := by
  rw [funext gammaHalfPhase_def]
  have hψ := continuous_digamma_ofReal_add_mul_I (σ := 1 / 2) (by norm_num)
  push_cast at hψ
  exact ((continuous_re.comp hψ).integral_hasStrictDerivAt
    0 a).hasDerivAt

/-- $`\varphi_2(0) = 0`. -/
@[simp]
theorem gammaHalfPhase_zero : gammaHalfPhase 0 = 0 := by
  simp [gammaHalfPhase_def]

/-- $`\varphi_2` is odd: $`\varphi_2(-a) = -\varphi_2(a)`. -/
@[simp]
theorem gammaHalfPhase_neg (a : ℝ) : gammaHalfPhase (-a) = -gammaHalfPhase a := by
  have h := intervalIntegral.integral_comp_neg
    (fun t : ℝ => (Complex.digamma (1 / 2 + t * I)).re) (a := 0) (b := a)
  simp only [neg_zero] at h
  rw [gammaHalfPhase_def, gammaHalfPhase_def, intervalIntegral.integral_symm (-a) 0, ← h]
  -- `½ − it` is the conjugate of `½ + it`, and `Re ψ` is invariant under conjugation.
  have hc (t : ℝ) : (1 / 2 + ((-t : ℝ) : ℂ) * I) = conj (1 / 2 + (t : ℂ) * I) := by
    apply Complex.ext <;> simp
  simp only [hc, digamma_conj, conj_re]

/-- $`\varphi_2'(0) = \psi(\tfrac{1}{2}) = -\gamma - 2 \log 2`. -/
theorem deriv_gammaHalfPhase_zero :
    deriv gammaHalfPhase 0 = -eulerMascheroniConstant - 2 * log 2 := by
  rw [(hasDerivAt_gammaHalfPhase 0).deriv]
  simp only [ofReal_zero, zero_mul, add_zero]
  -- Mathlib's value `ψ(½) = −2 log 2 − γ`, whose real part is computed by `log_re`.
  have h : (Complex.digamma (1 / 2)).re = -2 * log 2 - eulerMascheroniConstant := by
    rw [Complex.digamma_one_half]
    norm_num [log_re]
  rw [h]
  ring

/-- $`\varphi_2(a) = \operatorname{Im} \log \Gamma(\tfrac{1}{2} + ia)`, for the normalized logarithm
{name}`TauCeti.logGamma` of $`\Gamma`.
-/
theorem gammaHalfPhase_eq_im_logGamma (a : ℝ) :
    gammaHalfPhase a = (logGamma (1 / 2 + a * I)).im := by
  rw [gammaHalfPhase_def]
  have h := integral_re_digamma_ofReal_add_mul_I (σ := 1 / 2) (by norm_num) a
  push_cast at h
  exact h

/-- *The phase identity* (DLMF 12.14.7):
$`\Gamma(\tfrac{1}{2} + ia) = |\Gamma(\tfrac{1}{2} + ia)| e^{i\varphi_2(a)}`. -/
theorem Gamma_one_half_add_mul_I (a : ℝ) :
    Complex.Gamma (1 / 2 + a * I) =
      ‖Complex.Gamma (1 / 2 + a * I)‖ * Complex.exp (gammaHalfPhase a * I) := by
  rw [gammaHalfPhase_eq_im_logGamma, ← exp_logGamma (one_half_add_mul_I_mem_slitPlane a),
    norm_exp]
  conv_lhs => rw [← re_add_im (logGamma _), Complex.exp_add, ← ofReal_exp]

end Real
