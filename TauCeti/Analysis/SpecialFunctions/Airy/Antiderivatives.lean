/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Real
import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import scripts.DocRoles

set_option doc.verso true

/-!
# Antiderivatives of solutions of Airy's equation

Let $`w` be a solution of Airy's equation $`w'' = z w`. Since $`w'` is an antiderivative of $`z w`
(DLMF 9.10.8, {name}`TauCeti.hasDerivAt_deriv_of_airy_ode` for entire solutions), integration by
parts gives a recurrence for the antiderivatives of $`z^n w`, with closed antiderivatives of
$`z^2 w`, and the repeated integral of $`w` along the real line is expressed through $`\int w` and
$`w'`. The pointwise formulas need only $`w` differentiable at $`z` and $`w'` with derivative
$`z w(z)` there.

## Main results

* {forward}`TauCeti.hasDerivAt_pow_succ_mul_deriv_sub_pow_mul_of_airy_ode`: for $`n : \mathbb{N}`,
  $`z^{n+1} w' - (n + 1) z^n w` is an antiderivative of $`z^{n+2} w - (n + 1) n z^{n-1} w`;
* {forward}`TauCeti.hasDerivAt_antiderivative_sq_mul_of_airy_ode`: $`z w' - w` is an antiderivative
  of $`z^2 w` (DLMF 9.10.9), the case $`n = 0`;
* {forward}`TauCeti.hasDerivAt_antiderivative_pow_mul_sub_pow_mul_of_airy_ode`:
  $`z^{n+2} w' - (n + 2) z^{n+1} w` is an antiderivative of $`z^{n+3} w - (n + 1)(n + 2) z^n w`
  (DLMF 9.10.10), the case $`n + 1`;
* {forward}`TauCeti.integral_integral_of_airy_ode`: for an entire solution and real $`a`, $`x`,
  $`\int_a^x \int_a^v w(t) dt dv = x \int_a^x w - w'(x) + w'(a)`, from the repeated-integration
  formula {name}`TauCeti.intervalIntegral.integral_integral_eq_smul_integral_sub_add`;
* {forward}`Real.integral_integral_airyAi`, {forward}`Real.integral_integral_airyBi`: the same for
  the real functions $`\operatorname{Ai}` and $`\operatorname{Bi}` (DLMF 9.10.20, 9.10.21, which
  take $`a = 0`).

## References

* NIST Digital Library of Mathematical Functions, §9.10(ii) and §9.10(v),
  {url}`https://dlmf.nist.gov/9.10`.

The statements are adapted from the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), files
[DLMF/Airy/Integrals/PrimitivesAndLaplace.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Integrals/PrimitivesAndLaplace.lean)
(the source's quadratic antiderivative lemma, the source's moment antiderivative recurrence lemma)
and
[DLMF/Airy/Integrals/HalfLineLaplace/MellinStieltjesAndTails.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Integrals/HalfLineLaplace/MellinStieltjesAndTails.lean)
(the source's double-integral lemma for Airy solutions, the source's double-integral lemma for Ai,
the source's double-integral lemma for Bi).
-/

public section

open Complex

namespace TauCeti

variable {w : ℂ → ℂ}

/-- Let {lean}`w` be differentiable at {lean}`z` with $`w'` having derivative $`z w(z)` there, as
for a solution of Airy's equation. For $`n : \mathbb{N}`,
$`t \mapsto t^{n+1} w'(t) - (n + 1) t^n w(t)` has derivative
$`z^{n+2} w(z) - (n + 1) n z^{n-1} w(z)` at {lean}`z`. -/
theorem hasDerivAt_pow_succ_mul_deriv_sub_pow_mul_of_airy_ode {z : ℂ}
    (hw : DifferentiableAt ℂ w z) (hw' : HasDerivAt (deriv w) (z * w z) z) (n : ℕ) :
    HasDerivAt (fun t => t ^ (n + 1) * deriv w t - (n + 1) * t ^ n * w t)
      (z ^ (n + 2) * w z - (n + 1) * n * z ^ (n - 1) * w z) z := by
  have h := ((hasDerivAt_pow (n + 1) z).mul hw').sub
    (((hasDerivAt_pow n z).mul hw.hasDerivAt).const_mul ((n : ℂ) + 1))
  -- `hasDerivAt_pow` writes the exponent of the derivative of `t ^ (n + 1)` as the
  -- natural-number subtraction `n + 1 - 1`, which `ring` does not simplify
  have hn : n + 1 - 1 = n := by omega
  rw [hn] at h
  refine (h.congr_deriv ?_).congr_of_eventuallyEq
    (.of_eq (funext fun t => by simp only [Pi.mul_apply, Pi.sub_apply]; ring))
  push_cast
  ring

/-- Let {lean}`w` be differentiable at {lean}`z` with $`w'` having derivative $`z w(z)` there, as
for a solution of Airy's equation. Then $`z w' - w` is an antiderivative of $`z^2 w` at {lean}`z`
(DLMF 9.10.9). -/
theorem hasDerivAt_antiderivative_sq_mul_of_airy_ode {z : ℂ} (hw : DifferentiableAt ℂ w z)
    (hw' : HasDerivAt (deriv w) (z * w z) z) :
    HasDerivAt (fun t => t * deriv w t - w t) (z ^ 2 * w z) z := by
  simpa using hasDerivAt_pow_succ_mul_deriv_sub_pow_mul_of_airy_ode hw hw' 0

/-- Let {lean}`w` be differentiable at {lean}`z` with $`w'` having derivative $`z w(z)` there, as
for a solution of Airy's equation. For $`n : \mathbb{N}`, $`z^{n+2} w' - (n + 2) z^{n+1} w` is an
antiderivative of $`z^{n+3} w - (n + 1)(n + 2) z^n w` at {lean}`z` (DLMF 9.10.10). -/
theorem hasDerivAt_antiderivative_pow_mul_sub_pow_mul_of_airy_ode {z : ℂ}
    (hw : DifferentiableAt ℂ w z) (hw' : HasDerivAt (deriv w) (z * w z) z) (n : ℕ) :
    HasDerivAt (fun t => t ^ (n + 2) * deriv w t - (n + 2) * t ^ (n + 1) * w t)
      (z ^ (n + 3) * w z - (n + 1) * (n + 2) * z ^ n * w z) z := by
  have h := hasDerivAt_pow_succ_mul_deriv_sub_pow_mul_of_airy_ode hw hw' (n + 1)
  rw [Nat.add_sub_cancel] at h
  push_cast at h
  convert h using 1
  · exact funext fun t => by ring
  · ring

/-- For an entire solution {lean}`w` of Airy's equation and real {lean}`a`, {lean}`x`, the repeated
integral of {lean}`w` along the real line is
$`\int_a^x \int_a^v w(t) dt dv = x \int_a^x w - w'(x) + w'(a)`. -/
theorem integral_integral_of_airy_ode (hw : Differentiable ℂ w)
    (hw' : ∀ z, deriv^[2] w z = z * w z) (a x : ℝ) :
    ∫ v in a..x, ∫ t in a..v, w t = x * (∫ t in a..x, w t) - deriv w x + deriv w a := by
  -- `v ↦ w'(v)` is a primitive of `v ↦ v w(v)` along the real line, by DLMF 9.10.8
  have h := intervalIntegral.integral_integral_eq_smul_integral_sub_add (a := a) (x := x)
    (hw.continuous.comp continuous_ofReal).continuousOn
    fun v _ => ((hasDerivAt_deriv_of_airy_ode hw hw' v).comp_ofReal.congr_deriv
      real_smul.symm).hasDerivWithinAt
  simpa only [real_smul, Function.comp_apply] using h

/-- *DLMF 9.10.20*, from any base point: for real {lean}`a`, {lean}`x`,
$`\int_a^x \int_a^v \operatorname{Ai}(t)\, dt\, dv = x \int_a^x \operatorname{Ai} - \operatorname{Ai}'(x) + \operatorname{Ai}'(a)`.
-/
theorem _root_.Real.integral_integral_airyAi (a x : ℝ) :
    ∫ v in a..x, ∫ t in a..v, Real.airyAi t =
      x * (∫ t in a..x, Real.airyAi t) - deriv Real.airyAi x + deriv Real.airyAi a := by
  have h := integral_integral_of_airy_ode differentiable_airyAi airyAi_ode a x
  simp only [← Real.ofReal_real_airyAi, ← Real.ofReal_deriv_real_airyAi,
    intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

/-- *DLMF 9.10.21*, from any base point: for real {lean}`a`, {lean}`x`,
$`\int_a^x \int_a^v \operatorname{Bi}(t)\, dt\, dv = x \int_a^x \operatorname{Bi} - \operatorname{Bi}'(x) + \operatorname{Bi}'(a)`.
-/
theorem _root_.Real.integral_integral_airyBi (a x : ℝ) :
    ∫ v in a..x, ∫ t in a..v, Real.airyBi t =
      x * (∫ t in a..x, Real.airyBi t) - deriv Real.airyBi x + deriv Real.airyBi a := by
  have h := integral_integral_of_airy_ode differentiable_airyBi airyBi_ode a x
  simp only [← Real.ofReal_real_airyBi, ← Real.ofReal_deriv_real_airyBi,
    intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

end TauCeti
