/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.OfReal
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex error function as an incomplete Gamma function

This module expresses the complex error function {name}`TauCeti.Complex.erf` in terms of Tricomi's
entire incomplete Gamma function via $`\operatorname{erf}(z) = z \gamma^*(\tfrac{1}{2}, z^2)` for
every complex $`z` (DLMF 7.11.1 in entire form). This gives its power series and hypergeometric
forms on the whole plane, and, in the right half-plane where $`(z^2)^{1/2} = z`, the lower
incomplete Gamma form $`\operatorname{erf}(z) = \gamma(\tfrac{1}{2}, z^2)/\sqrt{\pi}`.

## Main statements

* {forward}`TauCeti.Real.ofReal_erf_eq_mul_tricomiIncompleteGamma`: its real-line form
  $`\operatorname{erf}(x) = x \gamma^*(\tfrac{1}{2}, x^2)` for every real $`x`, with no sign
  condition on $`x`.
* {forward}`TauCeti.Complex.erf_eq_mul_tricomiIncompleteGamma`:
  $`\operatorname{erf}(z) = z \gamma^*(\tfrac{1}{2}, z^2)` (DLMF 7.11.1).
* {forward}`TauCeti.Complex.erf_eq_lowerIncompleteGamma`:
  $`\operatorname{erf}(z) = \gamma(\tfrac{1}{2}, z^2)/\sqrt{\pi}` for $`\operatorname{Re} z > 0`
  (DLMF 7.11.1, 8.4.1).
* {forward}`TauCeti.Complex.erf_eq_mul_regularizedHGFun`,
  {forward}`TauCeti.Complex.erf_eq_mul_exp_mul_regularizedHGFun`: the Kummer forms
  $`\operatorname{erf}(z) = z \mathbf{M}(\tfrac{1}{2}, \tfrac{3}{2}, -z^2) = z e^{-z^2} \mathbf{M}(1, \tfrac{3}{2}, z^2)`
  (DLMF 7.11.4, with $`M = \Gamma(b) \mathbf{M}`).

The power series are in {module -checked}`TauCeti.Analysis.SpecialFunctions.Erf.Series`. The Dawson
identity {name}`TauCeti.Complex.erf_I_mul` is in
{module}`TauCeti.Analysis.SpecialFunctions.Erf.Complex`. The incomplete Gamma special values at one
half are in {module -checked}`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Erfc`.

The proofs are adapted from the file DLMF/ErrorFunctions/Relations.lean and
the file DLMF/IncompleteGamma/SpecialValues.lean (its lemma on $`\gamma(\tfrac{1}{2}, z^2)`) of the
project [lean-DLMF](https://github.com/bjbraams/lean-DLMF).

## References

* _NIST Digital Library of Mathematical Functions_, [§7.6](https://dlmf.nist.gov/7.6),
  [§7.11](https://dlmf.nist.gov/7.11) and [§8.4](https://dlmf.nist.gov/8.4).
-/

public section

noncomputable section

open Complex
open scoped Nat Real

namespace TauCeti.Complex

/-- *The error function as Tricomi's incomplete Gamma function* (the entire form of DLMF 7.11.1):
$`\operatorname{erf}(z) = z \gamma^*(\tfrac{1}{2}, z^2)` for every complex {lean}`z`. -/
theorem erf_eq_mul_tricomiIncompleteGamma (z : ℂ) :
    erf z = z * tricomiIncompleteGamma (1 / 2) (z ^ 2) := by
  refine congrFun (differentiable_erf.eq_of_ofReal_gt_eq (g := fun z =>
    z * tricomiIncompleteGamma (1 / 2) (z ^ 2)) ?_ (a := 0) fun x hx => ?_) z
  · exact differentiable_id.mul ((differentiable_tricomiIncompleteGamma _).comp
      (differentiable_id.pow 2))
  · have hP := Complex.regularizedGamma_ofReal (s := 1 / 2) (by norm_num) (sq_nonneg x)
    push_cast at hP
    rw [erf_ofReal, TauCeti.Real.erf_eq_regularizedGamma_half_sq hx.le, ← hP,
      regularizedGamma_def]
    rw [one_div, sq_cpow_two_inv (by simpa using hx)]

end TauCeti.Complex

namespace TauCeti.Real

/-- On the entire real line, $`\operatorname{erf}(x) = x(\gamma)\cdot(1 / 2, x^2)` in $`\mathbb{C}`
(DLMF 7.11.1, real-line form), where $`\gamma^*` is {name}`Complex.tricomiIncompleteGamma`. Unlike
{name}`TauCeti.Real.erf_eq_regularizedGamma_half_sq`, no sign condition on {lean}`x` is required
because $`x \mapsto x \gamma^*(1 / 2, x^2)` is odd. -/
theorem ofReal_erf_eq_mul_tricomiIncompleteGamma (x : ℝ) :
    (erf x : ℂ) = x * Complex.tricomiIncompleteGamma (1 / 2) ((x : ℂ) ^ 2) := by
  rw [← TauCeti.Complex.erf_ofReal, TauCeti.Complex.erf_eq_mul_tricomiIncompleteGamma]

end TauCeti.Real

namespace TauCeti.Complex

/-- *The Kummer form of the error function* (DLMF 7.11.4):
$`\operatorname{erf}(z) = z e^{-z^2} \mathbf{M}(1, \tfrac{3}{2}, z^2)` with Mathlib's regularized
Kummer function $`\mathbf{M}`, that is,
$`\operatorname{erf}(z) = \frac{2z}{\sqrt{\pi}} e^{-z^2} M(1, \tfrac{3}{2}, z^2)` for every complex
{lean}`z`. -/
theorem erf_eq_mul_exp_mul_regularizedHGFun (z : ℂ) :
    erf z = z * cexp (-z ^ 2) * regularizedHGFun {1} {3 / 2} (z ^ 2) := by
  rw [erf_eq_mul_tricomiIncompleteGamma, tricomiIncompleteGamma_def]
  norm_num [mul_assoc]

/-- *The Kummer form of the error function* (DLMF 7.11.4):
$`\operatorname{erf}(z) = z \mathbf{M}(\tfrac{1}{2}, \tfrac{3}{2}, -z^2)` with Mathlib's regularized
Kummer function $`\mathbf{M}`, that is,
$`\operatorname{erf}(z) = \frac{2z}{\sqrt{\pi}} M(\tfrac{1}{2}, \tfrac{3}{2}, -z^2)` for every
complex {lean}`z`. -/
theorem erf_eq_mul_regularizedHGFun (z : ℂ) :
    erf z = z * regularizedHGFun {1 / 2} {3 / 2} (-z ^ 2) := by
  rw [erf_eq_mul_tricomiIncompleteGamma, tricomiIncompleteGamma_eq_regularizedHGFun]
  norm_num


/-- *The error function as the lower incomplete Gamma function* (DLMF 7.11.1, 8.4.1): in the right
half-plane, where $`(z^2)^{1/2} = z`,
$`\operatorname{erf}(z) = \gamma(\tfrac{1}{2}, z^2)/\sqrt{\pi}`. -/
theorem erf_eq_lowerIncompleteGamma {z : ℂ} (hz : 0 < z.re) :
    erf z = lowerIncompleteGamma (1 / 2) (z ^ 2) / (Real.sqrt π : ℂ) := by
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hhalf := sq_cpow_two_inv hz
  simp only [← one_div] at hhalf
  rw [lowerIncompleteGamma_def, regularizedGamma_def]
  rw [hhalf]
  rw [← erf_eq_mul_tricomiIncompleteGamma, Complex.Gamma_one_half_eq_sqrt]
  field_simp

end TauCeti.Complex
