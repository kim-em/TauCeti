/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.RealDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex partial of the real and imaginary parts of a holomorphic function

For $`u : \mathbb{C} \to \mathbb{R}`, the _complex partial_ $`\partial_x u - i\, \partial_y u`,
written
$`\operatorname{fderiv}(\mathbb{R}, u, z, 1) - I \cdot \operatorname{fderiv}(\mathbb{R}, u, z, I)`,
is the function that Mathlib shows to be holomorphic for harmonic $`u`
({name (scope := "Mathlib.Analysis.Complex.Harmonic.Analytic")}`HarmonicAt.differentiableAt_complex_partial`).
For a function $`F` with complex derivative $`F'` at $`z`, this file computes it for the real and
imaginary parts of $`F`, from the real derivatives {name}`HasDerivAt.fderiv_re_apply` and
{name}`HasDerivAt.fderiv_im_apply`:

* $`u = \operatorname{Re} F` has complex partial $`F'`
  ({forward}`HasDerivAt.fderiv_re_one_sub_I_mul_fderiv_re_I`);
* $`u = \operatorname{Im} F` has complex partial $`-i F'`, that is,
  $`F' = i (\partial_x u - i\, \partial_y u)`
  ({forward}`HasDerivAt.I_mul_fderiv_im_one_sub_I_mul_fderiv_im_I`).

The second is the normalization of the Herglotz representation of a positive harmonic function on
the upper half-plane, where $`u` is the imaginary part of a holomorphic $`F`.

## Main results

* {forward}`HasDerivAt.fderiv_re_one_sub_I_mul_fderiv_re_I`:
  $`\partial_x(\operatorname{Re} F) - i\, \partial_y(\operatorname{Re} F) = F'`.
* {forward}`HasDerivAt.I_mul_fderiv_im_one_sub_I_mul_fderiv_im_I`:
  $`i (\partial_x(\operatorname{Im} F) - i\, \partial_y(\operatorname{Im} F)) = F'`.
-/

public section

open Complex

namespace HasDerivAt

variable {F : ℂ → ℂ} {F' z : ℂ}

/-- *The complex partial of a real part.* If {lean}`F` has complex derivative {lean}`F'` at
{lean}`z`, the complex partial $`\partial_x u - i\, \partial_y u` of $`u = \operatorname{Re} F` at
{lean}`z` is {lean}`F'`. -/
theorem fderiv_re_one_sub_I_mul_fderiv_re_I (h : HasDerivAt F F' z) :
    (fderiv ℝ (fun w => (F w).re) z 1 : ℂ) - I * fderiv ℝ (fun w => (F w).re) z I = F' := by
  rw [h.fderiv_re_apply, h.fderiv_re_apply]
  apply Complex.ext <;> simp

/-- *The complex partial of an imaginary part.* If {lean}`F` has complex derivative {lean}`F'` at
{lean}`z`, the complex partial $`\partial_x u - i\, \partial_y u` of $`u = \operatorname{Im} F` at
{lean}`z` satisfies $`F' = i (\partial_x u - i\, \partial_y u)`. -/
theorem I_mul_fderiv_im_one_sub_I_mul_fderiv_im_I (h : HasDerivAt F F' z) :
    I * ((fderiv ℝ (fun w => (F w).im) z 1 : ℂ) - I * fderiv ℝ (fun w => (F w).im) z I) = F' := by
  rw [h.fderiv_im_apply, h.fderiv_im_apply]
  apply Complex.ext <;> simp

end HasDerivAt
