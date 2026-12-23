/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by an exponential weight

Weighted Sobolev estimates replace a map $`f` by $`e^{\varphi} f` for a real weight function
$`\varphi`. The derivative of the weighted map is $`e^{\varphi}` times the derivative of $`f`
corrected by $`d\varphi \otimes f`, and the square of the norm picks up the factor $`e^{2\varphi}`.

## Main results

* {forward}`TauCeti.hasFDerivAt_exp_smul`: $`w \mapsto e^{\varphi(w)} \cdot f w` has derivative
  $`e^{\varphi(x)} \cdot (f' + \varphi' \otimes f x)` at $`x`.
* {forward}`TauCeti.fderiv_exp_smul_apply`: the derivative of $`w \mapsto e^{\varphi(w)} \cdot f w`
  in a direction $`e` is $`e^{\varphi(x)} \cdot (Df(x)(e) + \varphi'(e) \cdot f(x))`.
* {forward}`TauCeti.norm_exp_smul_sq`: $`\|e^x \cdot v\|^2 = e^{2x} \|v\|^2`.
-/

public section

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivative of the weighted map $`e^{\varphi} f` is $`e^{\varphi} (Df + D\varphi \otimes f)`.
-/
theorem hasFDerivAt_exp_smul {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hφ : HasFDerivAt φ φ' x) (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun w ↦ Real.exp (φ w) • f w) (Real.exp (φ x) • (f' + φ'.smulRight (f x))) x := by
  refine (hφ.exp.smul hf).congr_fderiv ?_
  ext e
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

/-- The derivative of the weighted map $`e^{\varphi} f` in a direction {lean}`e`. -/
theorem fderiv_exp_smul_apply {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {f : E → F} {x : E}
    (hφ : HasFDerivAt φ φ' x) (hf : DifferentiableAt ℝ f x) (e : E) :
    fderiv ℝ (fun w ↦ Real.exp (φ w) • f w) x e =
      Real.exp (φ x) • (fderiv ℝ f x e + φ' e • f x) := by
  simp [(hasFDerivAt_exp_smul hφ hf.hasFDerivAt).fderiv]

/-- $`\|e^x v\|^2 = e^{2x} \|v\|^2`. -/
theorem norm_exp_smul_sq (x : ℝ) (v : F) :
    ‖Real.exp x • v‖ ^ 2 = Real.exp (2 * x) * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, sq, ← Real.exp_add,
    two_mul]

end TauCeti
