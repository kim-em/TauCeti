/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.FDeriv.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives of inverse natural powers and of precomposition by inversion

Away from the origin, $`y \mapsto {y^{-1}}^k` has derivative $`-k {x^{-1}}^{k + 1}` at $`x`
({forward}`TauCeti.hasDerivAt_inv_pow`). This is Mathlib's chain rule for $`(y^{-1})^k` with the
derivative written as a single inverse power, the form in which iterated derivatives of
$`{t^{-1}}^k` stay in the span of inverse powers. It also gives the derivative of
$`y \mapsto u y^{-1}` at $`x \ne 0` ({forward}`TauCeti.deriv_comp_inv`).
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

/-- For $`x \ne 0`, the derivative of $`y \mapsto {y^{-1}}^k` at {lean}`x` is
$`-k {x^{-1}}^{k + 1}`. -/
theorem hasDerivAt_inv_pow (k : ℕ) {x : 𝕜} (hx : x ≠ 0) :
    HasDerivAt (fun y : 𝕜 => y⁻¹ ^ k) (-(k : 𝕜) * x⁻¹ ^ (k + 1)) x := by
  convert (hasDerivAt_inv hx).fun_pow k using 1
  rcases k with - | k
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [← inv_pow]
    ring

/-- For $`x \ne 0`, the derivative of $`y \mapsto u y^{-1}` at {lean}`x` is $`-(x^2)^{-1}` times the
derivative of {lean}`u` at $`x^{-1}`, also when {lean}`u` is not differentiable at $`x^{-1}`, where
both derivatives are $`0`. -/
theorem deriv_comp_inv (u : 𝕜 → F) {x : 𝕜} (hx : x ≠ 0) :
    deriv (fun y ↦ u y⁻¹) x = (-(x ^ 2)⁻¹) • deriv u x⁻¹ := by
  rw [← fderiv_apply_one_eq_deriv, fderiv_comp_inv_apply (𝕜 := 𝕜) hx, mul_one,
    fderiv_eq_smul_deriv]

end TauCeti
