/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Time derivatives of rescaled profiles

For a profile $`\Psi : E \to F`, a fixed point $`x : E`, and real exponents $`a` and $`b`, the
expression $`s^{-a} \Psi(s^b x)` is differentiable at each $`s > 0` where $`\Psi` is differentiable
at $`y = s^b x`, and its derivative is $`s^{-(a + 1)} \left(-a \Psi(y) + b \, D\Psi(y)(y)\right)`.
The derivative is again of the same form with a new profile, so iterated time derivatives of
self-similar expressions, such as the derivatives of the heat kernel under parabolic scaling, can be
computed by induction.

Rescaling the variable of a profile $`\varphi : \mathbb{R} \to F` by $`s`, the function
$`s \mapsto \varphi(r / s)` has derivative $`-s^{-1} (r / s) \varphi'(r / s)` at each $`s \ne 0`
where $`\varphi` is differentiable at $`r / s`
({forward}`DifferentiableAt.hasDerivAt_comp_const_div`). This is the derivative in the radius of a
radial cut-off $`\varphi(\|y - x\| / s)`.
-/

public section

namespace TauCeti

open Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The time derivative of a rescaled profile:
$`\partial_s \left(s^{-a} \Psi(s^b x)\right) = s^{-(a + 1)} \left(-a \Psi(y) + b \, D\Psi(y)(y)\right)`
with $`y = s^b x`, provided {lean}`Ψ` is differentiable at $`y`. -/
theorem hasDerivAt_rpow_smul_comp_rpow_smul {Ψ : E → F} (a b : ℝ) (x : E) {s : ℝ} (hs : 0 < s)
    (hΨ : DifferentiableAt ℝ Ψ (s ^ b • x)) :
    HasDerivAt (fun s : ℝ => s ^ (-a) • Ψ (s ^ b • x))
      (s ^ (-(a + 1)) • (-a • Ψ (s ^ b • x) + b • fderiv ℝ Ψ (s ^ b • x) (s ^ b • x))) s := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ (-a)) (-a * s ^ (-a - 1)) s :=
    hasDerivAt_rpow_const (Or.inl hs.ne')
  have h2 : HasDerivAt (fun s : ℝ => s ^ b • x) ((b * s ^ (b - 1)) • x) s :=
    (hasDerivAt_rpow_const (Or.inl hs.ne')).smul_const x
  have h3 : HasDerivAt (fun s : ℝ => Ψ (s ^ b • x))
      (fderiv ℝ Ψ (s ^ b • x) ((b * s ^ (b - 1)) • x)) s :=
    hΨ.hasFDerivAt.comp_hasDerivAt s h2
  convert h1.smul h3 using 1
  -- Collect the powers of `s`: `s^(-a) s^(b-1) = s^(-(a+1)) s^b`.
  have hpow : s ^ (-a) * s ^ (b - 1) = s ^ (-(a + 1)) * s ^ b := by
    rw [← rpow_add hs, ← rpow_add hs]
    ring_nf
  have hpow' : s ^ (-a - 1) = s ^ (-(a + 1)) := by ring_nf
  simp only [map_smul, smul_smul, smul_add, hpow']
  have hcoeff : s ^ (-a) * (b * s ^ (b - 1)) = s ^ (-(a + 1)) * b * s ^ b := by
    linear_combination b * hpow
  rw [hcoeff]
  module

/-- The derivative in {lean}`s` of $`\varphi(r / s)` is $`-s^{-1} (r / s) \varphi'(r / s)`, for
$`s \ne 0` and {lean}`φ` differentiable at $`r / s`. -/
theorem _root_.DifferentiableAt.hasDerivAt_comp_const_div {φ : ℝ → F} {r s : ℝ}
    (hφ : DifferentiableAt ℝ φ (r / s)) (hs : s ≠ 0) :
    HasDerivAt (fun s ↦ φ (r / s)) ((-(s⁻¹ * (r / s))) • deriv φ (r / s)) s := by
  have h := hφ.hasDerivAt.scomp s ((hasDerivAt_inv hs).const_mul r)
  convert h using 1
  · ext s
    simp [div_eq_mul_inv]
  · congr 1
    field_simp

end TauCeti
