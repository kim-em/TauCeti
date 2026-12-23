/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The conjugate Wirtinger derivative and the Laplacian

For a real $`C^2` function $`\varphi` on the plane, the complex function
$`\psi = \partial_s\varphi - i\,\partial_t\varphi`, which is $`2 \partial\varphi`, satisfies
$`\bar\partial \psi = \Delta\varphi / 2`. This is the identity $`\Delta = 4 \partial \bar\partial`
for real functions, in the form used to pass from the weak equation $`\bar\partial u = h` to a weak
Laplace equation for $`\operatorname{Re} u`.

For a holomorphic factor $`J` the product rule takes the form
$`\Delta(J H) = J \Delta H + 4 J' \bar\partial H`, since $`J` is harmonic and its partial
derivatives are $`J'` and $`i J'`.

## Main results

* {forward}`TauCeti.conjWirtingerDeriv_fderiv_sub_I_mul_fderiv_apply_one`:
  $`\bar\partial(\partial_s\varphi - i\,\partial_t\varphi) = \Delta\varphi / 2`.
* {forward}`TauCeti.laplacian_fun_mul_eq_mul_laplacian_add_deriv_mul_conjWirtingerDeriv`: the
  product rule $`\Delta(J H) = J \Delta H + 4 J' \bar\partial H` for a holomorphic factor $`J`.
-/

public section

open Complex InnerProductSpace
open scoped Laplacian

namespace TauCeti

/-- $`\psi = \partial_s\varphi - i\,\partial_t\varphi`, which is $`2 \partial\varphi`, has
$`\bar\partial \psi = \Delta\varphi / 2` at {lean}`w` for a real function {lean}`φ` that is $`C^2`
at {lean}`w`. -/
theorem conjWirtingerDeriv_fderiv_sub_I_mul_fderiv_apply_one {φ : ℂ → ℝ} {w : ℂ}
    (hφ : ContDiffAt ℝ 2 φ w) :
    conjWirtingerDeriv (fun z ↦ (fderiv ℝ φ z 1 : ℂ) - I * (fderiv ℝ φ z I : ℂ)) w 1 =
      (2 : ℂ)⁻¹ * (Δ φ w : ℂ) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) w :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hline (v : ℂ) : HasFDerivAt (fun z ↦ ((fderiv ℝ φ z v : ℝ) : ℂ))
      (ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) w))) w :=
    ofRealCLM.hasFDerivAt.comp w
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp w hd.hasFDerivAt)
  have hψ : HasFDerivAt (fun z ↦ (fderiv ℝ φ z 1 : ℂ) - I * (fderiv ℝ φ z I : ℂ)) _ w :=
    (hline 1).sub ((hline I).const_mul I)
  have hsymm := hφ.isSymmSndFDerivAt (by simp) I 1
  rw [conjWirtingerDeriv_apply, hψ.fderiv, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.apply_apply, ofRealCLM_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, ofReal_add]
  rw [hsymm]
  linear_combination (-(2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ φ) w I I : ℂ)) * I_sq

/-- *The Laplacian of a product with a holomorphic factor.* If {lean}`J` is holomorphic (complex
$`C^2`) at {lean}`z` and {lean}`H` is real $`C^2` at {lean}`z`, then
$`\Delta(J H)(z) = J(z)\,\Delta H(z) + 4 J'(z)\,\bar\partial H(z)`, where
$`\bar\partial H(z) = (\partial_x H(z) + i\,\partial_y H(z)) / 2` is the conjugate Wirtinger
derivative. -/
theorem laplacian_fun_mul_eq_mul_laplacian_add_deriv_mul_conjWirtingerDeriv {J H : ℂ → ℂ} {z : ℂ}
    (hJ : ContDiffAt ℂ 2 J z) (hH : ContDiffAt ℝ 2 H z) :
    Δ (fun w ↦ J w * H w) z = J z * Δ H z + 4 * deriv J z * conjWirtingerDeriv H z 1 := by
  have hd (v : ℂ) : fderiv ℝ J z v = v * deriv J z :=
    (hJ.differentiableAt (by norm_num)).fderiv_restrictScalars_eq_smul_deriv ℝ v
  have h := fderiv_apply_one_add_I_smul_fderiv_apply_I H z
  rw [smul_eq_mul, smul_eq_mul] at h
  rw [(hJ.restrict_scalars ℝ).laplacian_fun_mul_complex hH, hJ.harmonicAt.2.self_of_nhds, hd, hd,
    Pi.zero_apply]
  linear_combination (2 * deriv J z) * h

end TauCeti
