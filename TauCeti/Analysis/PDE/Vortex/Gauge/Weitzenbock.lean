/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Gauge.Fixed
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise Weitzenböck formulas for the gauge-fixed vortex operator

This file proves the pointwise Weitzenböck formulas for $`L_x L_x^*` and $`L_x^* L_x`, where
$`L_x = d_0^* \oplus d_1` ({forward_lean (ns := TauCeti.Vortex)}`gaugeFixedOperator`) is the
gauge-fixed linearization of the plane vortex equation and $`L_x^*`
({forward_lean (ns := TauCeti.Vortex)}`gaugeFixedAdjoint`) is its formal $`L^2` adjoint, in the
coordinates of {module}`TauCeti.Analysis.PDE.Vortex.Gauge.Fixed`.

## Main results

* {forward (full := TauCeti.Vortex.gaugeFixedOperator_gaugeFixedAdjoint)}`gaugeFixedOperator_gaugeFixedAdjoint`:
  the pointwise Weitzenböck formula for $`L_x L_x^*` at every field, with the vortex defects
  {forward_lean (ns := TauCeti.Vortex)}`equation x` appearing explicitly. In complex notation, with
  $`\varphi = \alpha / 2`, $`\eta = (\xi, \zeta)`, $`\nabla = d + a` and the complex defect
  $`E = \bar\partial_a \alpha`, it reads
  $`L_x L_x^* (\xi, \zeta) = (-\Delta \xi + |\varphi|^2 \xi + i \overline{\zeta} E, -\Delta_a \zeta + ({*i F_a} + |\varphi|^2) \zeta + i E \overline{\xi})`.
* {forward (full := TauCeti.Vortex.gaugeFixedOperator_gaugeFixedAdjoint_of_equation_eq_zero)}`gaugeFixedOperator_gaugeFixedAdjoint_of_equation_eq_zero`:
  at a point where the vortex equation holds,
  $`L_x L_x^* = (-\Delta + |\varphi|^2) \oplus (-\Delta_a + 1 / 8 + |\varphi|^2 / 2)`. Both summands
  are nonnegative Schrödinger operators, which is how the cokernel of $`L_x` is shown to vanish at a
  vortex.
* {forward (full := TauCeti.Vortex.gaugeFixedAdjoint_gaugeFixedOperator)}`gaugeFixedAdjoint_gaugeFixedOperator`:
  the pointwise Weitzenböck formula for $`L_x^* L_x` at every field. In complex notation, with
  {forward_lean (ns := TauCeti.Vortex)}`κ = curvature x z` and the holomorphic derivative
  $`\partial_a \varphi`, it reads
  $`L_x^* L_x (\xi, \zeta) = ((-\Delta + |\varphi|^2) \xi + K \zeta, (-\Delta_a + \kappa + |\varphi|^2) \zeta + K^T \xi)`,
  where the real matrix $`K` is built from the components of $`2 \partial_a \varphi`; the defects
  $`\bar\partial_a \alpha` do not enter.
* {forward (full := TauCeti.Vortex.gaugeFixedAdjoint_gaugeFixedOperator_of_equation_eq_zero)}`gaugeFixedAdjoint_gaugeFixedOperator_of_equation_eq_zero`:
  at a point where the vortex equation holds, $`\kappa = |\varphi|^2 / 2 - 1 / 8` and
  $`2 \partial_a \varphi = \nabla_1 \alpha`, so the section potential is
  $`3 |\varphi|^2 / 2 - 1 / 8` and $`K` is multiplication by $`i \overline{\nabla_1 \alpha}`. Unlike
  $`L_x L_x^*`, this operator is not a sum of nonnegative Schrödinger operators, since the coupling
  $`K` has no sign; small $`|\nabla_1 \alpha|` and $`|\alpha|` close to one suffice for it to be
  coercive.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980.
* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations_,
  Comm. Math. Phys. 72 (1980), 277--292.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex
open scoped Laplacian

/-- *The Weitzenböck formula for $`L_x L_x^*`* at an arbitrary field, with the vortex defects
{forward_lean}`E = equation x z` displayed. With $`P = p^2 + q^2 = |\alpha|^2 / 4`, the connection
part is $`(-\Delta + P) \eta` plus defect couplings, while the section part is
$`-\Delta_a \zeta + (E_0 + 1 / 8 + P / 2) \zeta` plus defect couplings, where $`-\Delta_a` is the
covariant Laplacian of $`\zeta = \eta_2 + i \eta_3` for $`\nabla = d + a` and
$`E_0 + 1 / 8 - P / 2 = {*i F_a}`. In real coordinates
$`-\Delta_a \zeta = -\Delta \zeta - i (\partial_1 A_1 + \partial_2 A_2) \zeta - 2 i (A_1 \partial_1 \zeta + A_2 \partial_2 \zeta) + |A|^2 \zeta`.
-/
theorem gaugeFixedOperator_gaugeFixedAdjoint {x η : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hη : ContDiffAt ℝ 2 η z) :
    gaugeFixedOperator x (gaugeFixedAdjoint x η) z =
      !₂[-Δ (fun w ↦ η w 0) z + (x z 2 ^ 2 + x z 3 ^ 2) * η z 0 -
          η z 2 * equation x z 2 + η z 3 * equation x z 1,
        -Δ (fun w ↦ η w 1) z + (x z 2 ^ 2 + x z 3 ^ 2) * η z 1 +
          η z 2 * equation x z 1 + η z 3 * equation x z 2,
        -Δ (fun w ↦ η w 2) z +
          (equation x z 0 + 1 / 8 + (x z 2 ^ 2 + x z 3 ^ 2) / 2 + x z 0 ^ 2 + x z 1 ^ 2) *
            η z 2 +
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * η z 3 +
          2 * (x z 0 * fderiv ℝ (fun w ↦ η w 3) z 1 + x z 1 * fderiv ℝ (fun w ↦ η w 3) z I) -
          equation x z 2 * η z 0 + equation x z 1 * η z 1,
        -Δ (fun w ↦ η w 3) z +
          (equation x z 0 + 1 / 8 + (x z 2 ^ 2 + x z 3 ^ 2) / 2 + x z 0 ^ 2 + x z 1 ^ 2) *
            η z 3 -
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * η z 2 -
          2 * (x z 0 * fderiv ℝ (fun w ↦ η w 2) z 1 + x z 1 * fderiv ℝ (fun w ↦ η w 2) z I) +
          equation x z 1 * η z 0 + equation x z 2 * η z 1] := by
  have hxi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ x w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hx :)
  have hηi (i : Fin 4) : ContDiffAt ℝ 2 (fun w ↦ η w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hη :)
  have hdη (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ η w i) z :=
    (hηi i).differentiableAt (by norm_num)
  have hdd (i : Fin 4) : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ η w i)) z :=
    ((hηi i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomm (i : Fin 4) := ((hηi i).isSymmSndFDerivAt (by norm_num)).eq (1 : ℂ) I
  ext i
  fin_cases i <;>
    simp (disch := fun_prop) [
      laplacian_eq_sum_fderiv_fderiv_apply orthonormalBasisOneI (hdd _), Fin.sum_univ_two,
      fderiv_fun_sub,
      fderiv_fun_add, fderiv_fun_mul, fderiv_fun_neg,
      fderiv_clm_apply (hdd _) (differentiableAt_const _), hcomm] <;>
    ring

/-- *The Weitzenböck formula at a vortex*: where the vortex equation holds,
$`L_x L_x^* = (-\Delta + P) \oplus (-\Delta_a + 1 / 8 + P / 2)` with
$`P = p^2 + q^2 = |\alpha|^2 / 4`. The section part is displayed in real coordinates as in
{name}`gaugeFixedOperator_gaugeFixedAdjoint`. -/
theorem gaugeFixedOperator_gaugeFixedAdjoint_of_equation_eq_zero
    {x η : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hη : ContDiffAt ℝ 2 η z) (hsol : equation x z = 0) :
    gaugeFixedOperator x (gaugeFixedAdjoint x η) z =
      !₂[-Δ (fun w ↦ η w 0) z + (x z 2 ^ 2 + x z 3 ^ 2) * η z 0,
        -Δ (fun w ↦ η w 1) z + (x z 2 ^ 2 + x z 3 ^ 2) * η z 1,
        -Δ (fun w ↦ η w 2) z +
          (1 / 8 + (x z 2 ^ 2 + x z 3 ^ 2) / 2 + x z 0 ^ 2 + x z 1 ^ 2) * η z 2 +
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * η z 3 +
          2 * (x z 0 * fderiv ℝ (fun w ↦ η w 3) z 1 + x z 1 * fderiv ℝ (fun w ↦ η w 3) z I),
        -Δ (fun w ↦ η w 3) z +
          (1 / 8 + (x z 2 ^ 2 + x z 3 ^ 2) / 2 + x z 0 ^ 2 + x z 1 ^ 2) * η z 3 -
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * η z 2 -
          2 * (x z 0 * fderiv ℝ (fun w ↦ η w 2) z 1 + x z 1 * fderiv ℝ (fun w ↦ η w 2) z I)] := by
  rw [gaugeFixedOperator_gaugeFixedAdjoint hx hη]
  ext i
  fin_cases i <;> simp [hsol]

/-- *The Weitzenböck formula for $`L_x^* L_x`* at an arbitrary field. With
$`P = p^2 + q^2 = |\alpha|^2 / 4` and {forward_lean}`κ = curvature x z`, so that
$`F_a = i \kappa ds \land dt`, the connection part is $`(-\Delta + P) \xi` and the section part is
$`-\Delta_a \zeta + (\kappa + P) \zeta`, with the covariant Laplacian $`-\Delta_a` of
$`\zeta = y_2 + i y_3` displayed in real coordinates as in
{name}`gaugeFixedOperator_gaugeFixedAdjoint`. The two parts are coupled at order zero through the
real coefficients $`d + i c = \nabla_1 \varphi - i \nabla_2 \varphi` of the holomorphic derivative
$`2 \partial_a \varphi` of $`\varphi = \alpha / 2`, and the defects $`\bar\partial_a \alpha` do not
appear. -/
theorem gaugeFixedAdjoint_gaugeFixedOperator {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hy : ContDiffAt ℝ 2 y z) :
    gaugeFixedAdjoint x (gaugeFixedOperator x y) z =
      !₂[-Δ (fun w ↦ y w 0) z + (x z 2 ^ 2 + x z 3 ^ 2) * y z 0 +
          (x z 0 * x z 2 + x z 1 * x z 3 - fderiv ℝ (fun w ↦ x w 2) z I +
            fderiv ℝ (fun w ↦ x w 3) z 1) * y z 2 -
          (x z 1 * x z 2 - x z 0 * x z 3 + fderiv ℝ (fun w ↦ x w 2) z 1 +
            fderiv ℝ (fun w ↦ x w 3) z I) * y z 3,
        -Δ (fun w ↦ y w 1) z + (x z 2 ^ 2 + x z 3 ^ 2) * y z 1 +
          (x z 1 * x z 2 - x z 0 * x z 3 + fderiv ℝ (fun w ↦ x w 2) z 1 +
            fderiv ℝ (fun w ↦ x w 3) z I) * y z 2 +
          (x z 0 * x z 2 + x z 1 * x z 3 - fderiv ℝ (fun w ↦ x w 2) z I +
            fderiv ℝ (fun w ↦ x w 3) z 1) * y z 3,
        -Δ (fun w ↦ y w 2) z +
          (curvature x z + x z 2 ^ 2 + x z 3 ^ 2 + x z 0 ^ 2 + x z 1 ^ 2) * y z 2 +
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * y z 3 +
          2 * (x z 0 * fderiv ℝ (fun w ↦ y w 3) z 1 + x z 1 * fderiv ℝ (fun w ↦ y w 3) z I) +
          (x z 0 * x z 2 + x z 1 * x z 3 - fderiv ℝ (fun w ↦ x w 2) z I +
            fderiv ℝ (fun w ↦ x w 3) z 1) * y z 0 +
          (x z 1 * x z 2 - x z 0 * x z 3 + fderiv ℝ (fun w ↦ x w 2) z 1 +
            fderiv ℝ (fun w ↦ x w 3) z I) * y z 1,
        -Δ (fun w ↦ y w 3) z +
          (curvature x z + x z 2 ^ 2 + x z 3 ^ 2 + x z 0 ^ 2 + x z 1 ^ 2) * y z 3 -
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * y z 2 -
          2 * (x z 0 * fderiv ℝ (fun w ↦ y w 2) z 1 + x z 1 * fderiv ℝ (fun w ↦ y w 2) z I) -
          (x z 1 * x z 2 - x z 0 * x z 3 + fderiv ℝ (fun w ↦ x w 2) z 1 +
            fderiv ℝ (fun w ↦ x w 3) z I) * y z 0 +
          (x z 0 * x z 2 + x z 1 * x z 3 - fderiv ℝ (fun w ↦ x w 2) z I +
            fderiv ℝ (fun w ↦ x w 3) z 1) * y z 1] := by
  have hxi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ x w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hx :)
  have hyi (i : Fin 4) : ContDiffAt ℝ 2 (fun w ↦ y w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hy :)
  have hdy (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ y w i) z :=
    (hyi i).differentiableAt (by norm_num)
  have hdd (i : Fin 4) : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ y w i)) z :=
    ((hyi i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomm (i : Fin 4) := ((hyi i).isSymmSndFDerivAt (by norm_num)).eq (1 : ℂ) I
  ext i
  fin_cases i <;>
    simp (disch := fun_prop) [curvature_apply,
      laplacian_eq_sum_fderiv_fderiv_apply orthonormalBasisOneI (hdd _), Fin.sum_univ_two,
      fderiv_fun_sub, fderiv_fun_add, fderiv_fun_mul,
      fderiv_clm_apply (hdd _) (differentiableAt_const _), hcomm] <;>
    ring

/-- *The Weitzenböck formula for $`L_x^* L_x` at a vortex.* Where the vortex equation holds, the
curvature is $`\kappa = P / 2 - 1 / 8` and $`\bar\partial_a \alpha = 0`, so the section potential is
$`3 P / 2 - 1 / 8` and the coupling coefficients are the components of $`\nabla_1 \alpha`
({lean}`covariantDerivative x z 1`). With $`P = p^2 + q^2 = |\alpha|^2 / 4`, in complex notation
$`L_x^* L_x (\xi, \zeta) = ((-\Delta + P) \xi + K \zeta, (-\Delta_a + 3 P / 2 - 1 / 8) \zeta + K^T \xi)`,
where $`K` is the real $`2 \times 2` matrix of multiplication by $`i \overline{\nabla_1 \alpha}`. At
the vacuum, $`P = 1 / 4` and $`\nabla\alpha = 0`, this is $`L_0^* L_0 = -\Delta + 1 / 4`. -/
theorem gaugeFixedAdjoint_gaugeFixedOperator_of_equation_eq_zero
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hy : ContDiffAt ℝ 2 y z) (hsol : equation x z = 0) :
    gaugeFixedAdjoint x (gaugeFixedOperator x y) z =
      !₂[-Δ (fun w ↦ y w 0) z + (x z 2 ^ 2 + x z 3 ^ 2) * y z 0 +
          (covariantDerivative x z 1).im * y z 2 - (covariantDerivative x z 1).re * y z 3,
        -Δ (fun w ↦ y w 1) z + (x z 2 ^ 2 + x z 3 ^ 2) * y z 1 +
          (covariantDerivative x z 1).re * y z 2 + (covariantDerivative x z 1).im * y z 3,
        -Δ (fun w ↦ y w 2) z +
          (3 * (x z 2 ^ 2 + x z 3 ^ 2) / 2 - 1 / 8 + x z 0 ^ 2 + x z 1 ^ 2) * y z 2 +
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * y z 3 +
          2 * (x z 0 * fderiv ℝ (fun w ↦ y w 3) z 1 + x z 1 * fderiv ℝ (fun w ↦ y w 3) z I) +
          (covariantDerivative x z 1).im * y z 0 + (covariantDerivative x z 1).re * y z 1,
        -Δ (fun w ↦ y w 3) z +
          (3 * (x z 2 ^ 2 + x z 3 ^ 2) / 2 - 1 / 8 + x z 0 ^ 2 + x z 1 ^ 2) * y z 3 -
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * y z 2 -
          2 * (x z 0 * fderiv ℝ (fun w ↦ y w 2) z 1 + x z 1 * fderiv ℝ (fun w ↦ y w 2) z I) -
          (covariantDerivative x z 1).re * y z 0 + (covariantDerivative x z 1).im * y z 1] := by
  have h₁ := congrArg (· 1) hsol
  have h₂ := congrArg (· 2) hsol
  simp only [equation_apply_one, equation_apply_two, PiLp.zero_apply] at h₁ h₂
  have hκ := curvature_eq_of_equation_eq_zero hsol
  rw [gaugeFixedAdjoint_gaugeFixedOperator hx hy, covariantDerivative_one_eq hx]
  ext i
  fin_cases i <;> simp [curvature_apply]
  · linear_combination (-y z 2) * h₂ + y z 3 * h₁
  · linear_combination (-y z 3) * h₂ - y z 2 * h₁
  · linear_combination y z 2 * hκ - y z 0 * h₂ - y z 1 * h₁
  · linear_combination y z 3 * hκ + y z 0 * h₁ - y z 1 * h₂

end TauCeti.Vortex
