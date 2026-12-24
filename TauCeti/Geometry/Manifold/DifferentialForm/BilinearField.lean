/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth two-forms as fields of bilinear forms

A smooth two-form $`\varphi` on a manifold is a smooth section of the bundle of alternating maps on
the tangent spaces. Covariant derivatives and divergences of tensors, such as
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic")}`CovariantDerivative.derivBilinearTensor`,
are set up instead for fields of bilinear forms $`B y : T_y M \to L T_y M \to L \mathbb{R}`. This
file shows that the field $`B(u, w) = \varphi(u, w)` is a smooth section of the bundle of bilinear
forms ({forward}`TauCeti.SmoothForm.contMDiffAt_bilinearField_of_eq`), so that the theory of
bilinear tensors applies to two-forms such as an exterior derivative $`d\theta`.

## Main results

* {forward}`TauCeti.SmoothForm.contMDiffAt_bilinearField_of_eq`: a field of bilinear forms given by
  a smooth two-form is $`C^n` for every order $`n \le \infty`.
* {forward}`TauCeti.SmoothForm.mdifferentiableAt_bilinearField_of_eq`: in particular, it is
  differentiable.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- *A field of bilinear forms given by a smooth two-form is smooth.* If $`B(u, w) = \varphi(u, w)`
for a smooth two-form {lean}`φ`, then {lean}`B` is $`C^n`, for every order $`n \le \infty`, as a
section of the bundle of bilinear forms on the tangent spaces. -/
theorem contMDiffAt_bilinearField_of_eq {n : WithTop ℕ∞} [ENat.LEInfty n]
    (φ : SmoothForm I M ℝ 2)
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : ∀ y u w, B y u w = φ.val y ![u, w]) (x : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)) x :=
  TauCeti.Manifold.contMDiffAt_bilinearField_of_apply₂ fun _ _ hU hW ↦ by
    simpa [hB] using
      (contMDiffAt_totalSpace_iff.1 (φ.contMDiffAt_eval₂ (b := id) hU hW)).2

/-- *A field of bilinear forms given by a smooth two-form is differentiable.* If
$`B(u, w) = \varphi(u, w)` for a smooth two-form {lean}`φ`, then {lean}`B` is differentiable as a
section of the bundle of bilinear forms on the tangent spaces. -/
theorem mdifferentiableAt_bilinearField_of_eq (φ : SmoothForm I M ℝ 2)
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : ∀ y u w, B y u w = φ.val y ![u, w]) (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)) x :=
  (φ.contMDiffAt_bilinearField_of_eq (n := 1) hB x).mdifferentiableAt one_ne_zero

end TauCeti.SmoothForm
