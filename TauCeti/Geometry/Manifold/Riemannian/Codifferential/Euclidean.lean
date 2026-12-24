/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The codifferential of a Euclidean space

Let $`V` be a finite-dimensional real inner product space of dimension $`n`, regarded as a manifold
with its standard Riemannian metric ({name}`riemannianMetricVectorSpace`) and the constant
orientation
{name (full := TauCeti.Manifold.Orientation.model)}`Manifold.Orientation.model` of an orientation
$`o` of $`V`. The codifferential
$`d^* = \pm \star d \star` of this oriented Riemannian manifold is the codifferential
{name}`Orientation.codifferential` of the oriented inner product space $`V`
({forward}`TauCeti.SmoothForm.codifferential_model_apply`): its Hodge star is
{name}`Orientation.formHodgeStar` applied pointwise ({name}`TauCeti.RoughForm.hodgeStar_model`), and
on the model space the exterior derivative of forms is Mathlib's {name}`extDeriv`
({name}`TauCeti.mextDeriv_eq_extDeriv`).
-/

public section

noncomputable section

open Module
open scoped Manifold

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] (o : _root_.Orientation ℝ V (Fin n)) {k l : ℕ}

/-- The codifferential of a form on {lean}`V`, for the constant orientation {lean}`o` and the
standard Riemannian metric, is the codifferential {name}`Orientation.codifferential` of the oriented
inner product space {lean}`V`. -/
theorem SmoothForm.codifferential_model_apply (hkl : k + 1 + l = n)
    (β : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) (x : V) :
    (SmoothForm.codifferential (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) hkl β).val x =
      o.codifferential (hkl.trans (Fact.out : finrank ℝ V = n).symm) β.val x := by
  have hV : finrank ℝ V = n := Fact.out
  refine Eq.trans ?_ (Orientation.codifferential_apply o _
    (by omega : l + 1 + k = finrank ℝ V) (β.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) x).symm
  rw [SmoothForm.codifferential_apply _ hkl (by omega : l + 1 + k = n)]
  simp only [Submodule.coe_smul, Pi.smul_apply, SmoothForm.coe_hodgeStar, mextDerivₗ_apply,
    RoughForm.hodgeStar_model_apply, mextDeriv_eq_extDeriv]
  rw [RoughForm.hodgeStar_model]
  -- The two sides now agree up to reading the forms on the tangent spaces `TangentSpace 𝓘(ℝ, V) y`
  -- as forms on `V`, which is definitional since `TangentSpace 𝓘(ℝ, V) y` is `V`.
  rfl

end TauCeti
