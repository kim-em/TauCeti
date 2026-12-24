/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import TauCeti.Geometry.Symplectic.Cotangent.Fiberwise
public import TauCeti.Geometry.Symplectic.Liouville.Plane
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Liouville vector fields

A vector field $`Z` on a manifold carrying a two-form $`\omega` is a *Liouville vector field* when
$`L_Z \omega = \omega`. For a closed form, Cartan's formula
$`L_Z \omega = \iota_Z d\omega + d(\iota_Z \omega)` shows that this holds exactly when
$`\iota_Z \omega` is a primitive of $`\omega`
({forward}`TauCeti.isLiouvilleVectorField_iff_mextDeriv_interior_eq`). In particular, if $`\lambda`
is a primitive of $`\omega` and $`\iota_Z \omega = \lambda`, then $`Z` is a Liouville vector field
({forward}`TauCeti.isLiouvilleVectorField_mextDeriv_of_interior_eq`). This is the Liouville field of
the primitive $`\lambda`, the kind of vector field used to define Liouville domains and
hypersurfaces of contact type. On a normed space the same characterization is stated with the flat
exterior derivative ({forward}`TauCeti.isLiouvilleVectorField_extDeriv_iff`).

The converse fails for a fixed primitive: a Liouville vector field $`Z` only determines its own
primitive $`\iota_Z \omega`, which need not be the given one. On the plane, with $`\lambda = x\, dy`
and $`\omega = d\lambda = dx \land dy`, the field $`Z = x \partial_x + \partial_y` is a Liouville
vector field, but $`\iota_Z \omega = \lambda - dx`
({forward}`Prod.isLiouvilleVectorField_extDeriv_realPlaneXDy`,
{name}`Prod.curryLeft_extDeriv_realPlaneXDy`). In cotangent notation, with $`(x, y) = (p, q)`, this
is $`\lambda = p\, dq` and $`Z = p \partial_p + \partial_q`.

On the linear cotangent space, with the tautological form $`\lambda = p\, dq` and the canonical
symplectic form $`-d\lambda`, the radial field $`p \partial_p` is the Liouville field of the
primitive $`-\lambda` ({forward}`TauCeti.isLiouvilleVectorField_cotangentLiouvilleField`).

## Main declarations

* {forward}`TauCeti.IsLiouvilleVectorField`: the property $`L_Z \omega = \omega`.
* {forward}`TauCeti.isLiouvilleVectorField_iff_mextDeriv_interior_eq`: for a closed form, $`Z` is a
  Liouville vector field exactly when $`d(\iota_Z \omega) = \omega`.
* {forward}`TauCeti.isLiouvilleVectorField_mextDeriv_of_interior_eq`: $`\iota_Z d\lambda = \lambda`
  implies $`L_Z d\lambda = d\lambda`.
* {forward}`TauCeti.mlieDerivForm_apply_eq_self_of_eventually_interior_eq`: if $`\omega` is closed
  and $`\iota_Z \omega` is a primitive of $`\omega` near a point, then $`L_Z \omega = \omega` at
  that point.
* {forward}`TauCeti.mlieDerivForm_apply_eq_self_of_isOpen`: if $`d\alpha = \omega` and
  $`\iota_Z \omega = \alpha` on an open set, then $`L_Z \omega = \omega` at each point of it where
  $`Z` is differentiable.
* {forward}`TauCeti.mlieDerivForm_eq_self_of_interior_eq`: $`\iota_Z d\lambda = \lambda` implies
  $`L_Z \lambda = \lambda`.
* {forward}`TauCeti.isLiouvilleVectorField_extDeriv_iff`: the characterization on a normed space.
* {forward}`TauCeti.isLiouvilleVectorField_cotangentLiouvilleField`: the radial field of the linear
  cotangent space.
* {forward}`Prod.isLiouvilleVectorField_extDeriv_realPlaneXDy`,
  {name}`Prod.curryLeft_extDeriv_realPlaneXDy_ne`: a Liouville vector field of $`d(x\, dy)` that is
  not the Liouville field of $`x\, dy`.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Chapter 3 (Liouville vector fields and hypersurfaces of contact type).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A vector field {lean}`Z` is a *Liouville vector field* for a two-form {lean}`ω` when the Lie
derivative of {lean}`ω` along {lean}`Z` is {lean}`ω` itself, $`L_Z \omega = \omega`. -/
def IsLiouvilleVectorField (ω : RoughForm I M ℝ 2) (Z : (x : M) → TangentSpace I x) : Prop :=
  mlieDerivForm Z ω = ω

/-- The defining characterization of a Liouville vector field. -/
theorem isLiouvilleVectorField_iff {ω : RoughForm I M ℝ 2} {Z : (x : M) → TangentSpace I x} :
    IsLiouvilleVectorField ω Z ↔ mlieDerivForm Z ω = ω :=
  Iff.rfl

/-- For a differentiable closed two-form {lean}`ω` and a differentiable vector field {lean}`Z`,
{lean}`Z` is a Liouville vector field exactly when $`\iota_Z \omega` is a primitive of {lean}`ω`. -/
theorem isLiouvilleVectorField_iff_mextDeriv_interior_eq [IsManifold I 1 M]
    {ω : RoughForm I M ℝ 2} {Z : (x : M) → TangentSpace I x}
    (hω : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (ω y)))
    (hZ : MDifferentiable I I.tangent (fun y ↦ (Z y : TangentBundle I M)))
    (hdω : mextDeriv ω = 0) :
    IsLiouvilleVectorField ω Z ↔ mextDeriv (ω.interior Z) = ω := by
  rw [isLiouvilleVectorField_iff, mlieDerivForm_eq_mextDeriv_interior hω hZ hdω]

/-- For a $`C^2` one-form {lean}`α` and a differentiable vector field {lean}`Z`, {lean}`Z` is a
Liouville vector field of $`d\alpha` exactly when $`\iota_Z d\alpha` is again a primitive of
$`d\alpha`. -/
theorem isLiouvilleVectorField_mextDeriv_iff [IsManifold I 2 M] {α : RoughForm I M ℝ 1}
    {Z : (x : M) → TangentSpace I x} (hα : IsSmoothForm I 2 α)
    (hZ : MDifferentiable I I.tangent (fun y ↦ (Z y : TangentBundle I M))) :
    IsLiouvilleVectorField (mextDeriv α) Z ↔
      mextDeriv ((mextDeriv α).interior Z) = mextDeriv α :=
  have hα' : IsSmoothBundleForm (I := I) (F := ℝ) (V := Trivial M ℝ) 2 α :=
    (isSmoothBundleForm_def 2 α).mpr hα.contMDiff
  isLiouvilleVectorField_iff_mextDeriv_interior_eq
    (((isSmoothBundleForm_def 1 _).mp
      (isSmoothBundleForm_mextDeriv α hα' (n := 1) (by norm_num))).mdifferentiable one_ne_zero) hZ
    (mextDeriv_mextDeriv α hα')

/-- *The Liouville field of a primitive.* If {lean}`α` is a $`C^2` one-form and the differentiable
vector field {lean}`Z` satisfies $`\iota_Z d\alpha = \alpha`, then {lean}`Z` is a Liouville vector
field of $`d\alpha`.
-/
theorem isLiouvilleVectorField_mextDeriv_of_interior_eq [IsManifold I 2 M]
    {α : RoughForm I M ℝ 1} {Z : (x : M) → TangentSpace I x} (hα : IsSmoothForm I 2 α)
    (hZ : MDifferentiable I I.tangent (fun y ↦ (Z y : TangentBundle I M)))
    (h : (mextDeriv α).interior Z = α) :
    IsLiouvilleVectorField (mextDeriv α) Z := by
  rw [isLiouvilleVectorField_mextDeriv_iff hα hZ, h]

/-- *A Liouville field at a point, from a primitive near it.* Let {lean}`ω` be a two-form with
$`d\omega = 0` at {lean}`x`, and {lean}`α` a one-form with $`d\alpha = \omega` at {lean}`x`. If
$`\iota_Z \omega = \alpha` near {lean}`x`, then $`L_Z \omega = \omega` at {lean}`x`, by Cartan's
formula $`L_Z \omega = \iota_Z d\omega + d(\iota_Z \omega)`. Nothing is assumed away from a
neighbourhood of {lean}`x`, as for the Liouville field of a hypersurface of contact type. -/
theorem mlieDerivForm_apply_eq_self_of_eventually_interior_eq [IsManifold I 1 M]
    {ω : RoughForm I M ℝ 2} {α : RoughForm I M ℝ 1} {Z : (x : M) → TangentSpace I x} {x : M}
    (hω : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (ω y)) x)
    (hZ : MDifferentiableAt I I.tangent (fun y ↦ (Z y : TangentBundle I M)) x)
    (hdω : mextDeriv ω x = 0) (hdα : mextDeriv α x = ω x)
    (h : ∀ᶠ y in nhds x, ω.interior Z y = α y) :
    mlieDerivForm Z ω x = ω x := by
  rw [mlieDerivForm_eq_mextDeriv_interior_apply hω hZ hdω, mextDeriv_congr_of_eventuallyEq h, hdα]

/-- *A Liouville field on an open set.* Let {lean}`α` be a smooth one-form and {lean}`ω` a two-form
with $`d\alpha = \omega` and $`\iota_Z \omega = \alpha` on an open set {lean}`U`. If $`x \in U` and
{lean}`Z` is differentiable at {lean}`x`, then $`L_Z \omega = \omega` at {lean}`x`. The proof uses
that $`d\omega = 0` and that {lean}`ω` is differentiable near {lean}`x`, both of which follow from
$`d\alpha = \omega` on {lean}`U`. -/
theorem mlieDerivForm_apply_eq_self_of_isOpen [IsManifold I 2 M] {ω : RoughForm I M ℝ 2}
    {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x} {U : Set M} (hU : IsOpen U)
    (hdα : ∀ x ∈ U, mextDeriv α.val x = ω x) (hZα : ∀ x ∈ U, ω.interior Z x = α.val x) {x : M}
    (hx : x ∈ U) (hZ : MDifferentiableAt I I.tangent (fun y ↦ (Z y : TangentBundle I M)) x) :
    mlieDerivForm Z ω x = ω x := by
  have hdα' : ∀ᶠ y in nhds x, mextDeriv α.val y = ω y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) hdα
  have hdω : mextDeriv ω x = 0 := by
    rw [← mextDeriv_congr_of_eventuallyEq hdα', SmoothForm.mextDeriv_mextDeriv, Pi.zero_apply]
  have hω : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (ω y)) x := by
    refine (((isSmoothBundleForm_def 1 _).mp (isSmoothBundleForm_mextDeriv α.val
      α.isSmoothBundleForm (n := 1) (by simp))).mdifferentiableAt one_ne_zero).congr_of_eventuallyEq
      ?_
    filter_upwards [hdα'] with y hy
    rw [hy]
  exact mlieDerivForm_apply_eq_self_of_eventually_interior_eq hω hZ hdω (hdα x hx)
    (Filter.eventually_of_mem (hU.mem_nhds hx) hZα)

/-- *A primitive has Lie derivative equal to itself along its Liouville field.* If the
differentiable vector field {lean}`Z` satisfies $`\iota_Z d\lambda = \lambda` for a differentiable
one-form $`\lambda`, then $`L_Z \lambda = \lambda`: by Cartan's formula
$`L_Z \lambda = \iota_Z d\lambda + d(\iota_Z \lambda)`, and $`\iota_Z \lambda = d\lambda(Z, Z) = 0`.
-/
theorem mlieDerivForm_eq_self_of_interior_eq [IsManifold I 1 M] {α : RoughForm I M ℝ 1}
    {Z : (x : M) → TangentSpace I x}
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)))
    (hZ : MDifferentiable I I.tangent (fun y ↦ (Z y : TangentBundle I M)))
    (h : (mextDeriv α).interior Z = α) :
    mlieDerivForm Z α = α := by
  rw [mlieDerivForm_eq_interior_mextDeriv_add hα hZ,
    RoughForm.interior_eq_zero_of_interior_eq h, mextDeriv_zero, add_zero, h]

/-! ### Normed spaces -/

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a normed space, for a $`C^2` one-form {lean}`α` and a differentiable vector field {lean}`Z`,
{lean}`Z` is a Liouville vector field of $`d\alpha` exactly when the one-form
$`x \mapsto \iota_{Z(x)} d\alpha_x` is again a primitive of $`d\alpha`. -/
theorem isLiouvilleVectorField_extDeriv_iff {α : E → E [⋀^Fin 1]→L[ℝ] ℝ} {Z : E → E}
    (hα : ContDiff ℝ 2 α) (hZ : Differentiable ℝ Z) :
    IsLiouvilleVectorField (I := 𝓘(ℝ, E)) (extDeriv α) Z ↔
      extDeriv (fun x ↦ (extDeriv α x).curryLeft (Z x)) = extDeriv α := by
  have hd : mextDeriv (I := 𝓘(ℝ, E)) (M := E) (F := ℝ) α = extDeriv α :=
    funext (mextDeriv_eq_extDeriv α)
  have hι : (mextDeriv (I := 𝓘(ℝ, E)) (M := E) (F := ℝ) α).interior Z =
      fun x ↦ (extDeriv α x).curryLeft (Z x) := by
    rw [hd]
    exact RoughForm.interior_modelSpace Z _
  have h := isLiouvilleVectorField_mextDeriv_iff (isSmoothForm_modelSpace_iff.mpr hα)
    fun x ↦ mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr (hZ x)
  have he := funext (mextDeriv_eq_extDeriv (fun x ↦ (extDeriv α x).curryLeft (Z x)))
  rw [hι, hd] at h
  rw [h]
  exact ⟨fun h' ↦ he.symm.trans h', fun h' ↦ he.trans h'⟩

end ModelSpace

/-! ### The radial field of the linear cotangent space -/

section Cotangent

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On the linear cotangent space, the radial field $`p \partial_p` is a Liouville vector field of
the canonical symplectic form $`d(-\lambda) = -d\lambda`, as the Liouville field of its primitive
$`-\lambda`. -/
theorem isLiouvilleVectorField_cotangentLiouvilleField :
    IsLiouvilleVectorField (I := 𝓘(ℝ, V × StrongDual ℝ V)) (extDeriv (-cotangentLiouvilleForm))
      cotangentLiouvilleField :=
  (isLiouvilleVectorField_extDeriv_iff contDiff_cotangentLiouvilleForm.neg
    cotangentLiouvilleField.differentiable).mpr <| congrArg extDeriv <| funext fun x ↦
      (curryLeft_extDeriv_neg_cotangentLiouvilleForm x).trans
        (Pi.neg_apply cotangentLiouvilleForm x).symm

end Cotangent

end TauCeti

/-! ### A Liouville vector field that is not the Liouville field of a given primitive -/

namespace Prod

/-- On the plane, the vector field $`Z = x \partial_x + \partial_y` is a Liouville vector field of
$`d(x dy) = dx \land dy`, although it is not the Liouville field of the primitive $`x\, dy`
({name}`Prod.curryLeft_extDeriv_realPlaneXDy_ne`): it is the Liouville field of the primitive
$`x\, dy - dx`. -/
theorem isLiouvilleVectorField_extDeriv_realPlaneXDy :
    TauCeti.IsLiouvilleVectorField (I := 𝓘(ℝ, ℝ × ℝ)) (extDeriv realPlaneXDy)
      fun p ↦ (p.1, 1) := by
  rw [TauCeti.isLiouvilleVectorField_extDeriv_iff contDiff_realPlaneXDy
    (differentiable_fst.prodMk (differentiable_const _)), funext curryLeft_extDeriv_realPlaneXDy]
  -- Write `x dy - dx` as a linear combination of forms, so that `d` splits over it.
  have hsub : (fun x ↦ realPlaneXDy x - realPlaneDx x) =
      realPlaneXDy + (-1 : ℝ) • realPlaneDx := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply]
    module
  funext p
  rw [hsub,
    extDeriv_add ((contDiff_realPlaneXDy (n := 1)).differentiable one_ne_zero).differentiableAt
      (((contDiff_realPlaneDx (n := 1)).differentiable one_ne_zero).differentiableAt.const_smul _)]
  simp [extDeriv_smul]

end Prod
