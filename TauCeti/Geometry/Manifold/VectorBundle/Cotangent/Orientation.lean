/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.Orientation.Comap
public import TauCeti.Topology.VectorBundle.Orientation.LocalSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# The orientation of the cotangent bundle of an oriented Riemannian manifold

A Riemannian metric on a manifold $`M` identifies each cotangent space with the tangent space: the
Riesz isomorphism $`T^*_xM \simeq T_xM`, $`p \mapsto p^\sharp`
({name}`Riemannian.Tensor.rieszDual`), sends a covector to the vector that represents it for the
inner product, and its inverse is the metric dual $`v \mapsto v^\flat = \langle v, \cdot \rangle`.
Both are continuous on total spaces ({forward}`TauCeti.CotangentBundle.continuous_rieszDual`,
{forward}`TauCeti.CotangentBundle.continuous_rieszDual_symm`): the metric dual is the continuous
metric $`\operatorname{innerSL}(\mathbb{R})` applied to the vector, and a continuous family of
fibrewise linear isomorphisms of finite rank has a continuous inverse
({name}`TauCeti.continuous_bundle_symm`). So the Riesz isomorphisms form an isomorphism of vector
bundles $`T^*M \simeq TM`.

An orientation of $`M`, that is, of its tangent bundle, therefore transports to an orientation of
the cotangent bundle ({forward}`TauCeti.CotangentBundle.orientation`, through
{name}`TauCeti.VectorBundleOrientation.comap`): the cotangent space at $`x` is oriented so that
$`p \mapsto p^\sharp` carries its orientation to that of $`T_xM`
({forward}`TauCeti.CotangentBundle.map_orientation_apply`). Conversely an orientation of the
cotangent bundle transports along the metric duals to one of the tangent bundle, so the cotangent
bundle is orientable exactly when $`M` is
({forward}`TauCeti.CotangentBundle.nonempty_vectorBundleOrientation_iff`). An oriented cotangent
bundle has a Thom class, and so a Thom isomorphism with integral coefficients.

Whether or not $`M` is orientable, the Riesz isomorphisms identify the orientation local system
$`o(TM)` of the tangent bundle with the orientation local system $`o(T\cdot M)` of the cotangent
bundle ({forward}`TauCeti.CotangentBundle.signLocalSystemIso`, through
{name}`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). So homology twisted by
$`o(T\cdot M)`, the coefficients of the Thom isomorphism of a nonorientable cotangent bundle, is
homology twisted by $`o(TM)`.

## Main definitions

* {forward}`TauCeti.CotangentBundle.orientation`: the orientation of $`T\cdot M` transported from an
  orientation of $`M` along the Riesz isomorphisms.
* {forward}`TauCeti.CotangentBundle.signLocalSystemIso`: the isomorphism $`o(TM) \cong o(T^*M)` of
  orientation local systems induced by the Riesz isomorphisms.

## Main results

* {forward}`TauCeti.CotangentBundle.continuous_rieszDual`,
  {forward}`TauCeti.CotangentBundle.continuous_rieszDual_symm`: the Riesz isomorphisms and their
  inverses are continuous on total spaces.
* {forward}`TauCeti.CotangentBundle.map_orientation_apply`: the Riesz isomorphism carries the
  orientation of $`T^*_xM` to that of $`T_xM`.
* {forward}`TauCeti.CotangentBundle.nonempty_vectorBundleOrientation_iff`: the cotangent bundle is
  orientable exactly when the tangent bundle is.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (the musical isomorphisms).
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (orientations of vector bundles).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]

/-- *The metric dual is continuous.* The map $`v \mapsto v^\flat = \langle v, \cdot \rangle` from
the tangent bundle to the cotangent bundle, the inverse of the Riesz isomorphisms, is continuous on
total spaces. -/
theorem continuous_rieszDual_symm :
    Continuous fun v : TangentBundle I M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) v.proj
      ((Riemannian.Tensor.rieszDual (I := I) v.proj).symm.toContinuousLinearEquiv v.snd) := by
  -- The metric dual of `v` is `innerSL ℝ v`, the metric applied to `v`.
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Riemannian.Tensor.rieszDual_symm_apply]
  exact ((IsContMDiffRiemannianBundle.contMDiff_innerSL (I := I) (n := 0)
    (V := fun x : M ↦ TangentSpace I x)).continuous.comp
      (FiberBundle.continuous_proj E (TangentSpace I))).clm_bundle_apply continuous_id

/-- *The Riesz isomorphism is continuous.* The map $`p \mapsto p^\sharp` from the cotangent bundle
to the tangent bundle, sending a covector to the vector representing it for the metric, is
continuous on total spaces. -/
theorem continuous_rieszDual :
    Continuous fun z : CotangentBundle I M ↦ TotalSpace.mk' E (E := TangentSpace I) z.proj
      ((Riemannian.Tensor.rieszDual (I := I) z.proj).toContinuousLinearEquiv z.snd) := by
  have := continuous_bundle_symm (F₁ := E) (F₂ := E →L[ℝ] ℝ) (E₁ := TangentSpace I)
    (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
    (fun x ↦ (Riemannian.Tensor.rieszDual (I := I) x).symm.toContinuousLinearEquiv)
    continuous_rieszDual_symm
  simpa using this

variable {ι : Type*} [Fintype ι]

variable (I) in
/-- *The orientation of the cotangent bundle of an oriented Riemannian manifold.* An orientation of
the tangent bundle transports along the Riesz isomorphisms $`T^*_xM \simeq T_xM`,
$`p \mapsto p^\sharp`, of the metric to an orientation of the cotangent bundle: the cotangent space
at $`x` is oriented as the pull-back of the orientation of $`T_xM`. -/
def orientation (hι : Fintype.card ι = finrank ℝ E)
    (o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι) :
    VectorBundleOrientation (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ι :=
  o.comap (g := ContinuousMap.id M)
    (φ := fun x ↦ (Riemannian.Tensor.rieszDual (I := I) x).toContinuousLinearEquiv)
    (by rw [ContinuousLinearMap.dual_finrank_eq, hι]) continuous_rieszDual

/-- The cotangent space at {lean}`x` is oriented as the pull-back of the orientation of $`T_xM`
along the Riesz isomorphism $`p \mapsto p^\sharp`. -/
theorem orientation_apply (hι : Fintype.card ι = finrank ℝ E)
    (o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι) (x : M) :
    orientation I hι o x =
      Orientation.map ι (Riemannian.Tensor.rieszDual (I := I) x).symm.toLinearEquiv (o x) :=
  VectorBundleOrientation.comap_apply (g := ContinuousMap.id M)
    (φ := fun x ↦ (Riemannian.Tensor.rieszDual (I := I) x).toContinuousLinearEquiv) _ o
    continuous_rieszDual x

/-- The Riesz isomorphism $`p \mapsto p^\sharp` carries the orientation of $`T^*_xM` to that of
$`T_xM`. -/
@[simp]
theorem map_orientation_apply (hι : Fintype.card ι = finrank ℝ E)
    (o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι) (x : M) :
    Orientation.map ι (Riemannian.Tensor.rieszDual (I := I) x).toLinearEquiv
      (orientation I hι o x) = o x :=
  VectorBundleOrientation.map_comap_apply (g := ContinuousMap.id M)
    (φ := fun x ↦ (Riemannian.Tensor.rieszDual (I := I) x).toContinuousLinearEquiv) _ o
    continuous_rieszDual x

/-- *The cotangent bundle is orientable exactly when the tangent bundle is.* The Riesz isomorphisms
$`p \mapsto p^\sharp` of the metric carry orientations of the tangent bundle to orientations of the
cotangent bundle ({name}`TauCeti.CotangentBundle.orientation`), and their inverses, the metric duals
$`v \mapsto v^\flat`, carry orientations of the cotangent bundle back. -/
theorem nonempty_vectorBundleOrientation_iff (hι : Fintype.card ι = finrank ℝ E) :
    Nonempty (VectorBundleOrientation (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ι) ↔
      Nonempty (VectorBundleOrientation E (TangentSpace I : M → Type _) ι) :=
  ⟨fun ⟨o⟩ ↦ ⟨o.comap (g := ContinuousMap.id M)
      (φ := fun x ↦ (Riemannian.Tensor.rieszDual (I := I) x).symm.toContinuousLinearEquiv) hι
      continuous_rieszDual_symm⟩,
    fun ⟨o⟩ ↦ ⟨orientation I hι o⟩⟩

variable (I) in
/-- *The orientation local systems of $`TM` and $`T\cdot M` agree.* The Riesz isomorphisms
$`p \mapsto p^\sharp` carry the orientations of $`T^*_xM` to those of $`T_xM`, continuously in $`x`,
so they identify the orientation local system $`o(TM)` of the tangent bundle with the orientation
local system $`o(T\cdot M)` of the cotangent bundle: a sign function on the orientations of $`T_xM`
is read on an orientation of $`T^*_xM` at its image under $`p \mapsto p^\sharp`
({forward}`TauCeti.CotangentBundle.signLocalSystemFiberEquiv_signLocalSystemIso_hom_app_apply`). -/
def signLocalSystemIso (R : Type*) [Ring R] (hι : Fintype.card ι = finrank ℝ E) :
    VectorBundleOrientationCover.signLocalSystem E (TangentSpace I : M → Type _) R hι ≅
      VectorBundleOrientationCover.signLocalSystem (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) R
        (hι.trans ContinuousLinearMap.dual_finrank_eq.symm) :=
  VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise (F' := E →L[ℝ] ℝ)
    (E' := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
    (φ := fun x ↦ (Riemannian.Tensor.rieszDual (I := I) x).toContinuousLinearEquiv) R hι
    (hι.trans ContinuousLinearMap.dual_finrank_eq.symm) continuous_rieszDual

open VectorBundleOrientationCover in
/-- The isomorphism $`o(TM) \cong o(T^*M)` reads a sign function on the orientations of $`T_xM` at
an orientation {lean}`o` of $`T^*_xM` as its value at the image of {lean}`o` under the Riesz
isomorphism $`p \mapsto p^\sharp`. -/
@[simp]
theorem signLocalSystemFiberEquiv_signLocalSystemIso_hom_app_apply (R : Type*) [Ring R]
    (hι : Fintype.card ι = finrank ℝ E) {x : M}
    (o : Orientation ℝ (TangentSpace I x →L[ℝ] ℝ) ι)
    (f : (signLocalSystem E (TangentSpace I : M → Type _) R hι).obj (FundamentalGroupoid.mk x)) :
    signLocalSystemFiberEquiv (hι.trans ContinuousLinearMap.dual_finrank_eq.symm) o
        ((signLocalSystemIso I R hι).hom.app (FundamentalGroupoid.mk x) f) =
      signLocalSystemFiberEquiv hι
        (Orientation.map ι (Riemannian.Tensor.rieszDual (I := I) x).toLinearEquiv o) f := by
  rw [signLocalSystemFiberEquiv_apply, signLocalSystemFiberEquiv_apply, signLocalSystemIso,
    signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_hom_app_apply]
  -- The Riesz isomorphism as a continuous linear equivalence has the same underlying linear
  -- equivalence.
  have h : (Riemannian.Tensor.rieszDual (I := I) x).toContinuousLinearEquiv.toLinearEquiv =
      (Riemannian.Tensor.rieszDual (I := I) x).toLinearEquiv :=
    LinearEquiv.ext fun _ ↦ by simp
  rw [h]

end CotangentBundle

end TauCeti
