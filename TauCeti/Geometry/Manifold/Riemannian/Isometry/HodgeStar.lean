/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Analysis.InnerProductSpace.Covector
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Hodge star, codifferential and Laplacians under local isometries

Let $`\varphi : M \to N` be a map between oriented Riemannian manifolds of the same dimension $`m`
whose differential at every point preserves the Riemannian inner products and the orientations, for
instance an orientation-preserving local Riemannian isometry
({name}`TauCeti.IsLocalRiemannianIsometry`). At each point the differential is then an orientation
preserving linear isometric equivalence of tangent spaces, so all the pointwise constructions of
Riemannian geometry on forms are carried along $`\varphi`:

* the inner product of forms,
  $`\langle \varphi^* \alpha, \varphi^* \beta\rangle = \langle \alpha, \beta\rangle \circ \varphi`
  ({forward}`TauCeti.alternatingFormInner_mpullback_apply`), by
  {name}`LinearIsometryEquiv.alternatingFormInner_compContinuousLinearMap`;
* the Hodge star, $`\star \varphi^* \alpha = \varphi^* \star \alpha`
  ({forward}`TauCeti.RoughForm.hodgeStar_mpullback`,
  {forward}`TauCeti.IsLocalRiemannianIsometry.hodgeStar_mpullback`), by
  {name}`Orientation.formHodgeStar_compContinuousLinearMap`.

Since the exterior derivative commutes with pullback along smooth maps
({name}`TauCeti.SmoothForm.mextDerivₗ_mpullback`), so do the codifferential
$`d^* = \pm \star d \star` ({forward}`TauCeti.IsLocalRiemannianIsometry.codifferential_mpullback`)
and the Hodge Laplacian $`\Delta = d^* d + d d^*`
({forward}`TauCeti.IsLocalRiemannianIsometry.hodgeLaplacian_mpullback`). The latter is an instance
of a general fact: the Laplacian $`\delta D + D \delta` of a pair of operator families commutes with
pullback when each of the two families does ({name}`TauCeti.SmoothForm.laplacian_mpullback`).

The Riemannian volume form is carried along $`\varphi` as well
({name}`TauCeti.mpullback_riemannianVolumeForm_of_isOrientationPreservingAt`), so for an open
embedding $`\varphi` the change-of-variables formula for top forms transports the $`L^2` pairing of
forms:

$`\int_M \langle \varphi^* \alpha, \varphi^* \beta\rangle \operatorname{vol}_M = \int_N \langle \alpha, \beta\rangle \operatorname{vol}_N`

whenever $`\langle\alpha, \beta\rangle` is supported in the image of $`\varphi`
({forward}`TauCeti.IsLocalRiemannianIsometry.integralTopForm_inner_mpullback`). Combined with the
naturality of the operators, this compares the quadratic forms of the Hodge Laplacian, or of any
operator natural under $`\varphi`, on forms supported in a chart where the metric is a model metric.

## Main results

* {forward}`TauCeti.alternatingFormInner_mpullback_apply`: pulling back along $`\varphi` preserves
  the pointwise inner product of forms.
* {forward}`TauCeti.RoughForm.hodgeStar_mpullback`,
  {forward}`TauCeti.IsLocalRiemannianIsometry.hodgeStar_mpullback`: the Hodge star commutes with
  pullback.
* {forward}`TauCeti.IsLocalRiemannianIsometry.codifferential_mpullback`: so does the codifferential.
* {forward}`TauCeti.IsLocalRiemannianIsometry.hodgeLaplacian_mpullback`: so does the Hodge
  Laplacian.
* {forward}`TauCeti.IsLocalRiemannianIsometry.integralTopForm_inner_mpullback`: an
  orientation-preserving local isometry which is an open embedding preserves the $`L^2` pairing of
  forms.
-/

public section

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)} {o' : Manifold.Orientation J N (Fin m)}
  {φ : M → N}

/-! ### Pointwise naturality -/

section Pointwise

/-- At a point where the differential of {lean}`φ` is invertible and preserves the Riemannian inner
products, pulling back along {lean}`φ` preserves the pointwise inner product of forms:
$`\langle \varphi^* \alpha, \varphi^* \beta\rangle(x) = \langle \alpha, \beta\rangle(\varphi(x))`.
-/
theorem alternatingFormInner_mpullback_apply {x : M} (hinv : (mfderiv I J φ x).IsInvertible)
    (hinner : ∀ v w : TangentSpace I x, ⟪mfderiv I J φ x v, mfderiv I J φ x w⟫ = ⟪v, w⟫)
    (α β : RoughForm J N ℝ k) :
    alternatingFormInner (TangentSpace I x) k (mpullback I J φ α x) (mpullback I J φ β x) =
      alternatingFormInner (TangentSpace J (φ x)) k (α (φ x)) (β (φ x)) := by
  obtain ⟨D, hD⟩ := exists_linearIsometryEquiv_eq_mfderiv_of_isInvertible hinv hinner
  replace hD : D.toLinearIsometry.toContinuousLinearMap = mfderiv I J φ x :=
    ContinuousLinearMap.ext hD
  rw [mpullback_apply_eq_compContinuousLinearMapCLM, mpullback_apply_eq_compContinuousLinearMapCLM,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, ← hD]
  exact D.alternatingFormInner_compContinuousLinearMap (α (φ x)) (β (φ x))

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- At a point where the differential of {lean}`φ` preserves the Riemannian inner products and the
orientations, the Hodge star commutes with pullback along {lean}`φ`. -/
theorem RoughForm.hodgeStar_mpullback_apply {x : M} (ho : o.IsOrientationPreservingAt o' φ x)
    (hinner : ∀ v w : TangentSpace I x, ⟪mfderiv I J φ x v, mfderiv I J φ x w⟫ = ⟪v, w⟫)
    (hkl : k + l = m) (α : RoughForm J N ℝ k) :
    RoughForm.hodgeStar o hkl (mpullback I J φ α) x =
      mpullback I J φ (RoughForm.hodgeStar o' hkl α) x := by
  obtain ⟨D, hD⟩ :=
    exists_linearIsometryEquiv_eq_mfderiv_of_isInvertible ho.isInvertible_mfderiv hinner
  replace hD : D.toLinearIsometry.toContinuousLinearMap = mfderiv I J φ x :=
    ContinuousLinearMap.ext hD
  have hmap : _root_.Orientation.map (Fin m) D.toLinearEquiv (o.orientationAt x) =
      o'.orientationAt (φ x) :=
    (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o' φ x
      D.toContinuousLinearEquiv hD).1 ho
  let := o.fact_finrank_tangentSpace x
  let := o'.fact_finrank_tangentSpace (φ x)
  simp only [RoughForm.hodgeStar_apply, mpullback_apply_eq_compContinuousLinearMapCLM,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, ← hD]
  have h := (o.orientationAt x).formHodgeStar_compContinuousLinearMap D
    (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
    (hkl.trans (o'.fact_finrank_tangentSpace (φ x)).out.symm) (α (φ x))
  rw [hmap] at h
  exact h.symm

/-- If the differential of {lean}`φ` preserves the Riemannian inner products and the orientations at
every point, the Hodge star commutes with pullback along {lean}`φ`:
$`\star \varphi^* \alpha = \varphi^* \star \alpha`. -/
theorem RoughForm.hodgeStar_mpullback (ho : ∀ x, o.IsOrientationPreservingAt o' φ x)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J φ x v, mfderiv I J φ x w⟫ = ⟪v, w⟫)
    (hkl : k + l = m) (α : RoughForm J N ℝ k) :
    RoughForm.hodgeStar o hkl (mpullback I J φ α) =
      mpullback I J φ (RoughForm.hodgeStar o' hkl α) :=
  funext fun x ↦ RoughForm.hodgeStar_mpullback_apply (ho x) (hinner x) hkl α

end Pointwise

/-! ### Smooth forms along local isometries -/

namespace IsLocalRiemannianIsometry

variable [IsManifold I ∞ M] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The Hodge star commutes with pullback along an orientation-preserving local Riemannian
isometry: $`\star \varphi^* \alpha = \varphi^* \star \alpha`. -/
theorem hodgeStar_mpullback (hφ : IsLocalRiemannianIsometry I J φ)
    (ho : ∀ x, o.IsOrientationPreservingAt o' φ x) (hkl : k + l = m) (α : SmoothForm J N ℝ k) :
    SmoothForm.hodgeStar o hkl (SmoothForm.mpullback φ hφ.contMDiff α) =
      SmoothForm.mpullback φ hφ.contMDiff (SmoothForm.hodgeStar o' hkl α) :=
  Subtype.ext <| by
    simpa only [SmoothForm.coe_hodgeStar, SmoothForm.coe_mpullback] using
      RoughForm.hodgeStar_mpullback ho hφ.inner_mfderiv hkl α.val

/-- The codifferential commutes with pullback along an orientation-preserving local Riemannian
isometry: $`d^* \varphi^* \beta = \varphi^* d^* \beta`. -/
theorem codifferential_mpullback (hφ : IsLocalRiemannianIsometry I J φ)
    (ho : ∀ x, o.IsOrientationPreservingAt o' φ x) (hkl : k + 1 + l = m)
    (β : SmoothForm J N ℝ (k + 1)) :
    SmoothForm.codifferential o hkl (SmoothForm.mpullback φ hφ.contMDiff β) =
      SmoothForm.mpullback φ hφ.contMDiff (SmoothForm.codifferential o' hkl β) := by
  have hlk : l + 1 + k = m := by omega
  rw [SmoothForm.codifferential_apply o hkl hlk, SmoothForm.codifferential_apply o' hkl hlk,
    hφ.hodgeStar_mpullback ho, SmoothForm.mextDerivₗ_mpullback, hφ.hodgeStar_mpullback ho,
    map_smul]

end IsLocalRiemannianIsometry

/-! ### Laplacians -/

namespace IsLocalRiemannianIsometry

variable [IsManifold I ∞ M] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The Hodge Laplacian commutes with pullback along an orientation-preserving local Riemannian
isometry: $`\Delta \varphi^* \alpha = \varphi^* \Delta \alpha`. -/
theorem hodgeLaplacian_mpullback (hφ : IsLocalRiemannianIsometry I J φ)
    (ho : ∀ x, o.IsOrientationPreservingAt o' φ x) (hkl : k + l = m) (α : SmoothForm J N ℝ k) :
    SmoothForm.hodgeLaplacian o hkl (SmoothForm.mpullback φ hφ.contMDiff α) =
      SmoothForm.mpullback φ hφ.contMDiff (SmoothForm.hodgeLaplacian o' hkl α) := by
  rw [SmoothForm.hodgeLaplacian_def, SmoothForm.hodgeLaplacian_def]
  exact SmoothForm.laplacian_mpullback hφ.contMDiff
    (fun k α ↦ SmoothForm.mextDerivₗ_mpullback φ hφ.contMDiff k α)
    (fun hkl β ↦ hφ.codifferential_mpullback ho hkl β) hkl α

end IsLocalRiemannianIsometry

/-! ### The $`L^2` pairing -/

namespace IsLocalRiemannianIsometry

variable [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- Along an orientation-preserving local Riemannian isometry, the pointwise inner product of the
pullbacks of two forms times the Riemannian volume form is the pullback of the corresponding top
form:
$`\langle \varphi^* \alpha, \varphi^* \beta\rangle \operatorname{vol}_M = \varphi^* (\langle \alpha, \beta\rangle \operatorname{vol}_N)`.
-/
theorem alternatingFormInner_smul_riemannianVolumeForm_mpullback
    (hφ : IsLocalRiemannianIsometry I J φ) (ho : ∀ x, o.IsOrientationPreservingAt o' φ x)
    (α β : RoughForm J N ℝ k) :
    (fun x ↦ alternatingFormInner (TangentSpace I x) k (mpullback I J φ α x)
        (mpullback I J φ β x) • riemannianVolumeForm o x : RoughForm I M ℝ m) =
      mpullback I J φ (fun y ↦ alternatingFormInner (TangentSpace J y) k (α y) (β y) •
        riemannianVolumeForm o' y : RoughForm J N ℝ m) := by
  funext x
  rw [alternatingFormInner_mpullback_apply (hφ.isInvertible_mfderiv x) (hφ.inner_mfderiv x),
    ← mpullback_riemannianVolumeForm_apply_of_isOrientationPreservingAt (ho x)
      (hφ.inner_mfderiv x)]
  ext v
  simp [mpullback_apply]

/-- *An orientation-preserving local Riemannian isometry which is an open embedding preserves the
$`L^2` pairing of forms*:
$`\int_M \langle \varphi^* \alpha, \varphi^* \beta\rangle \operatorname{vol}_M = \int_N \langle \alpha, \beta\rangle \operatorname{vol}_N`,
provided the top form $`\langle\alpha, \beta\rangle \operatorname{vol}_N` is supported in the image
of {lean}`φ`. -/
theorem integralTopForm_inner_mpullback (hφ : IsLocalRiemannianIsometry I J φ)
    (hφ' : Topology.IsOpenEmbedding φ) (ho : ∀ x, o.IsOrientationPreservingAt o' φ x)
    {α β : RoughForm J N ℝ k}
    (hαβ : tsupport (α := F [⋀^Fin m]→L[ℝ] ℝ)
      (fun y ↦ alternatingFormInner (TangentSpace J y) k (α y) (β y) •
        riemannianVolumeForm o' y : RoughForm J N ℝ m) ⊆ range φ) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (mpullback I J φ α x)
        (mpullback I J φ β x) • riemannianVolumeForm o x) =
      integralTopForm o' (fun y ↦ alternatingFormInner (TangentSpace J y) k (α y) (β y) •
        riemannianVolumeForm o' y) := by
  rw [hφ.alternatingFormInner_smul_riemannianVolumeForm_mpullback ho]
  exact hφ'.integralTopForm_mpullback_of_isOrientationPreservingAt ho hαβ

end IsLocalRiemannianIsometry

end TauCeti
