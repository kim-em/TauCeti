/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Inclusion
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Stabilization
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical $`\operatorname{Spin}^c` structure of a product with a line

Let $`N` be an oriented Riemannian three-manifold with a continuous unit vector field $`R`, whose
orthogonal complement $`\xi = R^\perp` is an oriented plane field, and let $`M` be a Riemannian
manifold of dimension one with a continuous unit vector field $`\partial_s`, such as a circle
$`\mathbb{R} / p\mathbb{Z}` with a metric in which its coordinate field has length one. Give
$`M \times N` the product metric. An almost complex structure $`J` on $`M \times N`, orthogonal for
the product metric, with

* $`J \partial_s = R`, and
* $`J f_1 = f_2` for every positively oriented orthonormal frame $`(R, f_1, f_2)` of $`TN`,

has a canonical $`\operatorname{Spin}^c` structure
({name}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`). This file shows that it is the
$`\operatorname{Spin}^c` structure of the plane field of $`N`
({name}`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`), pulled back along the projection
$`pr_2 : M \times N \to N` and stabilized by the line $`\mathbb{R} \partial_s`
({forward}`TauCeti.OrthonormalFrameBundle.stabilizedPullbackSndPlaneFieldSpinCStructureEquiv`).
Equality of the determinant lines alone would not identify the two $`\operatorname{Spin}^c`
structures.

The comparison of the stabilized plane-field structure with the canonical one is
{name}`TauCeti.OrthonormalFrameBundle.stabilizedPullbackPlaneFieldSpinCStructureEquiv`, for an
abstract rank-four bundle containing the pulled-back rank-three bundle orthogonally to a unit
section. Here the rank-four bundle is the tangent bundle of $`M \times N`, the unit section is
$`(\partial_s, 0)` and the pulled-back bundle $`\operatorname{pr}_2^* TN` sits in it as the vectors
$`(0, w)`, a continuous isometric inclusion orthogonal to $`(\partial_s, 0)`
({name}`TauCeti.Manifold.tangentSpaceProdInr`,
{name}`TauCeti.Manifold.continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_zero_mk`).

For $`M = S^1` and $`N = Y` a closed oriented three-manifold this identifies the canonical
$`\operatorname{Spin}^c` structure of an almost complex structure on $`S^1 \times Y` with
$`J \partial_s = R` with the stabilized pullback of a $`\operatorname{Spin}^c` structure on $`Y`:
the $`\operatorname{Spin}^c` structures of $`S^1 \times Y` relative to which the labels of the
Seiberg–Witten equations are pulled back from $`Y`.

## Main definitions

* {forward}`TauCeti.OrthonormalFrameBundle.stabilizedPullbackSndPlaneFieldSpinCStructureEquiv`: the
  equivalence of the stabilized pullback of the plane-field $`\operatorname{Spin}^c` structure of
  $`N` with the canonical $`\operatorname{Spin}^c` structure of $`J` on $`M \times N`.

## Main results

* {forward}`TauCeti.OrthonormalFrameBundle.stabilizedPullbackSndPlaneFieldSpinCStructureEquiv_toEquiv_inl`:
  the equivalence sends the point over an adapted frame $`(R, f_1, f_2)` of $`TN` to the point over
  the unitary frame $`((\partial_s, 0), (0, R), (0, f_1), (0, f_2))` of $`M \times N`.

## References

* P. B. Kronheimer and T. S. Mrowka, _Monopoles and contact structures_, Inventiones Mathematicae
  130 (1997), 209–255 (the canonical $`\operatorname{Spin}^c` structure of an oriented plane field
  and of an almost complex structure).
-/

public section

noncomputable section

open Bundle Module Manifold
open scoped InnerProductSpace TauCeti

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean space `ℝ⁴`. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

namespace OrthonormalFrameBundle

open TauCeti.Manifold

variable
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold K 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace K y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace K y)]
  (s : VectorBundleOrientation F (fun y : N ↦ TangentSpace K y) (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R : ∀ y : N, TangentSpace K y}
  (hR : Continuous fun y ↦ (⟨y, R y⟩ : TangentBundle K N)) (hR₁ : ∀ y, ‖R y‖ = 1)
  (hF : finrank ℝ F = 3)
  {T : ∀ x : M, TangentSpace I x}
  (hT : Continuous fun x ↦ (⟨x, T x⟩ : TangentBundle I M)) (hT₁ : ∀ x, ‖T x‖ = 1)
  (hEF : finrank ℝ (E × F) = 4)
  {J : ∀ p : M × N, TangentSpace (I.prod K) p ≃ₗᵢ[ℝ] TangentSpace (I.prod K) p}
  (hJ : Continuous fun v : TangentBundle (I.prod K) (M × N) ↦
    (⟨v.proj, J v.proj v.snd⟩ : TangentBundle (I.prod K) (M × N)))
  (hJ₂ : ∀ p v, J p (J p v) = -v) {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)}
  (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
    EuclideanSpace.basisFun (Fin 4) ℝ 1)
  (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
    EuclideanSpace.basisFun (Fin 4) ℝ 3)
  (hJT : ∀ p : M × N, J p (tangentSpaceProdInl p (T p.1)) = tangentSpaceProdInr p (R p.2))
  (hJι : ∀ (p : M × N) (φ : ℝ³ ≃ₗᵢ[ℝ] TangentSpace K p.2),
    φ (EuclideanSpace.single 0 1) = R p.2 → Orientation.map (Fin 3) φ.toLinearEquiv o = s p.2 →
      J p (tangentSpaceProdInr p (φ (EuclideanSpace.single 1 1))) =
        tangentSpaceProdInr p (φ (EuclideanSpace.single 2 1)))

/-- *The canonical $`\operatorname{Spin}^c` structure of $`M \times N` is the stabilized pullback of
the $`\operatorname{Spin}^c` structure of a plane field of {lean}`N`.* Let {lean}`N` be a Riemannian
three-manifold with an orientation {lean}`s` of its tangent bundle and a continuous unit vector
field {lean}`R`, and {lean}`M` a Riemannian manifold of dimension one with a continuous unit vector
field {lean}`T`. Let {lean}`J` be a continuous orthogonal almost complex structure on $`M \times N`,
for the product metric, with $`J(T, 0) = (0, R)` and $`J (0, f_1) = (0, f_2)` for every orthonormal
frame $`(R, f_1, f_2)` of $`TN` positively oriented for {lean}`s`. Then the canonical
$`\operatorname{Spin}^c` structure of {lean}`J`, for the model complex structure {lean}`J₀` with
$`J_0 e_0 = e_1` and $`J_0 e_2 = e_3`, is equivalent to the pullback along
$`pr_2 : M \times N \to N` of the $`\operatorname{Spin}^c` structure of the oriented plane field
$`R^\perp`, stabilized by the line through $`(T, 0)` with $`\operatorname{pr}_2^* TN` included as
the vectors $`(0, w)`. -/
def stabilizedPullbackSndPlaneFieldSpinCStructureEquiv :
    (SpinCStructure.stabilize (E := ⇑(ContinuousMap.snd : C(M × N, N)) *ᵖ (TangentSpace K))
        (T := fun p : M × N ↦ tangentSpaceProdInl p (T p.1))
        (ι := fun p ↦ tangentSpaceProdInr (I := I) p)
        (fun p ↦ (LinearIsometry.norm_map _ _).trans (hT₁ p.1))
        (fun p _ ↦ inner_tangentSpaceProdInl_tangentSpaceProdInr p _ _)
        hEF
        ((continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_mk_zero.comp
          (Pullback.continuous_section_comp hT continuous_fst)).congr fun p ↦
            congrArg (TotalSpace.mk p) (tangentSpaceProdInl_apply (J := K) p (T p.1)).symm)
        (continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_zero_mk.congr fun w ↦
          congrArg (TotalSpace.mk w.proj) (tangentSpaceProdInr_apply (I := I) w.proj w.snd).symm)
        ((planeFieldSpinCStructure s o hR hR₁ hF).pullback ContinuousMap.snd)).Equiv
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hEF
        (EuclideanSpace.basisFun (Fin 4) ℝ) h₀ h₂) :=
  -- The bundles and sections are given explicitly: unifying them with the expected type instead
  -- unfolds the tangent bundles of the product and of the pullback, and times out.
  stabilizedPullbackPlaneFieldSpinCStructureEquiv (F := F) (E := TangentSpace K)
    (F' := E × F) (E' := TangentSpace (I.prod K)) s o hR hR₁ hF ContinuousMap.snd
    (R' := fun p ↦ R p.2) (T := fun p : M × N ↦ tangentSpaceProdInl p (T p.1))
    (ι := fun p ↦ tangentSpaceProdInr (I := I) p)
    (Pullback.continuous_section_comp hR (ContinuousMap.snd : C(M × N, N)).continuous)
    (fun p ↦ hR₁ p.2) (fun _ ↦ rfl) hJ hJ₂ hJ₀ hEF h₀ h₂ _ _ _ _ hJT
    (fun p φ h₀ hs ↦ hJι p φ h₀ (by rwa [VectorBundleOrientation.pullback_apply] at hs))

/-- The equivalence {name}`stabilizedPullbackSndPlaneFieldSpinCStructureEquiv` sends the point
$`[[q, 1], 1]`, for an adapted frame $`q = (R, f_1, f_2)` of $`TN` at {lean}`p.2` read as an adapted
frame of $`\operatorname{pr}_2^* TN` at {lean}`p`, to the point $`[q', 1]` of the canonical
$`\operatorname{Spin}^c` structure over the stabilized unitary frame
$`q' = ((T, 0), (0, R), (0, f_1), (0, f_2))`. -/
-- Not `@[simp]`, as for `stabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl`.
theorem stabilizedPullbackSndPlaneFieldSpinCStructureEquiv_toEquiv_inl (p : M × N)
    (q : (planeFieldFrameLift (s.pullback ContinuousMap.snd) o
      (Pullback.continuous_section_comp hR (ContinuousMap.snd : C(M × N, N)).continuous)
      (fun p ↦ hR₁ p.2) hF).P p) :
    (stabilizedPullbackSndPlaneFieldSpinCStructureEquiv s o hR hR₁ hF hT hT₁ hEF hJ hJ₂ hJ₀ h₀ h₂
        hJT hJι).toEquiv p
        (PrincipalBundle.Extend.inl
          (P := ((planeFieldSpinCStructure s o hR hR₁ hF).pullback ContinuousMap.snd).P)
          (b := p) (realCliffordSpinCFirstInclusion 3)
          (continuous_realCliffordSpinCFirstInclusion 3)
          (planeFieldSpinCStructureInl s o hR hR₁ hF
            ((planeFieldFrameLiftPullbackEquiv s o hR hR₁ hF ContinuousMap.snd
              (Pullback.continuous_section_comp hR (ContinuousMap.snd : C(M × N, N)).continuous)
              (fun p ↦ hR₁ p.2) (fun _ ↦ rfl)).toEquiv p q))) =
      canonicalSpinCStructureInl hJ hJ₂ hJ₀ hEF _ h₀ h₂
        (stabilizedPlaneFieldUnitaryFrame (E' := TangentSpace (I.prod K))
          (T := fun p : M × N ↦ tangentSpaceProdInl p (T p.1))
          (ι := fun p ↦ tangentSpaceProdInr (I := I) p) (s.pullback ContinuousMap.snd) o
          (Pullback.continuous_section_comp hR (ContinuousMap.snd : C(M × N, N)).continuous)
          (fun p ↦ hR₁ p.2) hF hJ hJ₂ hJ₀ hEF h₀ h₂
          (fun p ↦ (LinearIsometry.norm_map _ _).trans (hT₁ p.1))
          (fun p _ ↦ inner_tangentSpaceProdInl_tangentSpaceProdInr p _ _) hJT
          (fun p φ h₀ hs ↦ hJι p φ h₀ (by rwa [VectorBundleOrientation.pullback_apply] at hs)) q) :=
  stabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl (F := F) (E := TangentSpace K)
    (F' := E × F) (E' := TangentSpace (I.prod K)) s o hR hR₁ hF ContinuousMap.snd
    (R' := fun p ↦ R p.2) (T := fun p : M × N ↦ tangentSpaceProdInl p (T p.1))
    (ι := fun p ↦ tangentSpaceProdInr (I := I) p) _ _ _ hJ hJ₂ hJ₀ hEF h₀ h₂ _ _ _ _ hJT _ p q

end OrthonormalFrameBundle

end TauCeti
