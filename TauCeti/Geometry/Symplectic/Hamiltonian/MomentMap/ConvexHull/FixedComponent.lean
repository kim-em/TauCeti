/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FixedPoints
import TauCeti.Geometry.Lie.FundamentalVectorField.FixedTangentSubspace
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Submanifold
import TauCeti.Geometry.Symplectic.Manifold.Invariants.FixedLocus
import TauCeti.Topology.Algebra.ConstMulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Torus moment images of the fixed components of a subgroup

Let a torus $`G`, a compact connected commutative Lie group, act smoothly on a compact boundaryless
manifold $`M` modelled on a finite-dimensional space, preserving a nondegenerate two-form $`\sigma`,
with moment map $`\mu : M \to \mathfrak{g}^*`. Write $`M^G` for the fixed-point set of $`G`.
Atiyah's theorem {name}`TauCeti.SmoothTwoForm.IsMomentMap.range_subset_convexHull_image_fixedPoints`
places $`\mu(M)` in the convex hull of $`\mu(M^G)`. This file proves the same statement for the
fixed components of every subgroup $`S` of $`G`: if $`Z` is the connected component of the fixed set
$`M^S` through $`x`, then

$`\mu(x) \in \operatorname{conv} \mu(Z \cap M^G)`

({forward}`TauCeti.SmoothTwoForm.IsMomentMap.mem_convexHull_image_connectedComponentIn_inter_fixedPoints`).
So the image of $`Z` lies in the convex hull of the values of $`\mu` at the fixed points of $`G`
lying on $`Z` itself, rather than at all fixed points of $`G`.

The argument is Atiyah's, run on $`Z`. The group $`G` preserves a smooth Riemannian metric, the Haar
average of any metric ({name}`TauCeti.of_forall_riemannianBundle_inner_mfderiv`), so $`Z` is a
compact embedded submanifold whose tangent space at $`z` is the space $`V_z` of tangent vectors
fixed by the differentials of $`S`
({name}`TauCeti.exists_isSmoothEmbedding_connectedComponentIn_fixedPoints`), and $`V_z` is a
symplectic subspace of $`(T_z M, \sigma_z)`
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_fixedTangentSubspace`). For a generic
$`\xi`, one whose one-parameter subgroup is dense in $`G`, the component $`\mu^{\xi}` attains its
maximum on $`Z` at some $`z`. There $`d\mu^{\xi}_z = \sigma_z(\xi_M z, \cdot)` vanishes on $`V_z`
(Fermat's theorem on the manifold $`Z`). Since $`G` is commutative, $`\xi_M z` is fixed by the
differentials of $`S` ({name}`TauCeti.fundamentalVectorField_mem_fixedTangentSubspace`), so it lies
in the symplectic subspace $`V_z` and pairs to zero with all of it, hence vanishes. So $`z` is a
critical point of $`\mu^{\xi}`, which for generic $`\xi` means $`z \in M^G`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.dense_setOf_criticalPoints_eq_fixedPoints`). Every generic
direction $`\xi` is thus dominated at $`x` by a value on the compact set $`Z \cap M^G`, and the
support-function criterion {name}`IsCompact.mem_convexHull_image_of_dense` concludes.

When $`S` is the closure $`T_{\beta}` of the one-parameter subgroup of some
$`\beta \in \mathfrak{g}`, the field $`\beta_M` vanishes on $`M^{T_{\beta}}`, so the component
$`\mu^{\beta}` has zero differential there and is constant on $`Z`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.apply_apply_eq_of_isPreconnected`, in
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FixedPoints`, which needs neither
commutativity nor nondegeneracy). In that case the convex hull above lies in the affine hyperplane
$`\{\nu \mid \nu(\beta) = \mu(x)(\beta)\}`. This is the form in which the statement enters Kirwan's
description of the critical values of $`\|\mu\|^2`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.mem_convexHull_image_connectedComponentIn_inter_fixedPoints`:
  $`\mu(x) \in \operatorname{conv} \mu(Z \cap M^G)` for the connected component $`Z` of the fixed
  set of a subgroup through $`x`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_image_fixedPoints_mem_convexHull_apply_eq`:
  for $`x` fixed by $`T_{\beta}`, $`\mu(x)` lies in the convex hull of a set of values of $`\mu` on
  $`M^G` lying in the hyperplane $`\{\nu \mid \nu(\beta) = \mu(x)(\beta)\}`.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15,
  § 2 (the fixed components of subtori, and the convex hull over their fixed points).
* F. C. Kirwan, _Cohomology of Quotients in Symplectic and Algebraic Geometry_, Mathematical
  Notes 31, Princeton University Press, 1984, § 3.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable [IsMulCommutative G] [CompactSpace G] [PreconnectedSpace G] [CompactSpace M]

/-- *The torus moment image of a fixed component lies in the convex hull of its fixed points.* Let a
compact connected commutative Lie group {lean}`G` act smoothly on a compact boundaryless manifold
{lean}`M` with a nondegenerate two-form {lean}`σ` and moment map {lean}`μ`. For a subgroup {lean}`S`
of {lean}`G` preserving {lean}`σ` and a point {lean}`x` fixed by {lean}`S`, let $`Z` be the
connected component of the fixed set $`M^S` through {lean}`x`. Then $`\mu(x)` lies in the convex
hull of the values of {lean}`μ` at the points of $`Z` fixed by {lean}`G`. -/
theorem mem_convexHull_image_connectedComponentIn_inter_fixedPoints
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (S : Subgroup G) (hσS : ∀ g ∈ S, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {x : M} (hx : x ∈ MulAction.fixedPoints S M) :
    μ x ∈ convexHull ℝ
      (μ '' (connectedComponentIn (MulAction.fixedPoints S M) x ∩ MulAction.fixedPoints G M)) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ContMDiffConstSMul I' ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  set Z := connectedComponentIn (MulAction.fixedPoints S M) x with hZ
  have hxZ : x ∈ Z := mem_connectedComponentIn hx
  -- `Z` is the image of a connected component of the closed set `M^S`, so it is compact.
  have hZc : IsCompact Z := by
    rw [hZ, connectedComponentIn_eq_image hx]
    exact ((isClosed_fixedPoints_of_continuousConstSMul (M := S)).isClosedMap_subtypeVal _
      isClosed_connectedComponent).isCompact
  refine of_forall_riemannianBundle_inner_mfderiv (I := I') (M := M) I G fun hG ↦ ?_
  -- `Z` is an embedded submanifold with tangent spaces the fixed tangent subspaces of `S`.
  let L : Submodule ℝ E' := fixedTangentSubspace I' S x
  obtain ⟨C, -, hemb, hrange⟩ :=
    exists_isSmoothEmbedding_connectedComponentIn_fixedPoints (fun k : S ↦ hG k) hx (L := L) rfl
  let := C
  refine (hZc.inter_right isClosed_fixedPoints_of_continuousConstSMul).mem_convexHull_image_of_dense
    (fun ξ ↦ (h.contMDiff ξ).continuous.continuousOn)
    (dense_setOf_criticalPoints_eq_fixedPoints G h hσ) fun ξ hξ ↦ ?_
  -- For generic `ξ`, a maximum point `z` of `μ^ξ` on `Z` is a critical point of `μ^ξ`.
  obtain ⟨z, hzZ, hz⟩ := hZc.exists_isMaxOn ⟨x, hxZ⟩ (h.contMDiff ξ).continuous.continuousOn
  refine ⟨z, ⟨hzZ, ?_⟩, hz hxZ⟩
  rw [← mem_ofPred_eq.mp hξ]
  refine h.mem_criticalPoints_of_eq_zero ?_
  rw [InfinitesimalAction.fundamental_apply]
  have hzS : z ∈ MulAction.fixedPoints S M := connectedComponentIn_subset _ _ hzZ
  -- Fermat's theorem on `Z`: the differential of `μ^ξ` at `z` vanishes on the tangent space of `Z`.
  have hcrit : ⟨z, hzZ⟩ ∈ criticalPoints 𝓘(ℝ, L) ((fun y ↦ μ y ξ) ∘ (Subtype.val : Z → M)) :=
    IsMaxOn.mem_criticalPoints (s := univ) (fun y _ ↦ hz y.property)
      BoundarylessManifold.isInteriorPoint
  rw [mem_criticalPoints_iff_mfderiv_eq_zero,
    mfderiv_comp _ (h.mdifferentiableAt ξ z) (hemb.contMDiff.mdifferentiableAt (by simp))] at hcrit
  have hzero (w : TangentSpace I' z) (hw : w ∈ fixedTangentSubspace I' S z) :
      SmoothBundleForm.eval₂ σ z (fundamentalVectorField I' ξ z) w = 0 := by
    obtain ⟨u, hu⟩ := (hrange ⟨z, hzZ⟩).ge hw
    rw [← InfinitesimalAction.fundamental_apply, h.eval₂_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply, ← hu]
    exact congrArg (· u) hcrit
  -- Since `G` is commutative, `ξ_M z` lies in the fixed tangent subspace, which is symplectic, so
  -- `ξ_M z` vanishes.
  refine Submodule.disjoint_def.1 (SymplecticForm.isSymplectic_iff_disjoint.1 <|
    hσ.isSymplectic_fixedTangentSubspace (fun k : S ↦ hG k) (fun k ↦ hσS k k.property) z) _
    (fundamentalVectorField_mem_fixedTangentSubspace S hzS fun k _ ↦ by
      rw [Lie.adjointContinuousLinearMap_eq_id, ContinuousLinearMap.id_apply])
    (SymplecticForm.mem_orthogonal_iff'.2 fun w hw ↦ ?_)
  rw [IsNondegenerate.symplecticFormAt_apply]
  exact hzero w hw

/-- *Atiyah's fixed-component step.* Let a compact connected commutative Lie group {lean}`G` act
smoothly on a compact boundaryless manifold, preserving a nondegenerate two-form {lean}`σ`, with
moment map {lean}`μ`. If {lean}`x` is fixed by the closure $`T_{\beta}` of the one-parameter
subgroup of $`\beta \in \mathfrak{g}`, then $`\mu(x)` lies in the convex hull of a set $`s` of
values of {lean}`μ` at fixed points of {lean}`G`, all lying in the affine hyperplane
$`\{\nu \mid \nu(\beta) = \mu(x)(\beta)\}`. -/
theorem exists_subset_image_fixedPoints_mem_convexHull_apply_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {β : GroupLieAlgebra I G} {x : M}
    (hx : x ∈ MulAction.fixedPoints (Lie.closedOneParameterSubgroup β) M) :
    ∃ s ⊆ μ '' MulAction.fixedPoints G M, μ x ∈ convexHull ℝ s ∧ ∀ ν ∈ s, ν β = μ x β := by
  -- Take `s = μ(Z ∩ M^G)` for the component `Z` of `M^{T_β}` through `x`; `μ^β` is constant on `Z`.
  refine ⟨_, image_mono inter_subset_right,
    h.mem_convexHull_image_connectedComponentIn_inter_fixedPoints hσ _ (fun g _ ↦ hσG g) hx, ?_⟩
  rintro _ ⟨z, ⟨hzZ, -⟩, rfl⟩
  exact h.apply_apply_eq_of_isPreconnected β isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hzZ (mem_connectedComponentIn hx)

end TauCeti.SmoothTwoForm.IsMomentMap
