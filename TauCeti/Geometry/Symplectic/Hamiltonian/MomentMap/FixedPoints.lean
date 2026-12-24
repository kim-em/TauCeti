/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Critical
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Components
public import TauCeti.Geometry.Lie.Subgroup.OneParameter
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Topology.LocallyConstant.ConnectedComponents
import scripts.DocRoles

set_option doc.verso true

/-!
# Moment maps on the fixed-point set

Let a Lie group $`G` act smoothly on a manifold $`M` with a two-form $`\sigma`, and let
$`\mu : M \to \mathfrak{g}^*` be a moment map, so that $`d\mu^{\xi} = \iota_{\xi_M} \sigma` for
every component $`\mu^{\xi} = \langle\mu, \xi\rangle`. At a point $`x` of the fixed-point set $`M^G`
every fundamental vector field $`\xi_M` vanishes, so every component of $`\mu` is critical at $`x`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.fixedPoints_subset_criticalPoints`). For a nondegenerate
$`\sigma` and a generator $`\xi` of a dense one-parameter subgroup this inclusion is an equality
({name}`TauCeti.SmoothTwoForm.IsMomentMap.criticalPoints_eq_fixedPoints_of_eq_top`).

If the action preserves a smooth Riemannian metric, for instance if $`G` is compact, the fixed-point
set is an embedded submanifold, possibly with components of different dimensions, and a function
whose differential vanishes along it is locally constant on it
({name}`TauCeti.isLocallyConstant_domRestrict_fixedPoints`). Hence:

* if the action preserves a smooth Riemannian metric, every component $`\mu^{\xi}` is locally
  constant on $`M^G`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isLocallyConstant_domRestrict_fixedPoints`);
* for a compact group acting on a σ-compact manifold, every component $`\mu^{\xi}` is locally
  constant on $`M^G`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isLocallyConstant_domRestrict_fixedPoints_of_compactSpace`),
  so $`\mu` is constant on each connected component of $`M^G`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.apply_eq_of_isPreconnected`);
* more generally, for $`\beta` in the Lie algebra the field $`\beta_M` vanishes on the fixed-point
  set of the closure $`T_{\beta}` of the one-parameter subgroup of $`\beta`, so the component
  $`\mu^{\beta}` is constant on each connected subset of $`M^{T_{\beta}}`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.apply_apply_eq_of_isPreconnected`);
* for a compact group acting on a compact manifold, $`M^G` has finitely many connected components
  ({name}`TauCeti.finite_connectedComponents_fixedPoints_of_compactSpace`), and $`\mu` takes only
  finitely many values on $`M^G`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`).

So for a torus acting on a compact symplectic manifold, the convex hull of the images of the fixed
components is the convex hull of a finite set, a polytope. This is the set which the convexity
theorem of Atiyah and Guillemin–Sternberg identifies with the image of $`\mu`. Neither closedness
nor nondegeneracy of $`\sigma` is used, and $`\mu` need not be equivariant.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.isLocallyConstant_domRestrict_fixedPoints`,
  {forward}`TauCeti.SmoothTwoForm.IsMomentMap.isLocallyConstant_domRestrict_fixedPoints_of_compactSpace`:
  a moment map is locally constant on the fixed-point set, for an action preserving a smooth
  Riemannian metric and for a compact group.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.apply_eq_of_isPreconnected`: for a compact group
  acting on a σ-compact manifold, a moment map is constant on each connected subset of the
  fixed-point set.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.apply_apply_eq_of_isPreconnected`: for a compact group
  acting on a σ-compact manifold, $`\mu^{\beta}` is constant on each connected subset of the fixed
  set of $`T_{\beta}`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`: for a compact group acting
  on a compact manifold, a moment map has finite image on the fixed-point set.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15,
  § 2 (the moment map is constant on each of the finitely many fixed components).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 27.1.
-/

public section

noncomputable section

open Bundle Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

section Riemannian

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M]

/-- *A moment map is locally constant on the fixed-point set.* For a smooth action preserving a
smooth Riemannian metric, every component $`\mu^{\xi}` of a moment map is locally constant on the
fixed-point set $`M^G`, so it is constant on each connected component of $`M^G`. -/
theorem isLocallyConstant_domRestrict_fixedPoints
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M ↦ TangentSpace I' x)]
    (hG : ∀ (g : G) (x : M) (u w : TangentSpace I' x),
      inner ℝ (mfderiv I' I' (g • ·) x u) (mfderiv I' I' (g • ·) x w) = inner ℝ u w)
    (ξ : GroupLieAlgebra I G) :
    IsLocallyConstant ((MulAction.fixedPoints G M).domRestrict fun y ↦ μ y ξ) :=
  have : ContMDiffConstSMul I' ∞ G M := ContMDiffSMul.contMDiffConstSMul I
  TauCeti.isLocallyConstant_domRestrict_fixedPoints hG fun _ hx ↦
    h.hasMFDerivAt_zero_of_mem_fixedPoints ξ hx

variable [CompactSpace G] [T2Space G]

/-- *A moment map of a compact group is locally constant on the fixed-point set.* For a smooth
action of a compact Lie group on a σ-compact manifold, every component $`\mu^{\xi}` of a moment map
is locally constant on the fixed-point set $`M^G`. -/
theorem isLocallyConstant_domRestrict_fixedPoints_of_compactSpace [SigmaCompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (ξ : GroupLieAlgebra I G) :
    IsLocallyConstant ((MulAction.fixedPoints G M).domRestrict fun y ↦ μ y ξ) :=
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  TauCeti.isLocallyConstant_domRestrict_fixedPoints_of_compactSpace I fun _ hx ↦
    h.hasMFDerivAt_zero_of_mem_fixedPoints ξ hx

/-- *A moment map of a compact group is constant on each fixed component.* Any two points of a
preconnected subset of the fixed-point set $`M^G`, such as a connected component of $`M^G`, have the
same image under a moment map. -/
theorem apply_eq_of_isPreconnected [SigmaCompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) {C : Set M}
    (hC : IsPreconnected C) (hCG : C ⊆ MulAction.fixedPoints G M) {x y : M} (hx : x ∈ C)
    (hy : y ∈ C) : μ x = μ y :=
  LinearMap.ext fun ξ ↦ (h.isLocallyConstant_domRestrict_fixedPoints_of_compactSpace
    ξ).apply_eq_of_isPreconnected_of_subset hC hCG hx hy

/-- *A moment map component is constant on the fixed components of its one-parameter subgroup.* For
{lean}`β` in the Lie algebra, the component $`\mu^{\beta}` takes the same value at any two points of
a preconnected subset of the fixed set of the closure $`T_{\beta}` of
$`\{\exp(t \beta) \mid t \in \mathbb{R}\}`, such as a connected component of that fixed set, when
{lean}`G` is compact and {lean}`M` is σ-compact. -/
theorem apply_apply_eq_of_isPreconnected [FiniteDimensional ℝ E] [IsTopologicalGroup G]
    [SigmaCompactSpace M] (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (β : GroupLieAlgebra I G) {C : Set M} (hC : IsPreconnected C)
    (hCβ : C ⊆ MulAction.fixedPoints (Lie.closedOneParameterSubgroup β) M) {x y : M} (hx : x ∈ C)
    (hy : y ∈ C) : μ x β = μ y β := by
  have : ContMDiffConstSMul I' ∞ G M := ContMDiffSMul.contMDiffConstSMul I
  refine of_forall_riemannianBundle_inner_mfderiv (I := I') (M := M) I G fun hG ↦ ?_
  -- At a point of `M^{T_β}` the field `β_M` vanishes, so `dμ^β = ι_{β_M} σ` does too, and `μ^β` is
  -- locally constant on `M^{T_β}`.
  have hlc := TauCeti.isLocallyConstant_domRestrict_fixedPoints
    (K := Lie.closedOneParameterSubgroup β) (fun k ↦ hG k) (f := fun y ↦ μ y β) fun y hy ↦
      h.hasMFDerivAt_zero_of_eq_zero <| (InfinitesimalAction.mem_isotropy_iff _ _).1
        (Lie.mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le.2 fun g hg ↦ hy ⟨g, hg⟩)
  exact hlc.apply_eq_of_isPreconnected_of_subset hC hCβ hx hy

/-- *A moment map of a compact group takes finitely many values on the fixed-point set* of a
compact manifold: it is constant on each of the finitely many connected components of $`M^G`. -/
theorem finite_image_fixedPoints [CompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) :
    (μ '' MulAction.fixedPoints G M).Finite := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := finite_connectedComponents_fixedPoints_of_compactSpace I' I G (M := M)
  -- `μ` factors through the connected components of `M^G`.
  have hμ : ∀ x y : MulAction.fixedPoints G M,
      connectedComponent x = connectedComponent y → μ x = μ y := fun x y hxy ↦
    h.apply_eq_of_isPreconnected (isPreconnected_connectedComponent.image _
      continuous_subtypeVal.continuousOn) (image_subset_iff.2 fun z _ ↦ z.property)
      (mem_image_of_mem _ mem_connectedComponent)
      (mem_image_of_mem _ (connectedComponent_eq_iff_mem.1 hxy.symm))
  refine (finite_range fun c : ConnectedComponents (MulAction.fixedPoints G M) ↦
    μ (ConnectedComponents.surjective_coe c).choose).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨.mk ⟨x, hx⟩, hμ _ _ (ConnectedComponents.coe_eq_coe.1
    (ConnectedComponents.surjective_coe _).choose_spec)⟩

end Riemannian

end TauCeti.SmoothTwoForm.IsMomentMap
