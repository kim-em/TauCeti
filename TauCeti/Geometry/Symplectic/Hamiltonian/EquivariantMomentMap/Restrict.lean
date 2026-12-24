/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting moment maps to subgroups and along homomorphisms

Let a Lie group $`G` act on a manifold $`M` with a moment map $`\mu : M \to \mathfrak{g}^*` for a
two-form $`\sigma`, and let a second Lie group $`K` act on $`M` through a homomorphism $`\varphi`
from $`K` to $`G` that is differentiable at the identity: $`k \cdot x = \varphi k \cdot x`. Write
$`d\varphi : \mathfrak{k} \to \mathfrak{g}` for the differential of $`\varphi` at the identity
({name}`MonoidHom.groupLieAlgebraMap`). Then the composite of $`\mu` with the dual map
$`d\varphi^* : \mathfrak{g}^* \to \mathfrak{k}^*`,

$`x \mapsto \mu(x) \circ d\varphi`,

is a moment map of the action of $`K`. Indeed, the fundamental vector field of
$`\xi \in \mathfrak{k}` is that of $`d\varphi(\xi) \in \mathfrak{g}`
({name}`MonoidHom.fundamentalVectorField_groupLieAlgebraMap`), so the component
$`\langle \mu \circ d\varphi, \xi \rangle` is the component $`\langle \mu, d\varphi(\xi) \rangle`,
whose Hamiltonian vector field is $`(d\varphi(\xi))_M = \xi_M`.

Coadjoint equivariance is preserved, because $`d\varphi` intertwines the adjoint actions,
$`d\varphi(\operatorname{Ad}_k \xi) = \operatorname{Ad}_{\varphi(k)}(d\varphi(\xi))`
({name}`MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap`), so pulling back along $`d\varphi`
intertwines the coadjoint actions
({name}`MonoidHom.coadjointRepresentation_comp_groupLieAlgebraMap`). More precisely, the defect from
equivariance of the restricted map is the restriction of the defect of $`\mu`,

$`\theta_K(k, x) = \theta_G(\varphi(k), x) \circ d\varphi`

({forward}`TauCeti.momentDefect_comp_groupLieAlgebraMap`), so a coadjoint-equivariant moment map
restricts to a coadjoint-equivariant moment map
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_monoidHom`). The main instance is the
restriction of a Hamiltonian action to a Lie subgroup $`L \le G`, where $`\varphi` is the inclusion
and $`\mu \circ d\varphi` is $`\mu` followed by restriction of covectors from $`\mathfrak{g}` to the
Lie algebra of $`L` ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_subtype`). This is
the moment map of a normal subgroup used in reduction in stages, and the moment map of a subtorus of
a torus action.

## Main results

* {forward}`TauCeti.momentDefect_comp_groupLieAlgebraMap`: the defect of $`\mu \circ d\varphi` is
  the restriction of the defect of $`\mu`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.comp_monoidHom`: $`\mu \circ d\varphi` is a moment map
  of the action of $`K` by fundamental vector fields.
* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_monoidHom`: restriction of a
  group-level moment map along a homomorphism.
* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_subtype`: restriction of a group-level
  moment map to a Lie subgroup.
* {forward}`TauCeti.SmoothTwoForm.isMomentMap_comp_monoidHom_iff`,
  {forward}`TauCeti.SmoothTwoForm.isEquivariantMomentMap_comp_monoidHom_iff`: conversely, along a
  surjective homomorphism with surjective differential, $`\mu` is a (group-level) moment map as soon
  as $`\mu \circ d\varphi` is one.

## References

* Ana Cannas da Silva, _Lectures on Symplectic Geometry_, §22 (restriction of Hamiltonian actions
  to subgroups).
* Jerrold Marsden and Tudor Ratiu, _Introduction to Mechanics and Symmetry_, second edition,
  §12.3 (momentum maps of subgroup actions).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

section Defect

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I 1 G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace HK]
  {J : ModelWithCorners 𝕜 F HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
  [LieGroup J 1 K]
  {M : Type*} [MulAction G M] [MulAction K M] {μ : M → Module.Dual 𝕜 (GroupLieAlgebra I G)}

/-- *The defect of a restricted map.* If {lean}`K` acts through a homomorphism {lean}`φ : K →* G`,
the defect from coadjoint equivariance of $`x \mapsto \mu(x) \circ d\varphi` is the defect of
{lean}`μ` at {lean}`φ k`, restricted along $`d\varphi`. -/
theorem momentDefect_comp_groupLieAlgebraMap {φ : K →* G}
    (hsmul : ∀ (k : K) (x : M), k • x = φ k • x) (k : K) (x : M) :
    momentDefect (fun y ↦ (μ y).comp (φ.groupLieAlgebraMap J I).toLinearMap) k x =
      (momentDefect μ (φ k) x).comp (φ.groupLieAlgebraMap J I).toLinearMap := by
  simp only [momentDefect_def, hsmul, LinearMap.sub_comp,
    φ.coadjointRepresentation_comp_groupLieAlgebraMap]

end Defect

namespace SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace HK] {J : ModelWithCorners ℝ F HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup J (minSmoothness ℝ 3) K]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [MulAction K M] [ContMDiffSMul J I' ∞ K M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] lieGroupOne

/-- *Restriction of a moment map along a homomorphism.* If {lean}`K` acts through a homomorphism
{lean}`φ : K →* G` that is differentiable at the identity, and {lean}`μ` is a moment map of the
action of {lean}`G` by fundamental vector fields, then $`x \mapsto \mu(x) \circ d\varphi` is a
moment map of the action of {lean}`K` by fundamental vector fields. -/
theorem IsMomentMap.comp_monoidHom
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (φ : K →* G)
    (hφ : MDifferentiableAt J I φ 1) (hsmul : ∀ (k : K) (x : M), k • x = φ k • x) :
    σ.IsMomentMap (InfinitesimalAction.fundamental J K I' M) fun x ↦
      (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap where
  contMDiff ξ := by
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using
      h.contMDiff (φ.groupLieAlgebraMap J I ξ)
  isHamiltonianVectorField ξ := by
    have hX := h.isHamiltonianVectorField (φ.groupLieAlgebraMap J I ξ)
    rw [InfinitesimalAction.fundamental_apply,
      φ.fundamentalVectorField_groupLieAlgebraMap hφ hsmul] at hX
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      InfinitesimalAction.fundamental_apply] using hX

/-- *Moment maps along a homomorphism with surjective differential.* Let {lean}`K` act through a
homomorphism {lean}`φ : K →* G` that is differentiable at the identity, with surjective differential
$`d\varphi`. If $`x \mapsto \mu(x) \circ d\varphi` is a moment map of the action of {lean}`K` by
fundamental vector fields, then {lean}`μ` is a moment map of the action of {lean}`G`. -/
theorem IsMomentMap.of_comp_monoidHom (φ : K →* G) (hφ : MDifferentiableAt J I φ 1)
    (hsmul : ∀ (k : K) (x : M), k • x = φ k • x)
    (hdφ : Function.Surjective (φ.groupLieAlgebraMap J I))
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental J K I' M) fun x ↦
      (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap) :
    σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ where
  contMDiff ξ := by
    obtain ⟨ζ, rfl⟩ := hdφ ξ
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using h.contMDiff ζ
  isHamiltonianVectorField ξ := by
    obtain ⟨ζ, rfl⟩ := hdφ ξ
    have hX := h.isHamiltonianVectorField ζ
    rw [InfinitesimalAction.fundamental_apply,
      ← φ.fundamentalVectorField_groupLieAlgebraMap hφ hsmul] at hX
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      InfinitesimalAction.fundamental_apply] using hX

/-- *Moment maps along a homomorphism with surjective differential.* For an action through a
homomorphism {lean}`φ : K →* G` that is differentiable at the identity with surjective differential
$`d\varphi`, the map {lean}`μ` is a moment map of the action of {lean}`G` exactly when
$`x \mapsto \mu(x) \circ d\varphi` is a moment map of the action of {lean}`K`. -/
theorem isMomentMap_comp_monoidHom_iff (φ : K →* G) (hφ : MDifferentiableAt J I φ 1)
    (hsmul : ∀ (k : K) (x : M), k • x = φ k • x)
    (hdφ : Function.Surjective (φ.groupLieAlgebraMap J I)) :
    σ.IsMomentMap (InfinitesimalAction.fundamental J K I' M)
        (fun x ↦ (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap) ↔
      σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ :=
  ⟨IsMomentMap.of_comp_monoidHom φ hφ hsmul hdφ, fun h ↦ h.comp_monoidHom φ hφ hsmul⟩

namespace IsEquivariantMomentMap

/-- *Restriction of a group-level moment map along a homomorphism.* If {lean}`K` acts through a
homomorphism {lean}`φ : K →* G` that is differentiable at the identity,
$`k \cdot x = \varphi k \cdot x`, and {lean}`μ` is a coadjoint-equivariant moment map of the action
of {lean}`G`, then $`x \mapsto \mu(x) \circ d\varphi` is a coadjoint-equivariant moment map of the
action of {lean}`K`, where $`d\varphi` is the differential of {lean}`φ` at the identity. -/
theorem comp_monoidHom (h : σ.IsEquivariantMomentMap μ) (φ : K →* G)
    (hφ : MDifferentiableAt J I φ 1) (hsmul : ∀ (k : K) (x : M), k • x = φ k • x) :
    σ.IsEquivariantMomentMap fun x ↦
      (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap := by
  have hμ := (isEquivariantMomentMap_iff_momentDefect_eq_zero.1 h).2
  refine isEquivariantMomentMap_iff_momentDefect_eq_zero.2
    ⟨h.toIsMomentMap.comp_monoidHom φ hφ hsmul, fun k x ↦ ?_⟩
  rw [momentDefect_comp_groupLieAlgebraMap hsmul, hμ, LinearMap.zero_comp]

/-- *Group-level moment maps along a surjective homomorphism.* Let {lean}`K` act through a
surjective homomorphism {lean}`φ : K →* G` that is differentiable at the identity, with surjective
differential $`d\varphi`. If $`x \mapsto \mu(x) \circ d\varphi` is a coadjoint-equivariant moment
map of the action of {lean}`K`, then {lean}`μ` is a coadjoint-equivariant moment map of the action
of {lean}`G`. -/
theorem of_comp_monoidHom (φ : K →* G) (hφ : MDifferentiableAt J I φ 1)
    (hsmul : ∀ (k : K) (x : M), k • x = φ k • x) (hφs : Function.Surjective φ)
    (hdφ : Function.Surjective (φ.groupLieAlgebraMap J I))
    (h : σ.IsEquivariantMomentMap fun x ↦ (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap) :
    σ.IsEquivariantMomentMap μ := by
  have hμ := (isEquivariantMomentMap_iff_momentDefect_eq_zero.1 h).2
  refine isEquivariantMomentMap_iff_momentDefect_eq_zero.2
    ⟨h.toIsMomentMap.of_comp_monoidHom φ hφ hsmul hdφ, fun g x ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hφs g
  have hk := hμ k x
  rw [momentDefect_comp_groupLieAlgebraMap hsmul, ← LinearMap.zero_comp
    (φ.groupLieAlgebraMap J I).toLinearMap] at hk
  exact (LinearMap.cancel_right hdφ).1 hk

/-- *Restriction of a group-level moment map to a Lie subgroup.* If a subgroup {lean}`L` of
{lean}`G` carries a Lie group structure for which the inclusion is differentiable at the identity, a
coadjoint-equivariant moment map {lean}`μ` of the action of {lean}`G` restricts to the
coadjoint-equivariant moment map $`x \mapsto \mu(x) \circ d\iota` of the action of {lean}`L`, where
$`d\iota` is the differential of the inclusion $`\iota : L \to G` at the identity. -/
theorem comp_subtype {L : Subgroup G} [ChartedSpace HK L] [LieGroup J (minSmoothness ℝ 3) L]
    [ContMDiffSMul J I' ∞ L M] (h : σ.IsEquivariantMomentMap μ)
    (hL : MDifferentiableAt J I (Subtype.val : L → G) 1) :
    σ.IsEquivariantMomentMap fun x ↦
      (μ x).comp (L.subtype.groupLieAlgebraMap J I).toLinearMap :=
  h.comp_monoidHom L.subtype hL fun _ _ ↦ (Subgroup.smul_def _ _)

end IsEquivariantMomentMap

/-- *Group-level moment maps along a surjective homomorphism.* For an action through a surjective
homomorphism {lean}`φ : K →* G` that is differentiable at the identity with surjective differential
$`d\varphi`, the map {lean}`μ` is a coadjoint-equivariant moment map of the action of {lean}`G`
exactly when $`x \mapsto \mu(x) \circ d\varphi` is one of the action of {lean}`K`. -/
theorem isEquivariantMomentMap_comp_monoidHom_iff (φ : K →* G)
    (hφ : MDifferentiableAt J I φ 1) (hsmul : ∀ (k : K) (x : M), k • x = φ k • x)
    (hφs : Function.Surjective φ) (hdφ : Function.Surjective (φ.groupLieAlgebraMap J I)) :
    σ.IsEquivariantMomentMap (fun x ↦ (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap) ↔
      σ.IsEquivariantMomentMap μ :=
  ⟨IsEquivariantMomentMap.of_comp_monoidHom φ hφ hsmul hφs hdφ,
    fun h ↦ h.comp_monoidHom φ hφ hsmul⟩

end SmoothTwoForm

end TauCeti
