/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.OneParameter
public import TauCeti.Geometry.Lie.Tangent.LieEquiv

import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Effective
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilizers of smooth actions and their Lie algebras

Let a finite-dimensional real Lie group $`G` with Lie algebra
$`\mathfrak{g} = \operatorname{GroupLieAlgebra}(I, G)` act smoothly on the left on a manifold $`M`.
The *stabilizer* $`G_x = \{g \in G \mid g \cdot x = x\}` of a point $`x` is Mathlib's
{name}`MulAction.stabilizer` $`G` $`x`, and the *isotropy algebra*
$`\mathfrak{g}_x = \{\xi \in \mathfrak{g} \mid \xi_M(x) = 0\}` of $`x` is the kernel of the
evaluation $`\xi \mapsto \xi_M(x)` of the fundamental vector fields at $`x`
({name}`TauCeti.InfinitesimalAction.isotropy` of {name}`TauCeti.InfinitesimalAction.fundamental`).

This file relates the two. On a $`T_1` manifold the stabilizer is closed, hence an embedded Lie
subgroup by the closed-subgroup theorem. The one-parameter subgroup $`t \mapsto \exp(t \xi)` fixes
$`x` exactly when $`\xi_M(x) = 0`: the curve $`t \mapsto \exp(t \xi) \cdot x` is an integral curve
of $`\xi_M` through $`x`, which is the constant curve exactly when $`\xi_M(x) = 0`, by uniqueness of
integral curves ({name}`TauCeti.mulInvariantExp_smul_smul_eq_iff`). Since the stabilizer is closed,
$`\xi_M(x) = 0` also says that the closed one-parameter subgroup $`T_{\xi}`
({name}`TauCeti.Lie.closedOneParameterSubgroup`), the closure of
$`\{\exp(t \xi) \mid t \in \mathbb{R}\}`, fixes $`x`. Consequently *the Lie algebra of $`G_x` is
$`\mathfrak{g}_x`*. Along an orbit, the isotropy algebras are conjugate,
$`\mathfrak{g}_{g \cdot x} = \operatorname{Ad}_g \mathfrak{g}_x`, as the stabilizers are
({name}`TauCeti.adjointContinuousLinearMap_mem_isotropy_smul_iff`).

The action is *locally free* at $`x` when $`G_x` is discrete. Since $`G_x` is an embedded Lie
subgroup modelled on its Lie algebra $`\mathfrak{g}_x`, this happens exactly when
$`\mathfrak{g}_x = 0`, that is, when $`\xi \mapsto \xi_M(x)` is injective. In particular, at any
point with trivial stabilizer the isotropy algebra vanishes
({forward}`TauCeti.Lie.isotropy_eq_bot_of_stabilizer_eq_bot`), and at any locally free (or free)
point on a finite-dimensional manifold we have $`\dim G \le \dim M`
({forward}`TauCeti.Lie.finrank_le_of_discreteTopology_stabilizer`,
{forward}`TauCeti.Lie.finrank_le_of_stabilizer_eq_bot`). Through
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap")}`TauCeti.SmoothTwoForm.IsMomentMap.differential_surjective_iff`
this is what makes every point with discrete stabilizer, at which the form is nondegenerate, a
regular point of a moment map.

## Main results

* {forward}`TauCeti.Lie.mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le`:
  $`\xi \in \mathfrak{g}_x` exactly when the closed one-parameter subgroup $`T_{\xi}`, the closure
  of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}`, fixes $`x`.
* {forward}`TauCeti.Lie.isEmbeddedLieSubgroup_stabilizer`: the stabilizer of a point of a $`T_1`
  space under a continuous action of a finite-dimensional real Lie group is an embedded Lie
  subgroup.
* {forward}`TauCeti.Lie.isotropy_fundamental_eq_of_stabilizer_eq`: the isotropy algebra depends only
  on the stabilizer.
* {forward}`TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer`: *the Lie algebra of $`G_x` is the
  isotropy algebra $`\mathfrak{g}_x`*, transported to left-invariant derivations by evaluation at
  the identity.
* {forward}`TauCeti.Lie.finrank_lieSubalgebraOfSubgroup_stabilizer`: in particular
  $`\dim G_x = \dim \mathfrak{g}_x`.
* {forward}`TauCeti.InfinitesimalAction.mem_lieSubalgebraOfSubgroup_ker_iff_fundamental_eq_zero`: a
  left-invariant derivation lies in the Lie algebra of the kernel $`\bigcap_x G_x` of the action
  exactly when the fundamental vector field of its value at the identity vanishes.
* {forward}`TauCeti.Lie.range_groupLieAlgebraMap_subtype_stabilizer`: the differential at $`1` of
  the inclusion $`G_x \to G` maps the Lie algebra of $`G_x` onto $`\mathfrak{g}_x`.
* {forward}`TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot`: the stabilizer is discrete
  exactly when the isotropy algebra is trivial.
* {forward}`TauCeti.Lie.isotropy_eq_bot_of_stabilizer_eq_bot`: a point with trivial stabilizer has
  trivial isotropy algebra.
* {forward}`TauCeti.Lie.finrank_le_of_discreteTopology_stabilizer`,
  {forward}`TauCeti.Lie.finrank_le_of_stabilizer_eq_bot`: where the stabilizer is discrete (or
  trivial), $`\dim G \le \dim M`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, second edition, Chapter 20 (the closed-subgroup
  theorem and infinitesimal generators of actions).
* J. E. Marsden and T. S. Ratiu, _Introduction to Mechanics and Symmetry_, second edition, §9.3
  (isotropy groups and their Lie algebras).
* The identification of the Lie algebra of the stabilizer follows the formal precedent
  {name (scope := "TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer")}`TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation`
  for the coadjoint representation, replacing its derivative computation along
  $`\operatorname{Ad}_{\exp(t \xi)}` by uniqueness of integral curves of fundamental vector fields.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]

variable [FiniteDimensional ℝ E]

variable (I) in
/-- *The stabilizer is a Lie group.* For a continuous action of a finite-dimensional real Lie
group on a $`T_1` space, the stabilizer of a point is closed, hence an embedded Lie subgroup by the
closed-subgroup theorem. -/
theorem isEmbeddedLieSubgroup_stabilizer [ContinuousSMul G M] [T1Space M] (x : M) :
    IsEmbeddedLieSubgroup (I := I) (MulAction.stabilizer G x) :=
  isEmbeddedLieSubgroup_of_isClosed (isClosed_stabilizer (continuous_id.smul continuous_const))

variable [T2Space G] [IsManifold I' ∞ M] [T2Space M] [BoundarylessManifold I' M]
  [ContMDiffSMul I I' ∞ G M]

/-- Membership in the isotropy algebra of the fundamental infinitesimal action:
$`\xi \in \mathfrak{g}_x` exactly when the one-parameter subgroup generated by {lean}`ξ` fixes
{lean}`x`. -/
theorem mem_isotropy_fundamental_iff [CompleteSpace E'] {ξ : GroupLieAlgebra I G} {x : M} :
    ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔
      ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ MulAction.stabilizer G x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ContMDiffSMul I I' 2 G M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  simp only [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply,
    MulAction.mem_stabilizer_iff]
  exact mulInvariantExp_smul_smul_eq_iff.symm

/-- *The isotropy algebra depends only on the stabilizer.* Two points with the same stabilizer
have the same isotropy algebra. -/
theorem isotropy_fundamental_eq_of_stabilizer_eq [CompleteSpace E'] {x y : M}
    (hxy : MulAction.stabilizer G x = MulAction.stabilizer G y) :
    (InfinitesimalAction.fundamental I G I' M).isotropy x =
      (InfinitesimalAction.fundamental I G I' M).isotropy y := by
  ext ξ
  rw [mem_isotropy_fundamental_iff, mem_isotropy_fundamental_iff, hxy]

/-- *Isotropy and closed one-parameter subgroups.* $`\xi \in \mathfrak{g}_x` exactly when the closed
one-parameter subgroup $`T_{\xi}`, the closure of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}`, fixes
{lean}`x`: the stabilizer is closed, so it contains $`T_{\xi}` as soon as it contains every
$`\exp(t(\xi))`. -/
theorem mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le [CompleteSpace E']
    [IsTopologicalGroup G] {ξ : GroupLieAlgebra I G} {x : M} :
    ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔
      closedOneParameterSubgroup ξ ≤ MulAction.stabilizer G x := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  rw [closedOneParameterSubgroup_le (isClosed_stabilizer (continuous_id.smul continuous_const)),
    mem_isotropy_fundamental_iff]

/-- *The Lie algebra of the stabilizer is the isotropy algebra.* Under the identification of
left-invariant derivations with $`\mathfrak{g}` by evaluation at the identity, the Lie algebra
{name}`TauCeti.Lie.lieSubalgebraOfSubgroup` $`G_x` of the stabilizer of {lean}`x` is the isotropy
algebra $`\mathfrak{g}_x = \{\xi \mid \xi_M(x) = 0\}` of the fundamental infinitesimal action. -/
theorem lieSubalgebraOfSubgroup_stabilizer [CompleteSpace E'] (h₁ : I.IsInteriorPoint 1) (x : M) :
    lieSubalgebraOfSubgroup (I := I) (MulAction.stabilizer G x) =
      ((InfinitesimalAction.fundamental I G I' M).isotropy x).comap
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁).toLieHom := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  ext X
  rw [mem_lieSubalgebraOfSubgroup (isClosed_stabilizer (continuous_id.smul continuous_const)),
    LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom,
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply, mem_isotropy_fundamental_iff]
  simp only [lieExp_eq_mulInvariantExp, map_smul]

/-- *The Lie algebra of the kernel of an action.* For a smooth action of a Lie group {lean}`G`, a
left-invariant derivation {lean}`D`, with value $`\xi` at the identity, lies in the Lie algebra of
the kernel $`\bigcap_x G_x` of the action exactly when the fundamental vector field $`\xi_M`
vanishes. -/
theorem _root_.TauCeti.InfinitesimalAction.mem_lieSubalgebraOfSubgroup_ker_iff_fundamental_eq_zero
    [CompleteSpace E'] {D : LeftInvariantDerivation I G} :
    D ∈ lieSubalgebraOfSubgroup (I := I) (MulAction.toPermHom G M).ker ↔
      InfinitesimalAction.fundamental I G I' M (leftInvariantDerivationEquivGroupLieAlgebra
        (I := I) (G := G) BoundarylessManifold.isInteriorPoint D) = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hK : IsClosed ((MulAction.toPermHom G M).ker : Set G) := isClosed_ker_toPermHom G M fun x ↦
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) x).continuous
  rw [← InfinitesimalAction.mem_ker_toLinearMap_iff,
    InfinitesimalAction.mem_ker_toLinearMap_fundamental_iff, mem_lieSubalgebraOfSubgroup hK]
  simp [Equiv.Perm.ext_iff, lieExp_eq_mulInvariantExp]

/-- *The dimension of the stabilizer.* The Lie algebra of $`G_x` has the dimension of the
isotropy algebra $`\mathfrak{g}_x = \{\xi \mid \xi_M(x) = 0\}`. -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer [CompleteSpace E']
    (h₁ : I.IsInteriorPoint (1 : G)) (x : M) :
    Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) (MulAction.stabilizer G x)) =
      Module.finrank ℝ ((InfinitesimalAction.fundamental I G I' M).isotropy x) := by
  rw [lieSubalgebraOfSubgroup_stabilizer (I' := I') h₁ x]
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁
  exact (e.toLinearEquiv.ofSubmodules _ _
    (Submodule.map_comap_eq_of_surjective e.surjective _)).finrank_eq

omit [T2Space G] in
/-- *The Lie algebra of the stabilizer maps onto the isotropy algebra.* For any embedded Lie
subgroup structure on the stabilizer $`G_x` with a finite-dimensional model, such as the one given
by the closed-subgroup theorem, the differential at $`1` of the inclusion $`G_x \to G` maps the Lie
algebra of $`G_x` onto $`\mathfrak{g}_x`. -/
theorem range_groupLieAlgebraMap_subtype_stabilizer [CompleteSpace E'] {x : M} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : EmbeddedLieSubgroupData I (MulAction.stabilizer G x) F) :
    let _ := d.chartedSpace
    ((MulAction.stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range =
      ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := d.finiteDimensional
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hrange := d.range_groupLieAlgebraMap_subtype
  dsimp only at hrange ⊢
  rw [hrange, lieSubalgebraOfSubgroup_stabilizer (I' := I') BoundarylessManifold.isInteriorPoint x]
  -- Pushing forward along the Lie equivalence `e` undoes pulling back along it.
  ext ξ
  rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
  refine ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hξ ↦ ⟨e.symm ξ, ?_, ?_⟩⟩
  · rwa [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom, e.apply_symm_apply]
  · rw [LieEquiv.coe_toLieHom, e.apply_symm_apply]

/-- *Locally free points.* The stabilizer of {lean}`x` is discrete exactly when the isotropy algebra
$`\mathfrak{g}_x` is trivial, that is, when $`\xi \mapsto \xi_M(x)` is injective
({name}`TauCeti.InfinitesimalAction.isotropy_eq_bot_iff`). -/
theorem discreteTopology_stabilizer_iff_isotropy_eq_bot [CompleteSpace E'] {x : M} :
    DiscreteTopology (MulAction.stabilizer G x) ↔
      (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  rw [discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := I)
      (isClosed_stabilizer (continuous_id.smul continuous_const)),
    lieSubalgebraOfSubgroup_stabilizer (I' := I') BoundarylessManifold.isInteriorPoint x,
    LieSubalgebra.eq_bot_iff, LieSubalgebra.eq_bot_iff]
  -- Pulling back along the Lie equivalence `e` preserves triviality.
  refine ⟨fun h ξ hξ ↦ ?_, fun h X hX ↦ ?_⟩
  · have := h (e.symm ξ) (by
      rwa [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom, e.apply_symm_apply])
    simpa using congrArg e this
  · exact (LinearEquiv.map_eq_zero_iff e.toLinearEquiv).1 (h _ hX)

omit [T2Space G] in
/-- *Free points are locally free.* Where the stabilizer of {lean}`x` is trivial, so is the isotropy
algebra $`\mathfrak{g}_x`. -/
theorem isotropy_eq_bot_of_stabilizer_eq_bot [CompleteSpace E'] {x : M}
    (hx : MulAction.stabilizer G x = ⊥) :
    (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : Subsingleton (MulAction.stabilizer G x) := by
    rw [hx]
    infer_instance
  exact (discreteTopology_stabilizer_iff_isotropy_eq_bot (I := I) (I' := I')).1 inferInstance

include I I' in
variable (I G I') in
omit [T2Space G] in
/-- *Locally free points satisfy $`\dim G \le \dim M`.* At any point {lean}`x` with discrete
stabilizer of a smooth action of a finite-dimensional real Lie group {lean}`G` on a Hausdorff
boundaryless manifold {lean}`M`, we have $`\dim G \le \dim M`. -/
theorem finrank_le_of_discreteTopology_stabilizer [FiniteDimensional ℝ E'] (x : M)
    [DiscreteTopology (MulAction.stabilizer G x)] :
    Module.finrank ℝ E ≤ Module.finrank ℝ E' := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hle := (InfinitesimalAction.fundamental I G I' M).finrank_le_of_isotropy_eq_bot
    ((discreteTopology_stabilizer_iff_isotropy_eq_bot (I := I) (I' := I')).1 ‹_›)
  rwa [finrank_tangentSpace] at hle

include I I' in
variable (I I') in
omit [T2Space G] in
/-- At any point {lean}`x` with trivial stabilizer of a smooth action of a finite-dimensional real
Lie group {lean}`G` on a Hausdorff boundaryless manifold {lean}`M`, we have $`\dim G \le \dim M`. -/
theorem finrank_le_of_stabilizer_eq_bot [FiniteDimensional ℝ E'] {x : M}
    (hx : MulAction.stabilizer G x = ⊥) :
    Module.finrank ℝ E ≤ Module.finrank ℝ E' := by
  have : Subsingleton (MulAction.stabilizer G x) := by
    rw [hx]
    infer_instance
  exact finrank_le_of_discreteTopology_stabilizer I G I' x

end TauCeti.Lie
