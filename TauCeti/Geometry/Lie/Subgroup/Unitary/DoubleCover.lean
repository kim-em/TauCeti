/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Map
public import TauCeti.Geometry.Lie.Subgroup.Unitary.SpecialOrthogonal
public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.Geometry.Lie.Subgroup.PeriodLattice
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.RotationTorus

import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Covering
import scripts.DocRoles

set_option doc.verso true

/-!
# The differential of the double cover $`\operatorname{SU}(2) \to \operatorname{SO}(3)` and
coadjoint stabilizers

The double cover $`\varphi` = {name}`TauCeti.SU2.toSO3` :
$`\operatorname{SU}(2) \to \operatorname{SO}(3)` is a homomorphism between the Lie groups
$`\operatorname{SU}(2)` and $`\operatorname{SO}(3)`, both with the native structure of the special
unitary groups ({name}`Matrix.specialUnitaryGroup.instLieGroup`). This file shows that its
differential at the identity
$`d\varphi : \operatorname{Lie}(\operatorname{SU}(2)) \to \operatorname{Lie}(\operatorname{SO}(3))`
is bijective ({forward}`TauCeti.SU2.bijective_groupLieAlgebraMap_toSO3`): the double cover is a
covering map ({name}`TauCeti.SU2.isCoveringMap_toSO3`), hence a local homeomorphism, and a locally
homeomorphic homomorphism of finite-dimensional real Lie groups is a local diffeomorphism
({name}`MonoidHom.isLocalDiffeomorph_of_isLocalHomeomorph`).

In particular $`d\varphi` is surjective, which is the hypothesis under which coadjoint stabilizers
and coadjoint orbits pass along a homomorphism
({name}`MonoidHom.stabilizer_coadjointRepresentation_comp_groupLieAlgebraMap`). The coadjoint
stabilizer of $`\nu_m \circ d\varphi` in $`\operatorname{SU}(2)`, for the functional $`\nu_m` of the
Lie algebra of $`\operatorname{SO}(3)` ({name}`TauCeti.specialOrthogonalThreeDualEquiv`), is the
preimage of the group of rotations fixing $`m`
({forward}`TauCeti.SU2.mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff`), so it contains the kernel
$`\{\pm 1\}` of the double cover. For $`\nu_{c e_3}` with $`c \ne 0` it is the diagonal maximal
torus $`\{\operatorname{diag}(z, z^{-1})\}` of $`\operatorname{SU}(2)`
({forward}`TauCeti.SU2.stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two`), which double
covers the circle of rotations about $`e_3`. Its generator $`-i\sigma_3/2` has period $`4\pi`, while
the rotations about $`e_3` have period $`2\pi`
({name (scope := "TauCeti.RepresentationTheory.SU2.StandardBasis")}`TauCeti.lieExp_smul_suTwoEquiv_single_two_eq_one_iff`,
{name (scope := "TauCeti.RepresentationTheory.SU2.StandardBasis")}`TauCeti.toSO3_eq_one_iff_of_coe_eq_lieExp`).

*Period lattices.* Passing from $`\operatorname{SU}(2)` to
$`\operatorname{SO}(3) = \operatorname{SU}(2) / \{\pm 1\}` changes the integral lattice of the
maximal torus by index two. Let $`T' \le \operatorname{SO}(3)` be the circle of rotations about
$`e_3`, the range of {name}`TauCeti.SU2.rotationTorusHom`, and $`T = \varphi^{-1}(T')` its preimage,
which is the diagonal maximal torus of $`\operatorname{SU}(2)`
({name}`TauCeti.SU2.comap_toSO3_range_rotationTorusHom`). The Lie map of the double cover, packaged
as the smooth homomorphism {forward}`TauCeti.SU2.toSO3SmoothHom`, is bijective
({forward}`TauCeti.SU2.bijective_lieMap_toSO3SmoothHom`), so it restricts to a linear isomorphism
$`e : \mathfrak{t} \simeq \mathfrak{t}'` ({name}`TauCeti.Lie.lieSubalgebraOfSubgroupComapEquiv`). It
carries the period lattice $`\Lambda_{\mathbb{Z}}(T) = \{X \in \mathfrak{t} \mid \exp(2\pi X) = 1\}`
({name}`TauCeti.Lie.periodLatticeOfSubgroup`) onto a sublattice of index two of
$`\Lambda_{\mathbb{Z}}(T')`
({forward (full := TauCeti.SU2.relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_toSO3SmoothHom)}`relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_toSO3SmoothHom`,
in the namespace {name}`TauCeti.SU2`). This is the index theorem for central isogenies
({name}`TauCeti.Lie.relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup`): $`T`
is connected, being a circle, and the index is the order of the kernel $`\{\pm 1\}` of the double
cover ({name}`TauCeti.SU2.natCard_center`): a period $`Y` of $`T'` comes from a period of $`T`
exactly when $`\exp(2\pi e^{-1} Y)`, an element of the kernel, is $`1` rather than $`-1`. Dually,
the characters of $`T` that descend to $`T'` are the even ones
({name}`TauCeti.SU2.forall_apply_eq_of_toSO3_torusHom_eq_iff`).

As for the special unitary groups, matrices carry the $`\mathcal{l}^2` operator norm: the statements
are made with {syntax command}`open scoped Matrix.Norms.L2Operator` and the local instance
{name}`Matrix.l2OpNormedAlgebraReal`.

## Main definitions

* {forward}`TauCeti.SU2.toSO3SmoothHom`: the double cover
  $`\operatorname{SU}(2) \to \operatorname{SO}(3)` as a smooth homomorphism.

## Main results

* {forward}`TauCeti.SU2.bijective_groupLieAlgebraMap_toSO3`: the differential of
  $`\operatorname{SU}(2) \to \operatorname{SO}(3)` at the identity is bijective.
* {forward}`TauCeti.SU2.mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff`,
  {forward}`TauCeti.SU2.stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two`: the coadjoint
  stabilizers of $`\nu_m \circ d\varphi`, and the maximal torus as the stabilizer of
  $`\nu_{c e_3} \circ d\varphi`.
* {forward}`TauCeti.SU2.bijective_lieMap_toSO3SmoothHom`: the Lie map of the double cover is
  bijective.
* {forward (full := TauCeti.SU2.relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_toSO3SmoothHom)}`relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_toSO3SmoothHom`,
  in the namespace {name}`TauCeti.SU2`: the period lattice of the maximal torus of
  $`\operatorname{SU}(2)` maps onto a sublattice of index two of the period lattice of the maximal
  torus of $`\operatorname{SO}(3)`.

## References

* B. C. Hall, _Lie Groups, Lie Algebras, and Representations_, 2nd ed., Springer GTM 222 (2015),
  Section 1.4 (the homomorphism $`\operatorname{SU}(2) \to \operatorname{SO}(3)`).
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, second edition, Springer,
  1999, Sections 9.2 and 14.2 ($`\operatorname{SU}(2)`, $`\operatorname{SO}(3)` and their coadjoint
  actions).
* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, § 7 (the integral lattices of $`\operatorname{SU}(2)`
  and $`\operatorname{SO}(3)`).
-/

public section

open Function Matrix
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace TauCeti.SU2

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Matrix.l2OpNormedAlgebraReal

/-- The model space of `SU(2)`. -/
local notation "I₂" => Matrix.specialUnitaryGroup.model (Fin 2) ℂ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- *The differential of the double cover $`\operatorname{SU}(2) \to \operatorname{SO}(3)` at the
identity is bijective.* The double cover is a covering map, hence a local homeomorphism and so a
local diffeomorphism of Lie groups, whose differential is invertible. -/
theorem bijective_groupLieAlgebraMap_toSO3 : Bijective (toSO3.groupLieAlgebraMap I₂ I₃) := by
  -- The Lie algebra map is the differential at the identity.
  have h : ⇑(toSO3.groupLieAlgebraMap I₂ I₃) = mfderiv I₂ I₃ toSO3 1 :=
    funext (toSO3.groupLieAlgebraMap_apply I₂)
  rw [h]
  exact ((toSO3.isLocalDiffeomorph_of_isLocalHomeomorph I₂ I₃
    isCoveringMap_toSO3.isLocalHomeomorph 1).isInvertible_mfderiv (by simp)).bijective

/-- The differential of the double cover at the identity, as a linear map. -/
local notation "dφ" => ContinuousLinearMap.toLinearMap (MonoidHom.groupLieAlgebraMap toSO3 I₂ I₃)

/-- The coadjoint stabilizers in `SU(2)`. -/
local notation "Stab" => Representation.stabilizer (Lie.coadjointRepresentation ℝ I₂ SU2)

/-- *The coadjoint stabilizer of $`\nu_m \circ d\varphi` in $`\operatorname{SU}(2)` is the preimage
of the rotations fixing {lean}`m`.* -/
theorem mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff {m : Fin 3 → ℝ} {g : SU2} :
    g ∈ Stab ((specialOrthogonalThreeDualEquiv m).comp dφ) ↔
      (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = m := by
  rw [toSO3.stabilizer_coadjointRepresentation_comp_groupLieAlgebraMap
      bijective_groupLieAlgebraMap_toSO3.surjective, Subgroup.mem_comap,
    mem_stabilizer_coadjointRepresentation_specialOrthogonalThreeDualEquiv_iff]

/-- *The coadjoint stabilizer of $`\nu_{c e_3} \circ d\varphi` in $`\operatorname{SU}(2)` is the
diagonal maximal torus*, for $`c \ne 0`. It contains the kernel $`\{\pm 1\}` of the double cover and
double covers the circle of rotations about $`e_3`. -/
theorem stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two {c : ℝ} (hc : c ≠ 0) :
    Stab ((specialOrthogonalThreeDualEquiv (c • Pi.single 2 1)).comp dφ) = torus := by
  ext g
  rw [mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff, mulVec_smul,
    smul_right_injective _ hc |>.eq_iff, toSO3_mulVec_single_two_eq_self_iff]

/-! ### Period lattices of the maximal tori -/

/-- The double cover $`\operatorname{SU}(2) \to \operatorname{SO}(3)` as a smooth homomorphism of
Lie groups: a continuous homomorphism of Lie groups is smooth
({name}`ContinuousMonoidHom.toContMDiffMonoidMorphism`). -/
noncomputable def toSO3SmoothHom :
    ContMDiffMonoidMorphism I₂ I₃ ∞ SU2 (specialOrthogonalGroup (Fin 3) ℝ) :=
  (ContinuousMonoidHom.mk toSO3 continuous_toSO3).toContMDiffMonoidMorphism I₂ I₃

@[simp]
theorem coe_toSO3SmoothHom : ⇑toSO3SmoothHom = toSO3 := by
  rw [toSO3SmoothHom, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism, ContinuousMonoidHom.coe_mk]

@[simp]
theorem toMonoidHom_toSO3SmoothHom : toSO3SmoothHom.toMonoidHom = toSO3 :=
  MonoidHom.ext fun g ↦ by rw [ContMDiffMonoidMorphism.coe_toMonoidHom, coe_toSO3SmoothHom]

/-- *The Lie map of the double cover $`\operatorname{SU}(2) \to \operatorname{SO}(3)` is bijective*,
since the double cover is a covering map, hence a local homeomorphism. -/
theorem bijective_lieMap_toSO3SmoothHom : Bijective (lieMap toSO3SmoothHom) :=
  toSO3SmoothHom.isLocalHomeomorph_iff_lieMap_bijective.1
    (coe_toSO3SmoothHom ▸ isCoveringMap_toSO3.isLocalHomeomorph)

/-- The preimage in $`\operatorname{SU}(2)` of the rotations about $`e_3` is commutative: it is the
diagonal maximal torus ({name}`TauCeti.SU2.comap_toSO3_range_rotationTorusHom`). -/
instance : IsMulCommutative (rotationTorusHom.range.comap toSO3SmoothHom.toMonoidHom) := by
  rw [toMonoidHom_toSO3SmoothHom, comap_toSO3_range_rotationTorusHom]
  infer_instance

/-- *Passing from $`\operatorname{SU}(2)` to $`\operatorname{SO}(3)` changes the period lattice of
the maximal torus by index two.* Let $`T'` be the circle of rotations about $`e_3` and $`T` its
preimage in $`\operatorname{SU}(2)`, the diagonal maximal torus. The restriction
$`e : \mathfrak{t} \simeq \mathfrak{t}'` of the Lie map of the double cover carries the period
lattice $`\Lambda_{\mathbb{Z}}(T) = \{X \in \mathfrak{t} \mid \exp(2\pi X) = 1\}` onto a sublattice
of index two of $`\Lambda_{\mathbb{Z}}(T')`: the order of the kernel $`\{\pm 1\}`. -/
theorem relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_toSO3SmoothHom :
    ((Lie.periodLatticeOfSubgroup (I := I₂)
        (rotationTorusHom.range.comap toSO3SmoothHom.toMonoidHom)).map
        (Lie.lieSubalgebraOfSubgroupComapEquiv toSO3SmoothHom bijective_lieMap_toSO3SmoothHom
          isClosed_range_rotationTorusHom).toLinearMap.toAddMonoidHom).relIndex
        (Lie.periodLatticeOfSubgroup rotationTorusHom.range) = 2 := by
  -- The preimage `T` is the image of the connected circle, and the kernel is the center `{±1}`.
  have hconn : IsPreconnected
      ((rotationTorusHom.range.comap toSO3SmoothHom.toMonoidHom : Subgroup SU2) : Set SU2) := by
    rw [toMonoidHom_toSO3SmoothHom, comap_toSO3_range_rotationTorusHom]
    exact isConnected_torus.isPreconnected
  have hker : toSO3SmoothHom.ker = Subgroup.center SU2 := by
    rw [← ker_toSO3, ← toMonoidHom_toSO3SmoothHom]
  rw [Lie.relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup _ _ _ hconn, hker,
    natCard_center]

end TauCeti.SU2
