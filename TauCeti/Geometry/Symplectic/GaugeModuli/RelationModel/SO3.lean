/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Basic
public import TauCeti.RepresentationTheory.SurfaceGroup.SO3
import TauCeti.Topology.Algebra.GroupAction.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\operatorname{SO}(3)` holonomy model as a quotient of the $`\operatorname{SU}(2)` relation
moduli

A flat $`\operatorname{SO}(3)`-connection on a closed oriented surface of genus $`g` has holonomy a
tuple $`(a_1, b_1, \ldots, a_g, b_g)` of $`\operatorname{SO}(3)` with
$`[a_1, b_1] \cdots [a_g, b_g] = 1`, determined up to simultaneous conjugation. Such tuples fall
into the two classes {forward_lean}`TauCeti.relationSetSO3 1 g` ($`w_2 = 0`) and
{forward_lean}`TauCeti.relationSetSO3 (-1) g` ($`w_2 \ne 0`), the images under the double cover
{name}`TauCeti.toSO3Tuple` of the twisted $`\operatorname{SU}(2)` relation sets
{forward_lean}`TauCeti.relationSet 2 ζ g`. This file defines the *$`\operatorname{SO}(3)` holonomy
model* of class $`\zeta`,

$`\operatorname{relationModuliSO3}(\zeta, g) = \operatorname{relationSetSO3}(\zeta, g) / \operatorname{SO}(3)`,

with the quotient topology, and identifies it with the quotient of the $`\operatorname{SU}(2)`
relation moduli {forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli 2 ζ g`, that is
$`\operatorname{relationSet}(2, \zeta, g) / \operatorname{SU}(2)`, by the central-twist group
$`(Z(\operatorname{SU}(2)) \times Z(\operatorname{SU}(2)))^g \cong (\mathbb{Z} / 2)^{2g}`, which
multiplies the entries by signs.

* *The projection.* Sending the class of a tuple of $`\operatorname{SU}(2)` to the class of its
  image gives a continuous surjection {forward}`TauCeti.GaugeModuli.relationModuliToSO3` from
  {forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli 2 ζ g` to
  {forward_lean (ns := TauCeti.GaugeModuli)}`relationModuliSO3 ζ g`
  ({forward}`TauCeti.GaugeModuli.continuous_relationModuliToSO3`,
  {forward}`TauCeti.GaugeModuli.relationModuliToSO3_surjective`). Its fibres are exactly the orbits
  of the central twists
  ({forward}`TauCeti.GaugeModuli.relationModuliToSO3_eq_relationModuliToSO3_iff`): two tuples of
  $`\operatorname{SU}(2)` have conjugate images in $`\operatorname{SO}(3)` exactly when they differ
  by signs followed by a simultaneous conjugation
  ({forward}`TauCeti.GaugeModuli.mk_relationSetToSO3_eq_mk_iff`), since every rotation lifts to
  $`\operatorname{SU}(2)` and two lifts of a tuple differ by signs.
* *The homeomorphism.* The induced map from the twist quotient is a homeomorphism
  ({forward}`TauCeti.GaugeModuli.relationModuliSO3EquivCenterTwistQuotient`). Indeed the double
  cover is a continuous surjection from the compact
  {forward_lean (ns := TauCeti.GaugeModuli)}`relationSet 2 ζ g` onto the Hausdorff
  {forward_lean (ns := TauCeti.GaugeModuli)}`relationSetSO3 ζ g`, hence a quotient map, so both
  spaces are quotients of {forward_lean (ns := TauCeti.GaugeModuli)}`relationSet 2 ζ g` by the same
  relation. Consequently the $`\operatorname{SO}(3)` holonomy model is Hausdorff, the twist group
  being finite ({forward}`TauCeti.GaugeModuli.instT2SpaceRelationModuliSO3`); it is compact as a
  quotient of the compact {forward_lean (ns := TauCeti.GaugeModuli)}`relationSetSO3 ζ g`
  ({forward}`TauCeti.GaugeModuli.isCompact_relationSetSO3`).
* *Stabilizers.* For {forward_lean (ns := TauCeti.GaugeModuli)}`x ∈ relationSet 2 ζ g`, the central
  twist of a stabilizer element ({name}`TauCeti.stabilizerCenterTwist`) maps the
  $`\operatorname{SO}(3)`-stabilizer of the image of $`x` onto the stabilizer of the class of $`x`
  under central twists ({forward}`TauCeti.GaugeModuli.range_stabilizerCenterTwist`). In the class
  $`w_2 \ne 0` this map is injective, so the two stabilizers are isomorphic
  ({forward}`TauCeti.GaugeModuli.stabilizerCenterTwistEquiv`).

Since $`-1` is a primitive square root of unity,
{forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli 2 (-1) g` is a compact smooth manifold
({name (scope := "TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Quotient")}`TauCeti.GaugeModuli.isManifold_relationModuli`),
of dimension $`(2g - 2)(2^2 - 1) = 6g - 6` when it is nonempty
({name (scope := "TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Quotient")}`TauCeti.GaugeModuli.finrank_quotientModelSpace_conjAct_relationSet`).
So the holonomy model of the flat $`\operatorname{SO}(3)`-connections of class $`w_2 \ne 0` is the
quotient of that manifold by a finite group acting continuously, whose stabilizer at each point is
the $`\operatorname{SO}(3)`-stabilizer of the corresponding holonomy. These stabilizers need not be
trivial: some are Klein four-groups
({name}`TauCeti.exists_mem_relationSetSO3_neg_one_nonempty_stabilizer_mulEquiv`). The comparison of
the holonomy model with flat $`\operatorname{SO}(3)`-connections modulo gauge is not treated here.

## Main definitions

* {forward}`TauCeti.GaugeModuli.relationModuliSO3`: the $`\operatorname{SO}(3)` holonomy model
  $`\operatorname{relationSetSO3}(\zeta, g) / \operatorname{SO}(3)`.
* {forward}`TauCeti.GaugeModuli.relationModuliToSO3`: the projection from
  {forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli 2 ζ g`.
* {forward}`TauCeti.GaugeModuli.relationModuliSO3EquivCenterTwistQuotient`: the homeomorphism with
  the quotient of {forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli 2 ζ g` by central
  twists.
* {forward}`TauCeti.GaugeModuli.stabilizerCenterTwistEquiv`: in the class $`w_2 \ne 0`, the
  isomorphism of the $`\operatorname{SO}(3)`-stabilizer of a holonomy with the twist stabilizer of a
  lift.

## References

* W. M. Goldman, _Topological components of spaces of representations_, Inventiones Mathematicae 93
  (1988), 557–607, §2 (the obstruction class $`w_2` and the lift to $`\operatorname{SU}(2)`).
* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces_, Duke
  Mathematical Journal 80 (1995), 737–756, §§1–2.
-/

public section

open Topology

namespace TauCeti

namespace GaugeModuli

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The central-twist group `(Z(SU(2)) × Z(SU(2)))^g`, acting on tuples of `SU(2)` by signs. -/
local notation "CenterTwist" g:max => Fin g → Subgroup.center SU2 × Subgroup.center SU2

variable {ζ : ℂ} {g : ℕ}

/-! ### The $`\operatorname{SO}(3)` relation sets as topological spaces -/

/-- The $`\operatorname{SO}(3)` relation set of class {lean}`ζ` is compact, as the image of the
compact {lean}`relationSet 2 ζ g` under the double cover. -/
theorem isCompact_relationSetSO3 (ζ : ℂ) (g : ℕ) : IsCompact (relationSetSO3 ζ g) := by
  have h : relationSetSO3 ζ g = toSO3Tuple g '' relationSet 2 ζ g :=
    Set.ext fun _ ↦ mem_relationSetSO3
  exact h ▸ (isCompact_relationSet 2 ζ g).image (continuous_toSO3Tuple g)

instance instCompactSpaceRelationSetSO3 (ζ : ℂ) (g : ℕ) : CompactSpace (relationSetSO3 ζ g) :=
  isCompact_iff_compactSpace.mp (isCompact_relationSetSO3 ζ g)

/-- The double cover, restricted to the relation sets of class {lean}`ζ`: a tuple of
{lean}`relationSet 2 ζ g` is sent to its image in {lean}`relationSetSO3 ζ g`. -/
noncomputable def relationSetToSO3 (ζ : ℂ) (g : ℕ) : relationSet 2 ζ g → relationSetSO3 ζ g :=
  fun x ↦ ⟨toSO3Tuple g x, toSO3Tuple_mem_relationSetSO3_iff.mpr x.property⟩

@[simp]
theorem coe_relationSetToSO3 (x : relationSet 2 ζ g) :
    (relationSetToSO3 ζ g x : Fin g → SO3 × SO3) = toSO3Tuple g x :=
  (rfl)

/-- The double cover commutes with simultaneous conjugation. -/
theorem relationSetToSO3_conjAct_smul (u : SU2) (x : relationSet 2 ζ g) :
    relationSetToSO3 ζ g (ConjAct.toConjAct u • x) =
      ConjAct.toConjAct (SU2.toSO3 u) • relationSetToSO3 ζ g x := by
  apply Subtype.ext
  rw [coe_relationSetToSO3, coe_conjAct_smul_relationSetSO3, coe_relationSetToSO3,
    coe_conjAct_smul_relationSet, toSO3Tuple_conjAct_smul]

/-- The double cover is invariant under central twists. -/
@[simp]
theorem relationSetToSO3_centerTwist_smul (ε : CenterTwist g) (x : relationSet 2 ζ g) :
    relationSetToSO3 ζ g (ε • x) = relationSetToSO3 ζ g x :=
  Subtype.ext (toSO3Tuple_eq_toSO3Tuple_iff.mpr
    ⟨ε, funext fun j ↦ coe_centerTwist_smul_relationSet ε x j⟩).symm

/-- The double cover is continuous on the relation sets of class {lean}`ζ`. -/
theorem continuous_relationSetToSO3 (ζ : ℂ) (g : ℕ) : Continuous (relationSetToSO3 ζ g) :=
  ((continuous_toSO3Tuple g).comp continuous_subtypeVal).subtype_mk _

/-- Every tuple of the $`\operatorname{SO}(3)` relation set of class {lean}`ζ` lifts to
{lean}`relationSet 2 ζ g`. -/
theorem relationSetToSO3_surjective (ζ : ℂ) (g : ℕ) : Function.Surjective (relationSetToSO3 ζ g) :=
  fun y ↦
    let ⟨x, hx, hxy⟩ := mem_relationSetSO3.mp y.property
    ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- The double cover is a quotient map from {lean}`relationSet 2 ζ g` onto
{lean}`relationSetSO3 ζ g`, being a continuous surjection from a compact space onto a Hausdorff
space. -/
theorem isQuotientMap_relationSetToSO3 (ζ : ℂ) (g : ℕ) : IsQuotientMap (relationSetToSO3 ζ g) :=
  .of_surjective_continuous (relationSetToSO3_surjective ζ g) (continuous_relationSetToSO3 ζ g)

/-! ### The $`\operatorname{SO}(3)` holonomy model and its projection -/

/-- *The $`\operatorname{SO}(3)` holonomy model of class {lean}`ζ`.* The orbit quotient of
{lean}`relationSetSO3 ζ g` by simultaneous $`\operatorname{SO}(3)`-conjugation, with the quotient
topology. For $`\zeta = -1` this is the holonomy model of the flat
$`\operatorname{SO}(3)`-connections of class $`w_2 \ne 0` on a closed oriented surface of genus
{lean}`g`, and for $`\zeta = 1` that of the class $`w_2 = 0`. -/
abbrev relationModuliSO3 (ζ : ℂ) (g : ℕ) : Type :=
  MulAction.orbitRel.Quotient (ConjAct SO3) (relationSetSO3 ζ g)

/-- *Conjugate images in $`\operatorname{SO}(3)`.* Two tuples of {lean}`relationSet 2 ζ g` have the
same class in the $`\operatorname{SO}(3)` holonomy model exactly when one is obtained from the other
by a simultaneous conjugation in $`\operatorname{SU}(2)` followed by a central twist. -/
theorem mk_relationSetToSO3_eq_mk_iff {x y : relationSet 2 ζ g} :
    (Quotient.mk _ (relationSetToSO3 ζ g x) : relationModuliSO3 ζ g) =
        Quotient.mk _ (relationSetToSO3 ζ g y) ↔
      ∃ (ε : CenterTwist g) (u : ConjAct SU2), ε • u • x = y := by
  rw [MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  constructor
  · rintro ⟨R, hR⟩
    -- Lift the rotation to `SU(2)`; the conjugated lift and `y` then differ by signs.
    obtain ⟨u, hu⟩ := SU2.toSO3_surjective (ConjAct.ofConjAct R)
    have h : toSO3Tuple g (ConjAct.toConjAct u • x.val) = toSO3Tuple g y.val := by
      rw [toSO3Tuple_conjAct_smul, hu, ConjAct.toConjAct_ofConjAct, ← coe_relationSetToSO3,
        ← coe_relationSetToSO3, ← coe_conjAct_smul_relationSetSO3, hR]
    obtain ⟨ε, hε⟩ := toSO3Tuple_eq_toSO3Tuple_iff.mp h
    exact ⟨ε, ConjAct.toConjAct u, Subtype.ext (funext fun j ↦ (congrFun hε j).symm)⟩
  · rintro ⟨ε, u, rfl⟩
    obtain ⟨v, rfl⟩ := ConjAct.toConjAct.surjective u
    -- Signs do not change the image in `SO(3)`.
    exact ⟨ConjAct.toConjAct (SU2.toSO3 v), by
      rw [relationSetToSO3_centerTwist_smul, relationSetToSO3_conjAct_smul]⟩

/-- Two tuples of {lean}`relationSet 2 ζ g` have the same class in the $`\operatorname{SO}(3)`
holonomy model exactly when their classes in {lean}`relationModuli 2 ζ g` differ by a central twist.
-/
private theorem mk_relationSetToSO3_eq_mk_iff' {x y : relationSet 2 ζ g} :
    (Quotient.mk _ (relationSetToSO3 ζ g x) : relationModuliSO3 ζ g) =
        Quotient.mk _ (relationSetToSO3 ζ g y) ↔
      ∃ ε : CenterTwist g,
        ε • (Quotient.mk _ x : relationModuli 2 ζ g) = Quotient.mk _ y := by
  simp only [mk_relationSetToSO3_eq_mk_iff, MulAction.orbitRel.Quotient.smul_mk,
    quotient_mk_relationModuli_eq_iff]
  constructor
  · rintro ⟨ε, u, rfl⟩
    -- Twists commute with conjugation.
    exact ⟨ε, ConjAct.ofConjAct u, by
      rw [ConjAct.toConjAct_ofConjAct, smul_comm ε u x, coe_conjAct_smul_relationSet]⟩
  · rintro ⟨ε, u, hu⟩
    exact ⟨ε, ConjAct.toConjAct u, Subtype.ext (by
      rw [smul_comm ε, coe_conjAct_smul_relationSet]; exact hu)⟩

/-- *The projection to the $`\operatorname{SO}(3)` holonomy model.* The class of a tuple of
{lean}`relationSet 2 ζ g` modulo $`\operatorname{SU}(2)`-conjugation is sent to the class of its
image in $`\operatorname{SO}(3)` modulo $`\operatorname{SO}(3)`-conjugation. -/
noncomputable def relationModuliToSO3 (ζ : ℂ) (g : ℕ) :
    relationModuli 2 ζ g → relationModuliSO3 ζ g :=
  Quotient.lift (fun x ↦ Quotient.mk _ (relationSetToSO3 ζ g x)) fun x y hxy ↦ by
    obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
    exact mk_relationSetToSO3_eq_mk_iff.mpr ⟨1, u⁻¹, by rw [one_smul, inv_smul_smul]⟩

@[simp]
theorem relationModuliToSO3_mk (x : relationSet 2 ζ g) :
    relationModuliToSO3 ζ g (Quotient.mk _ x) = Quotient.mk _ (relationSetToSO3 ζ g x) :=
  (rfl)

/-- The composite of the quotient maps
{lean}`relationSet 2 ζ g → relationModuli 2 ζ g → relationModuliSO3 ζ g` is the composite
{lean}`relationSet 2 ζ g → relationSetSO3 ζ g → relationModuliSO3 ζ g`, which is a quotient map. -/
private theorem isQuotientMap_relationModuliToSO3_comp :
    IsQuotientMap (relationModuliToSO3 ζ g ∘ Quotient.mk _) :=
  isQuotientMap_quotient_mk'.comp (isQuotientMap_relationSetToSO3 ζ g)

/-- The projection to the $`\operatorname{SO}(3)` holonomy model is continuous. -/
theorem continuous_relationModuliToSO3 (ζ : ℂ) (g : ℕ) : Continuous (relationModuliToSO3 ζ g) :=
  continuous_quotient_mk'.comp (continuous_relationSetToSO3 ζ g) |>.quotient_lift _

/-- The projection to the $`\operatorname{SO}(3)` holonomy model is surjective: every holonomy of
class {lean}`ζ` lifts to $`\operatorname{SU}(2)`. -/
theorem relationModuliToSO3_surjective (ζ : ℂ) (g : ℕ) :
    Function.Surjective (relationModuliToSO3 ζ g) :=
  isQuotientMap_relationModuliToSO3_comp.surjective.of_comp

/-- *The fibres of the projection are the orbits of the central twists.* -/
theorem relationModuliToSO3_eq_relationModuliToSO3_iff {p q : relationModuli 2 ζ g} :
    relationModuliToSO3 ζ g p = relationModuliToSO3 ζ g q ↔ ∃ ε : CenterTwist g, ε • p = q := by
  induction p using Quotient.inductionOn
  induction q using Quotient.inductionOn
  exact mk_relationSetToSO3_eq_mk_iff'

/-- The projection to the $`\operatorname{SO}(3)` holonomy model is invariant under central twists.
-/
@[simp]
theorem relationModuliToSO3_smul (ε : CenterTwist g) (p : relationModuli 2 ζ g) :
    relationModuliToSO3 ζ g (ε • p) = relationModuliToSO3 ζ g p :=
  (relationModuliToSO3_eq_relationModuliToSO3_iff.mpr ⟨ε, rfl⟩).symm

/-! ### The homeomorphism with the twist quotient -/

/-- The projection to the $`\operatorname{SO}(3)` holonomy model is a quotient map, its composite
with the quotient map from {lean}`relationSet 2 ζ g` being one. -/
private theorem isQuotientMap_relationModuliToSO3 : IsQuotientMap (relationModuliToSO3 ζ g) :=
  .of_comp continuous_quotient_mk' (continuous_relationModuliToSO3 ζ g)
    isQuotientMap_relationModuliToSO3_comp

/-- The fibres of the projection, in the orbit form used by
{name}`Topology.IsQuotientMap.orbitRelQuotientHomeomorph`. -/
private theorem relationModuliToSO3_eq_iff_mem_orbit (p q : relationModuli 2 ζ g) :
    relationModuliToSO3 ζ g p = relationModuliToSO3 ζ g q ↔
      p ∈ MulAction.orbit (CenterTwist g) q :=
  eq_comm.trans (relationModuliToSO3_eq_relationModuliToSO3_iff.trans MulAction.mem_orbit_iff.symm)

/-- *The $`\operatorname{SO}(3)` holonomy model is the twist quotient of the $`\operatorname{SU}(2)`
relation moduli.* The $`\operatorname{SO}(3)` holonomy model of class {lean}`ζ` is homeomorphic to
the quotient of {lean}`relationModuli 2 ζ g` by the central twists
$`(Z(\operatorname{SU}(2)) \times Z(\operatorname{SU}(2)))^g`. -/
noncomputable def relationModuliSO3EquivCenterTwistQuotient (ζ : ℂ) (g : ℕ) :
    relationModuliSO3 ζ g ≃ₜ MulAction.orbitRel.Quotient (CenterTwist g) (relationModuli 2 ζ g) :=
  (isQuotientMap_relationModuliToSO3.orbitRelQuotientHomeomorph
    relationModuliToSO3_eq_iff_mem_orbit).symm

@[simp]
theorem relationModuliSO3EquivCenterTwistQuotient_symm_mk (p : relationModuli 2 ζ g) :
    (relationModuliSO3EquivCenterTwistQuotient ζ g).symm (Quotient.mk _ p) =
      relationModuliToSO3 ζ g p :=
  isQuotientMap_relationModuliToSO3.orbitRelQuotientHomeomorph_mk _ p

@[simp]
theorem relationModuliSO3EquivCenterTwistQuotient_relationModuliToSO3 (p : relationModuli 2 ζ g) :
    relationModuliSO3EquivCenterTwistQuotient ζ g (relationModuliToSO3 ζ g p) =
      Quotient.mk _ p :=
  isQuotientMap_relationModuliToSO3.orbitRelQuotientHomeomorph_symm_apply _ p

@[simp]
theorem relationModuliSO3EquivCenterTwistQuotient_mk_relationSetToSO3 (x : relationSet 2 ζ g) :
    relationModuliSO3EquivCenterTwistQuotient ζ g (Quotient.mk _ (relationSetToSO3 ζ g x)) =
      Quotient.mk _ (Quotient.mk _ x) :=
  relationModuliSO3EquivCenterTwistQuotient_relationModuliToSO3 (Quotient.mk _ x)

/-- The quotient of {lean}`relationModuli 2 ζ g` by the central twists is Hausdorff, the twist group
being finite. -/
instance instT2SpaceCenterTwistQuotientRelationModuli (ζ : ℂ) (g : ℕ) :
    T2Space (MulAction.orbitRel.Quotient (CenterTwist g) (relationModuli 2 ζ g)) :=
  have := properSMul_of_compactSpace (CenterTwist g) (relationModuli 2 ζ g)
  inferInstance

/-- The $`\operatorname{SO}(3)` holonomy model is Hausdorff. -/
instance instT2SpaceRelationModuliSO3 (ζ : ℂ) (g : ℕ) : T2Space (relationModuliSO3 ζ g) :=
  (relationModuliSO3EquivCenterTwistQuotient ζ g).isEmbedding.t2Space

/-! ### Stabilizers -/

/-- *$`\operatorname{SO}(3)`-stabilizers as twist stabilizers.* For
{forward_lean}`x ∈ relationSet 2 ζ g`, the central twist ({name}`TauCeti.stabilizerCenterTwist`)
maps the $`\operatorname{SO}(3)`-stabilizer of the image of {lean}`x` onto the stabilizer of the
class of {lean}`x` in {lean}`relationModuli 2 ζ g` under central twists: a rotation fixing the image
lifts to an element of $`\operatorname{SU}(2)` conjugating {lean}`x` to its twist, and conversely.
-/
theorem range_stabilizerCenterTwist (x : relationSet 2 ζ g) :
    (stabilizerCenterTwist x.val).range =
      MulAction.stabilizer (CenterTwist g) (Quotient.mk _ x : relationModuli 2 ζ g) := by
  ext ε
  rw [MonoidHom.mem_range, MulAction.mem_stabilizer_iff, MulAction.orbitRel.Quotient.smul_mk,
    eq_comm, quotient_mk_relationModuli_eq_iff]
  constructor
  · rintro ⟨R, rfl⟩
    obtain ⟨u, hu⟩ := SU2.toSO3_surjective (ConjAct.ofConjAct (R : ConjAct SO3))
    exact ⟨u, conjAct_smul_eq_stabilizerCenterTwist R hu⟩
  · rintro ⟨u, hu⟩
    -- The rotation of the conjugating element fixes the image of `x`, with twist `ε`.
    have hR : ConjAct.toConjAct (SU2.toSO3 u) ∈
        MulAction.stabilizer (ConjAct SO3) (toSO3Tuple g x.val) := by
      rw [MulAction.mem_stabilizer_iff, ← toSO3Tuple_conjAct_smul, hu]
      rw [← coe_relationSetToSO3, relationSetToSO3_centerTwist_smul, coe_relationSetToSO3]
    refine ⟨⟨_, hR⟩, IsCancelSMul.right_cancel _ _ x (Subtype.ext ?_)⟩
    rw [← hu, conjAct_smul_eq_stabilizerCenterTwist ⟨_, hR⟩ (ConjAct.ofConjAct_toConjAct _).symm]
    exact funext fun j ↦ coe_centerTwist_smul_relationSet _ x j

/-- *Stabilizers in the class $`w_2 \ne 0`.* For {forward_lean}`x ∈ relationSet 2 (-1) g`, the
$`\operatorname{SO}(3)`-stabilizer of the image of {lean}`x` is isomorphic, through the central
twist {name}`TauCeti.stabilizerCenterTwist`, to the stabilizer of the class of {lean}`x` in
{lean}`relationModuli 2 (-1) g` under central twists. -/
noncomputable def stabilizerCenterTwistEquiv (x : relationSet 2 (-1) g) :
    MulAction.stabilizer (ConjAct SO3) (toSO3Tuple g x.val) ≃*
      MulAction.stabilizer (CenterTwist g) (Quotient.mk _ x : relationModuli 2 (-1) g) :=
  (MonoidHom.ofInjective (stabilizerCenterTwist_injective x.property)).trans
    (MulEquiv.subgroupCongr (range_stabilizerCenterTwist x))

@[simp]
theorem coe_stabilizerCenterTwistEquiv_apply (x : relationSet 2 (-1) g)
    (R : MulAction.stabilizer (ConjAct SO3) (toSO3Tuple g x.val)) :
    (stabilizerCenterTwistEquiv x R : CenterTwist g) = stabilizerCenterTwist x.val R :=
  (rfl)

end GaugeModuli

end TauCeti
