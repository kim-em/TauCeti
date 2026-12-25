/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.OpenSubgroup
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Inflation
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Units
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.NumberTheory.ClassFieldTheory.Formation.InflationRestriction
import scripts.DocRoles

set_option doc.verso true

/-!
# The local invariant of a finite normal layer of the units formation

Let $`K` be a field with separable closure $`K^s` and absolute Galois group $`G_K`, and let
$`V \triangleleft U` be a finite normal layer of open subgroups of $`G_K` in the formation
{name}`TauCeti.ClassFieldTheory.unitsFormation` $`K` of $`(K^s)^x`; in field notation it is the
finite Galois extension $`E'/E` of the fixed fields of $`U` and $`V`. This file carries the second
cohomology $`H^2(U / V, ((K^s)^x)^V)` of the layer into the continuous cohomology $`H^2(U, (K^s)^x)`
of the ground subgroup by the inflation {name}`TauCeti.ClassFieldTheory.NormalLayer.explicitInfl2`
of a layer, read on $`(K^s)^x` through the coefficient dictionary
$`\operatorname{unitsCoeffEquivUnitsFormation}(K)`, and, for a nonarchimedean local field $`K`,
composes with the local invariant {name}`TauCeti.ClassFieldTheory.subgroupInvMap` of $`U` to obtain
the *invariant of the layer*

$`\operatorname{inv}_{E'/E} : H^2(U / V, ((K^s)^x)^V) \to \mathbb{Q}/\mathbb{Z}`

({forward (full := TauCeti.ClassFieldTheory.layerInv)}`layerInv`). This is the invariant map of a
layer that the class-formation axioms for $`\operatorname{unitsFormation}(K)` constrain, and this
file proves the properties of it that come from Hilbert 90 and from the restriction and
corestriction squares of the local invariant:

* it is injective
  ({forward (full := TauCeti.ClassFieldTheory.layerInv_injective)}`layerInv_injective`), because
  inflation into $`H^2(U, (K^s)^x)` is injective by Hilbert 90 for $`V`
  ({name (full := TauCeti.ClassFieldTheory.NormalLayer.explicitInfl2_injective_of_subsingleton)}`NormalLayer.explicitInfl2_injective_of_subsingleton`);
* its values have order dividing the degree $`[U : V]`
  ({forward (full := TauCeti.ClassFieldTheory.degree_nsmul_layerInv)}`degree_nsmul_layerInv`),
  because restriction to $`V` kills inflated classes
  ({name (full := TauCeti.ClassFieldTheory.NormalLayer.explicitMap2_explicitInfl2_eq_zero)}`NormalLayer.explicitMap2_explicitInfl2_eq_zero`)
  and multiplies the invariant by $`[U : V]`;
* restriction to an intermediate ground field multiplies it by the relative degree
  ({forward (full := TauCeti.ClassFieldTheory.layerInv_cohomologyRes)}`layerInv_cohomologyRes`), and
  inflation to a larger top field does not change it
  ({forward (full := TauCeti.ClassFieldTheory.layerInv_cohomologyInfl)}`layerInv_cohomologyInfl`),
  because inflation into the cohomology of the ground subgroup is compatible with both operations on
  layers
  ({name (full := TauCeti.ClassFieldTheory.NormalLayer.explicitInfl2_cohomologyRes)}`NormalLayer.explicitInfl2_cohomologyRes`,
  {name (full := TauCeti.ClassFieldTheory.NormalLayer.explicitInfl2_cohomologyInfl)}`NormalLayer.explicitInfl2_cohomologyInfl`);
* its range is exactly the subgroup of $`\mathbb{Q}/\mathbb{Z}` of order $`[U : V]`
  ({forward (full := TauCeti.ClassFieldTheory.range_layerInv)}`range_layerInv`). Every class of
  $`H^2(U, (K^s)^x)` is inflated from a layer $`V' \triangleleft U` with $`V' \le V`
  ({name (full := TauCeti.ClassFieldTheory.NormalLayer.exists_explicitInfl2_eq)}`NormalLayer.exists_explicitInfl2_eq`),
  and by the inflation-restriction sequence of the refinement $`V' \triangleleft U` of
  $`V \triangleleft U`
  ({name (full := TauCeti.ClassFieldTheory.LayerRefinement.range_cohomologyInfl_eq_ker_cohomologyRes)}`LayerRefinement.range_cohomologyInfl_eq_ker_cohomologyRes`)
  together with Hilbert 90, a class of $`V' \triangleleft U` whose restriction to
  $`V' \triangleleft V` vanishes comes from $`V \triangleleft U`;
* conjugation by $`g : G_K` preserves it
  ({forward (full := TauCeti.ClassFieldTheory.layerInv_conjugateCohomologyIso)}`layerInv_conjugateCohomologyIso`),
  because inflation carries the conjugation of layers to the conjugation
  $`H^2(U, (K^s)^x) \to H^2(gUg^{-1}, (K^s)^x)`
  ({name (full := TauCeti.ClassFieldTheory.NormalLayer.explicitInfl2_conjugateCohomologyIso)}`NormalLayer.explicitInfl2_conjugateCohomologyIso`),
  which preserves the local invariant
  ({name (full := TauCeti.ClassFieldTheory.subgroupInvMap_explicitMap2_of_conj)}`subgroupInvMap_explicitMap2_of_conj`).

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.layerInv` of $`K` and $`L`: the invariant of a layer, for a
  nonarchimedean local field $`K`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.layerInv_injective`: the invariant of a layer is injective.
* {forward}`TauCeti.ClassFieldTheory.degree_nsmul_layerInv`: the invariant of a layer is killed by
  its degree.
* {forward}`TauCeti.ClassFieldTheory.layerInv_cohomologyRes`: restriction multiplies the invariant
  by the relative degree.
* {forward}`TauCeti.ClassFieldTheory.layerInv_cohomologyInfl`: inflation preserves the invariant.
* {forward}`TauCeti.ClassFieldTheory.range_layerInv`: the invariants of a layer form the subgroup of
  $`\mathbb{Q}/\mathbb{Z}` of order its degree.
* {forward}`TauCeti.ClassFieldTheory.layerInv_conjugateCohomologyIso`: conjugation preserves the
  invariant.

## Implementation notes

The continuous cohomology of the ground subgroup is that of its underlying subgroup
{name}`OpenSubgroup.toSubgroup` of $`G_K`, as in {name}`TauCeti.ClassFieldTheory.subgroupInvMap`,
and the Galois group of the layer is read as the quotient of that subgroup by
{name}`Subgroup.subgroupOf` of the subgroup {name}`OpenSubgroup.toSubgroup` of the top
{name}`TauCeti.ClassFieldTheory.NormalLayer.top` of $`L` in that of its ground
{name}`TauCeti.ClassFieldTheory.NormalLayer.ground`; this quotient is definitionally the Galois
group {name}`TauCeti.ClassFieldTheory.NormalLayer.Gal` of the layer. Inflation from a layer is the
generic construction of {module}`TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Inflation` at
the coefficient dictionary $`\operatorname{unitsCoeffEquivUnitsFormation}(K)`, and so is its
compatibility with the conjugation of layers; only Hilbert 90 is specific to the formation of units
here.

## References

* E. Artin and J. Tate, _Class Field Theory_, Chapter XIV, §1.
* J.-P. Serre, _Local Fields_, Chapter XI, §1 and Chapter XIII, §3.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (1.6.7), for
  the injectivity of inflation in degree two.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open _root_.groupCohomology ContCohomology

variable {K : Type} [Field K]

/-! ### Inflation from a layer of the formation of units -/

section Inflation

variable (L : NormalLayer (AbsoluteGaloisGroup K))

/-- Hilbert 90 for the top subgroup $`V`, read as a subgroup of the ground subgroup $`U`. -/
private theorem subsingleton_H1_top :
    Subsingleton (H1 (L.top.toSubgroup.subgroupOf L.ground.toSubgroup) (UnitsCoeff K)) := by
  have := subsingleton_H1_unitsCoeff_of_isClosed K L.top.toSubgroup L.top.isClosed
  let φ : (L.top.toSubgroup.subgroupOf L.ground.toSubgroup) ≃ₜ* L.top.toSubgroup :=
    { toMulEquiv := Subgroup.subgroupOfEquivOfLe (OpenSubgroup.toSubgroup_le.2 L.top_le_ground)
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  exact (explicitMap1Equiv _ _ _ _ φ (AddEquiv.refl (UnitsCoeff K)) continuous_id continuous_id
    fun _ _ => rfl).symm.injective.subsingleton

end Inflation

/-! ### The invariant of a layer of the formation of units of a local field -/

section Invariant

variable (K) [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : NormalLayer (AbsoluteGaloisGroup K))

/-- *The invariant of a layer* $`V \triangleleft U` of the formation of units of a nonarchimedean
local field {lean}`K`: inflation {name}`NormalLayer.explicitInfl2` into $`H^2(U, (K^s)^x)` followed
by the local invariant {name}`subgroupInvMap` of the open subgroup $`U`. In field notation it is the
invariant
$`\operatorname{inv}_{E'/E} : H^2(\operatorname{Gal}(E'/E), E'^x) \to \mathbb{Q}/\mathbb{Z}` of the
finite Galois extension $`E'/E` that the layer cuts out. It is injective
({forward}`layerInv_injective`) with values killed by the degree ({forward}`degree_nsmul_layerInv`).
-/
def layerInv : L.H (unitsFormation K) 2 →+ AddCircle (1 : ℚ) :=
  (subgroupInvMap K L.ground.toSubgroup L.ground.isOpen).toAddMonoidHom.comp
    (L.explicitInfl2 (unitsCoeffEquivUnitsFormation K) (unitsCoeffEquivUnitsFormation_smul K))

/-- The invariant of a layer is the local invariant of the ground subgroup on the inflated
class. -/
theorem layerInv_apply (x : L.H (unitsFormation K) 2) :
    layerInv K L x = subgroupInvMap K L.ground.toSubgroup L.ground.isOpen
      (L.explicitInfl2 (unitsCoeffEquivUnitsFormation K) (unitsCoeffEquivUnitsFormation_smul K)
        x) :=
  (rfl)

/-- *The invariant of a layer is injective.* -/
theorem layerInv_injective : Function.Injective (layerInv K L) :=
  have := subsingleton_H1_top L
  (subgroupInvMap K L.ground.toSubgroup L.ground.isOpen).injective.comp
    (L.explicitInfl2_injective_of_subsingleton _ _)

/-- *The invariant of a layer is killed by its degree*:
$`[U : V] \cdot \operatorname{inv}_{E'/E}(x) = 0`, so the invariants of a layer lie in the subgroup
of $`\mathbb{Q}/\mathbb{Z}` of order $`[U : V]`. -/
theorem degree_nsmul_layerInv (x : L.H (unitsFormation K) 2) :
    L.degree • layerInv K L x = 0 := by
  rw [layerInv_apply, L.degree_eq_relIndex, ← subgroupInvMap_explicitMap2_subgroupInclusion K
    L.ground.toSubgroup L.top.toSubgroup L.ground.isOpen L.top.isOpen
    (OpenSubgroup.toSubgroup_le.2 L.top_le_ground), NormalLayer.explicitMap2_explicitInfl2_eq_zero,
    map_zero]

/-- *Restriction multiplies the invariant by the relative degree*: for a restriction of a layer to
an intermediate ground field $`E''`,
$`\operatorname{inv}_{E'/E''}(\operatorname{res}(x)) = [E'' : E] \cdot \operatorname{inv}_{E'/E}(x)`.
-/
@[simp]
theorem layerInv_cohomologyRes {small big : NormalLayer (AbsoluteGaloisGroup K)}
    (T : LayerRestriction small big) (x : big.H (unitsFormation K) 2) :
    layerInv K small (T.cohomologyRes (unitsFormation K) 2 x) =
      T.relativeDegree • layerInv K big x := by
  rw [layerInv_apply, NormalLayer.explicitInfl2_cohomologyRes,
    subgroupInvMap_explicitMap2_subgroupInclusion,
    LayerRestriction.relativeDegree_def, layerInv_apply]

/-- *Inflation preserves the invariant*: for a refinement of a layer to a larger top field,
$`\operatorname{inv}(\operatorname{infl}(x)) = \operatorname{inv}(x)`. -/
@[simp]
theorem layerInv_cohomologyInfl {old new : NormalLayer (AbsoluteGaloisGroup K)}
    (T : LayerRefinement old new) (x : old.H (unitsFormation K) 2) :
    layerInv K new (T.cohomologyInfl (unitsFormation K) 2 x) = layerInv K old x := by
  rw [layerInv_apply, NormalLayer.explicitInfl2_cohomologyInfl,
    subgroupInvMap_explicitMap2_subgroupInclusion,
    Subgroup.relIndex_eq_one.2 T.same_ground_toSubgroup.le, one_smul, layerInv_apply]

/-- *The invariants of a layer are the subgroup of $`\mathbb{Q}/\mathbb{Z}` of order its degree*:
the range of $`\operatorname{inv}_{E'/E}` is the $`[E' : E]`-torsion of $`\mathbb{Q}/\mathbb{Z}`.
Together with {name}`layerInv_injective`, this makes $`H^2(\operatorname{Gal}(E'/E), E'^x)` cyclic
of order $`[E' : E]`. -/
@[simp]
theorem range_layerInv :
    Set.range (layerInv K L) =
      (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) L.degree : Set (AddCircle (1 : ℚ))) := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, rfl⟩
    exact AddSubgroup.torsionBy.nsmul_iff.2 (degree_nsmul_layerInv K L y)
  -- A rational `x` of order dividing `[U : V]` is the invariant of a class of `H²(U, (Kˢ)ˣ)`,
  -- which is inflated from a refinement `V' ◁ U` of the layer.
  obtain ⟨L', T, y, hy⟩ := L.exists_explicitInfl2_eq (unitsCoeffEquivUnitsFormation K)
    (unitsCoeffEquivUnitsFormation_smul K)
    ((subgroupInvMap K L.ground.toSubgroup L.ground.isOpen).symm x)
  have hinv : layerInv K L' y = x := by
    rw [layerInv_apply, hy, subgroupInvMap_explicitMap2_subgroupInclusion K _ _ L.ground.isOpen,
      Subgroup.relIndex_eq_one.2 T.same_ground_toSubgroup.le, one_smul, AddEquiv.apply_symm_apply]
  -- Restricted to the layer of the kernel `V/V'`, the class has invariant `[U : V] • x = 0`.
  have hres : (L'.subgroupRestriction T.galHom.ker).cohomologyRes (unitsFormation K) 2 y = 0 := by
    refine layerInv_injective K _ ?_
    rw [layerInv_cohomologyRes, map_zero, hinv, T.relativeDegree_subgroupRestriction_ker]
    exact AddSubgroup.torsionBy.nsmul_iff.1 hx
  -- By the inflation-restriction sequence and Hilbert 90, the class is inflated from `V ◁ U`.
  obtain ⟨z, hz⟩ := T.exists_cohomologyInfl_eq_of_cohomologyRes_eq_zero (unitsFormation K)
    (subsingleton_h1_unitsFormation _) hres
  exact ⟨z, (layerInv_cohomologyInfl K T z).symm.trans (congrArg (layerInv K L') hz |>.trans hinv)⟩

/-- *Conjugation preserves the invariant*: for $`g : G_K`, the conjugate class in the conjugate
layer $`gV \triangleleft gU` has the same invariant,
$`\operatorname{inv}_{gE'/gE}(g_* x) = \operatorname{inv}_{E'/E}(x)`. -/
@[simp]
theorem layerInv_conjugateCohomologyIso (g : AbsoluteGaloisGroup K)
    (x : L.H (unitsFormation K) 2) :
    layerInv K (L.conjugate g) ((L.conjugateCohomologyIso (unitsFormation K) g 2).hom x) =
      layerInv K L x := by
  rw [layerInv_apply, NormalLayer.explicitInfl2_conjugateCohomologyIso,
    subgroupInvMap_explicitMap2_of_conj K L.ground.toSubgroup (L.conjugate g).ground.toSubgroup
      L.ground.isOpen (L.conjugate g).ground.isOpen g _ (L.conjugateGroundHom_apply_coe g)
      (DistribSMul.toAddMonoidHom (UnitsCoeff K) g) (DistribSMul.toAddMonoidHom_apply _ g)
      (L.toSubgroup_ground_conjugate g),
    layerInv_apply]

end Invariant

end TauCeti.ClassFieldTheory
