/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.Algebra.Star.Unitary.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The unitary subgroup of units

Mathlib's {name}`isClosed_unitary` says that the unitary elements of a topological star monoid $`M`
are a closed subset of $`M`. This file transfers that to the group of units:
$`\operatorname{unitarySubgroup}(M^x)`, the unitary elements of $`M^x` packaged as a subgroup, is
closed in $`M^x`. It also shows that $`\operatorname{unitarySubgroup}(M^x)` is compact exactly when
$`\operatorname{unitary}(M)` is.

Closedness is immediate once Mathlib's {name}`Units.unitary_eq` exhibits the subgroup as the
preimage of $`\operatorname{unitary}(M)` under {name}`Units.val`, which is continuous. No hypothesis
beyond the ones {name}`isClosed_unitary` already needs is required.

Compactness does not follow from the preimage description. Instead, the subgroup is the image of
$`\operatorname{unitary}(M)` under {name}`Unitary.toUnits`, which is continuous into $`M^x` because
the star operation is continuous; this needs only {name}`ContinuousStar` for $`M`, and no
{name}`T1Space` or {name}`ContinuousMul`. The converse holds because $`\operatorname{unitary}(M)` is
the image of the subgroup under the continuous {name}`Units.val`.

The canonical group isomorphism between $`\operatorname{unitarySubgroup}(M^x)` and
$`\operatorname{unitary}(M)` is an isomorphism of topological groups. It needs only
{name}`ContinuousStar` for $`M` beyond a topological star monoid, with no separation or
continuity-of-multiplication assumption.

This is the closedness hypothesis that the Lie algebra of a closed subgroup of $`M^x` is computed
from; see {module -checked}`TauCeti.Geometry.Lie.Subgroup.Unitary.Basic`.

## Main results

* {forward}`TauCeti.unitarySubgroupUnitsContinuousMulEquiv`: the unitary subgroup of the units is
  isomorphic, as a topological group, to the unitary elements;
  {forward}`TauCeti.unitarySubgroupUnitsContinuousMulEquiv_apply` and
  {forward}`TauCeti.unitarySubgroupUnitsContinuousMulEquiv_symm_apply` identify its maps.
* {forward}`TauCeti.continuous_unitaryEquivOfEq`,
  {forward}`TauCeti.continuous_unitaryEquivOfEq_symm`: continuity.
* {forward}`Unitary.continuous_toUnits`: the unitary-to-units homomorphism is continuous.
* {forward}`TauCeti.mem_unitary_units_iff`: a unit is unitary exactly when its underlying element
  is.
* {forward}`TauCeti.isClosed_unitarySubgroup_units`: the unitary subgroup of $`M^x` is closed.
* {forward}`TauCeti.isCompact_unitarySubgroup_units_iff`: the unitary subgroup of $`M^x` is compact
  exactly when $`\operatorname{unitary}(M)` is.
* {forward}`TauCeti.continuous_starInv`: the automorphism $`g \mapsto (\operatorname{star}(g))^{-1}`
  of a topological star group is continuous.
* {forward}`Subgroup.isClosed_unitaryPart`: the unitary part of a closed subgroup of $`M^x` is
  closed in $`\operatorname{unitary}(M)`.
* {forward}`Subgroup.isCompact_unitaryPart`: the unitary part of a closed subgroup of $`M^x` is
  compact when $`\operatorname{unitary}(M)` is.
* {forward}`Subgroup.unitarySubgroupSubgroupOfContinuousMulEquiv`: the unitary elements of a
  subgroup $`H` of $`M^x`, a subgroup of $`H`, are isomorphic as topological groups to the unitary
  part of $`H`.
-/

public section

namespace Unitary

/-- The homomorphism from unitary elements to units is continuous. -/
@[fun_prop]
theorem continuous_toUnits {M : Type*} [Monoid M] [StarMul M] [TopologicalSpace M]
    [ContinuousStar M] : Continuous (toUnits : unitary M → Mˣ) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · simpa only [Function.comp_def, val_toUnits_apply] using
      (continuous_subtypeVal : Continuous fun u : unitary M ↦ (u : M))
  · refine continuous_subtypeVal.star.congr fun u ↦ ?_
    simp only [← map_inv, val_toUnits_apply, ← star_eq_inv, coe_star, Pi.star_apply]

end Unitary

namespace TauCeti

/-- The unitary subgroup of the units is isomorphic, as a topological group, to the unitary
elements of the monoid. -/
def unitarySubgroupUnitsContinuousMulEquiv (M : Type*) [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] : unitarySubgroup Mˣ ≃ₜ* unitary M := by
  have hc : Continuous (unitarySubgroupUnitsEquiv : unitarySubgroup Mˣ → unitary M) := by
    apply continuous_induced_rng.mpr
    simpa only [Function.comp_def, unitarySubgroupUnitsEquiv_apply_coe] using
      (Units.continuous_val.comp (continuous_subtypeVal (X := Mˣ)))
  have hc' : Continuous (unitarySubgroupUnitsEquiv.symm : unitary M → unitarySubgroup Mˣ) := by
    apply continuous_induced_rng.mpr
    simpa only [Function.comp_def, coe_unitarySubgroupUnitsEquiv_symm_apply] using
      (Unitary.continuous_toUnits (M := M))
  exact
    { toMulEquiv := unitarySubgroupUnitsEquiv
      continuous_toFun := hc
      continuous_invFun := hc' }

/-- The unitary topological group isomorphism agrees with the canonical group isomorphism. -/
@[simp]
theorem unitarySubgroupUnitsContinuousMulEquiv_apply {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] (u : unitarySubgroup Mˣ) :
    unitarySubgroupUnitsContinuousMulEquiv M u = unitarySubgroupUnitsEquiv u := by
  rfl

/-- The inverse unitary topological group isomorphism agrees with the inverse group
isomorphism. -/
@[simp]
theorem unitarySubgroupUnitsContinuousMulEquiv_symm_apply {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] (u : unitary M) :
    (unitarySubgroupUnitsContinuousMulEquiv M).symm u = unitarySubgroupUnitsEquiv.symm u := by
  rfl

/-- The identification {name}`TauCeti.unitaryEquivOfEq` of {lean}`H` with {lean}`unitary M` is
continuous. -/
theorem continuous_unitaryEquivOfEq {M : Type*} [Monoid M] [StarMul M] [TopologicalSpace M]
    {H : Subgroup Mˣ} (h : H = unitarySubgroup Mˣ) : Continuous (unitaryEquivOfEq h) := by
  simp only [continuous_induced_rng, Function.comp_def, coe_unitaryEquivOfEq]; fun_prop

/-- The inverse of {name}`TauCeti.unitaryEquivOfEq`, from {lean}`unitary M` onto {lean}`H`, is
continuous. -/
theorem continuous_unitaryEquivOfEq_symm {M : Type*} [Monoid M] [StarMul M] [TopologicalSpace M]
    [ContinuousStar M] {H : Subgroup Mˣ} (h : H = unitarySubgroup Mˣ) :
    Continuous (unitaryEquivOfEq h).symm := by
  subst h
  exact (unitarySubgroupUnitsContinuousMulEquiv M).symm.continuous.congr fun _ ↦ by ext; simp

/-- A unit of a star monoid is unitary exactly when its underlying element is unitary. -/
@[simp]
theorem mem_unitary_units_iff {M : Type*} [Monoid M] [StarMul M] {g : Mˣ} :
    g ∈ unitary Mˣ ↔ (g : M) ∈ unitary M := by
  simp [Units.unitary_eq]

variable (M : Type*) [Monoid M] [StarMul M] [TopologicalSpace M] [T1Space M] [ContinuousStar M]
  [ContinuousMul M]

/-- *The unitary subgroup of the units of a topological star monoid is closed.*  It is the
preimage of the closed set {lean}`unitary M` under the continuous coercion {name}`Units.val`. -/
theorem isClosed_unitarySubgroup_units :
    IsClosed ((unitarySubgroup Mˣ : Subgroup Mˣ) : Set Mˣ) := by
  convert isClosed_unitary.preimage (Units.continuous_val (M := M)) using 1
  exact Set.ext fun _ ↦ mem_unitary_units_iff

/-- *The unitary subgroup of the units of a topological star monoid is compact exactly when
{lean}`unitary M` is.* It is the image of {lean}`unitary M` under the continuous map sending a
unitary element to the unit it defines, and {lean}`unitary M` is in turn its image under
{name}`Units.val`. -/
theorem isCompact_unitarySubgroup_units_iff {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] :
    IsCompact ((unitarySubgroup Mˣ : Subgroup Mˣ) : Set Mˣ) ↔ IsCompact (unitary M : Set M) := by
  have hrange : ((unitarySubgroup Mˣ : Subgroup Mˣ) : Set Mˣ) =
      Set.range fun U : unitary M ↦ Unitary.toUnits U := by
    ext g
    refine ⟨fun hg ↦ ⟨⟨g, mem_unitary_units_iff.mp hg⟩, Units.ext rfl⟩, ?_⟩
    rintro ⟨U, rfl⟩
    exact mem_unitary_units_iff.mpr U.property
  rw [hrange]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [← Set.range_comp, Function.comp_def] using h.image Units.continuous_val
  · have : CompactSpace (unitary M) := isCompact_iff_compactSpace.mp h
    exact isCompact_range Unitary.continuous_toUnits

/-- The automorphism {lean}`fun g : G => (star g)⁻¹` of a topological star group is continuous. -/
theorem continuous_starInv {G : Type*} [Group G] [StarMul G] [TopologicalSpace G]
    [ContinuousStar G] [ContinuousInv G] : Continuous (starInv G) := by
  rw [funext starInv_apply]
  fun_prop

end TauCeti

namespace Subgroup

/-- The unitary part of a closed subgroup {lean}`H` of the units of a topological star monoid is
closed in {lean}`unitary M`: it is the preimage of {lean}`H` under the continuous map
{name}`Unitary.toUnits`. -/
theorem isClosed_unitaryPart {M : Type*} [Monoid M] [StarMul M] [TopologicalSpace M]
    [ContinuousStar M] {H : Subgroup Mˣ} (hH : IsClosed (H : Set Mˣ)) :
    IsClosed (H.unitaryPart : Set (unitary M)) := by
  rw [coe_unitaryPart]
  exact hH.preimage Unitary.continuous_toUnits

/-- The unitary part of a closed subgroup {lean}`H` of the units of a topological star monoid with
compact unitary elements is compact. For a closed subgroup {lean}`H` of
$`\operatorname{GL} n \mathbb{k}` this is the compact factor $`K_H` of its Cartan decomposition. -/
theorem isCompact_unitaryPart {M : Type*} [Monoid M] [StarMul M] [TopologicalSpace M]
    [ContinuousStar M] [CompactSpace (unitary M)] {H : Subgroup Mˣ}
    (hH : IsClosed (H : Set Mˣ)) : IsCompact (H.unitaryPart : Set (unitary M)) :=
  (isClosed_unitaryPart hH).isCompact

/-- {name}`Subgroup.unitarySubgroupSubgroupOfEquiv` as an isomorphism of topological groups: the
unitary elements of a subgroup {lean}`H` of the units of a topological star monoid, a subgroup of
{lean}`H`, are isomorphic as topological groups to the unitary part of {lean}`H`, keeping the
underlying elements. -/
def unitarySubgroupSubgroupOfContinuousMulEquiv {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] (H : Subgroup Mˣ) :
    (unitarySubgroup Mˣ).subgroupOf H ≃ₜ* H.unitaryPart where
  toMulEquiv := H.unitarySubgroupSubgroupOfEquiv
  continuous_toFun := by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
    simpa [Function.comp_def] using
      Units.continuous_val.comp (continuous_subtypeVal.comp (continuous_subtypeVal (X := H)))
  continuous_invFun := by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
    simpa [Function.comp_def] using Unitary.continuous_toUnits.comp continuous_subtypeVal

/-- The topological isomorphism {name}`unitarySubgroupSubgroupOfContinuousMulEquiv` agrees with the
group isomorphism {name}`unitarySubgroupSubgroupOfEquiv`. -/
@[simp]
theorem unitarySubgroupSubgroupOfContinuousMulEquiv_apply {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] {H : Subgroup Mˣ}
    (k : (unitarySubgroup Mˣ).subgroupOf H) :
    H.unitarySubgroupSubgroupOfContinuousMulEquiv k = H.unitarySubgroupSubgroupOfEquiv k := by
  rfl

/-- The inverse of {name}`unitarySubgroupSubgroupOfContinuousMulEquiv` agrees with the inverse of
{name}`unitarySubgroupSubgroupOfEquiv`. -/
@[simp]
theorem unitarySubgroupSubgroupOfContinuousMulEquiv_symm_apply {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] {H : Subgroup Mˣ} (u : H.unitaryPart) :
    H.unitarySubgroupSubgroupOfContinuousMulEquiv.symm u =
      H.unitarySubgroupSubgroupOfEquiv.symm u := by
  rfl

end Subgroup
