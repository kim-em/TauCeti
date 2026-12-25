/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.NumberField.Global.RayClass.PurelyFinite
public import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import Mathlib.RingTheory.IntegralDomain
import TauCeti.NumberTheory.NumberField.Embeddings
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative Galois groups, degrees, and norms in ray class field towers

Let $`K` be a number field and $`\mathfrak{m} \mid \mathfrak{n}` moduli of $`K`. By
{name (full := TauCeti.ClassFieldTheory.rayClassField_mono)}`rayClassField_mono`, the ray class
field $`\operatorname{rayClassField}(\mathfrak{m})` is a subextension of
$`\operatorname{rayClassField}(\mathfrak{n})`; in particular the Hilbert class field
{name (full := TauCeti.ClassFieldTheory.hilbertClassField)}`hilbertClassField`, defined as the ray
class field of {name (full := TauCeti.GlobalNumberFields.Modulus.one)}`Modulus.one`, lies in every
ray class field.

This file reads the relative Galois theory of
$`\operatorname{rayClassField}(\mathfrak{n}) / \operatorname{rayClassField}(\mathfrak{m})` and of
$`\operatorname{rayClassField}(\mathfrak{m}) / \operatorname{hilbertClassField}(K)` off tower
compatibility of the global Artin map:

* By tower compatibility of
  {name (full := TauCeti.ClassFieldTheory.rayClassArtinMap)}`rayClassArtinMap`
  ({name (full := TauCeti.ClassFieldTheory.restrictNormalHom_rayClassArtinMap)}`restrictNormalHom_rayClassArtinMap`
  in {module}`TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity`),
  restriction from $`\operatorname{Gal}(\operatorname{rayClassField}(\mathfrak{n}) / K)` to
  $`\operatorname{Gal}(\operatorname{rayClassField}(\mathfrak{m}) / K)` corresponds under
  {name (full := TauCeti.ClassFieldTheory.rayClassArtinEquiv)}`rayClassArtinEquiv` to the transition
  map $`\operatorname{classMap}(h)` from $`\operatorname{Cl}_{\mathfrak{n}}` to
  $`\operatorname{Cl}_{\mathfrak{m}}`
  ({forward (full := TauCeti.ClassFieldTheory.restrictNormalHom_rayClassArtinEquiv)}`restrictNormalHom_rayClassArtinEquiv`),
  and restriction to $`\operatorname{hilbertClassField}(K)` corresponds to
  $`\operatorname{rayClassToClassGroup}(\mathfrak{m})`
  ({forward (full := TauCeti.ClassFieldTheory.restrictNormalHom_hilbertClassField_rayClassArtinEquiv)}`restrictNormalHom_hilbertClassField_rayClassArtinEquiv`).
* Restricting scalars identifies
  $`\operatorname{Gal}(\operatorname{rayClassField}(\mathfrak{n}) / \operatorname{rayClassField}(\mathfrak{m}))`
  with the kernel of restriction to $`\operatorname{rayClassField}(\mathfrak{m})`, yielding the
  canonical relative Artin isomorphisms
  {forward (full := TauCeti.ClassFieldTheory.kerClassMapArtinEquiv)}`kerClassMapArtinEquiv`, a
  multiplicative isomorphism
  $`\ker(\operatorname{classMap}(h)) \simeq_{*} \operatorname{Gal}(\operatorname{rayClassField}(\mathfrak{n}) / \operatorname{rayClassField}(\mathfrak{m}))`,
  and
  {forward (full := TauCeti.ClassFieldTheory.kerRayClassToClassGroupArtinEquiv)}`kerRayClassToClassGroupArtinEquiv`,
  a multiplicative isomorphism
  $`\ker(\operatorname{rayClassToClassGroup}(\mathfrak{m})) \simeq_{*} \operatorname{Gal}(\operatorname{rayClassField}(\mathfrak{m}) / \operatorname{hilbertClassField}(K))`.
  When $`\operatorname{infinitePart}(\mathfrak{m}) = \emptyset`, composing with
  {name (full := TauCeti.GlobalNumberFields.residueUnitsQuotientEquivKerRayClassToClassGroup)}`residueUnitsQuotientEquivKerRayClassToClassGroup`
  gives the residue-unit quotient presentation
  {forward (full := TauCeti.ClassFieldTheory.residueUnitsQuotientArtinEquiv)}`residueUnitsQuotientArtinEquiv`
  of
  $`\operatorname{Gal}(\operatorname{rayClassField}(\mathfrak{m}) / \operatorname{hilbertClassField}(K))`.
  At a prime modulus this group is cyclic
  ({forward (full := TauCeti.ClassFieldTheory.isCyclic_hilbertClassField_rayClassField)}`isCyclic_hilbertClassField_rayClassField`).
* Consequently
  $`[\operatorname{rayClassField}(\mathfrak{n}) : \operatorname{rayClassField}(\mathfrak{m})] = \#\ker(\operatorname{classMap}(h))`
  ({forward (full := TauCeti.ClassFieldTheory.finrank_rayClassField_rayClassField)}`finrank_rayClassField_rayClassField`),
  $`[\operatorname{rayClassField}(\mathfrak{m}) : \operatorname{hilbertClassField}(K)]` satisfies
  the relative ray class degree formula
  ({forward (full := TauCeti.ClassFieldTheory.finrank_hilbertClassField_rayClassField_mul_index)}`finrank_hilbertClassField_rayClassField_mul_index`),
  degrees over $`K` factor for arbitrary embeddings
  ({forward (full := TauCeti.ClassFieldTheory.classNumber_mul_finrank_hilbertClassField_rayClassField)}`classNumber_mul_finrank_hilbertClassField_rayClassField`,
  {forward (full := TauCeti.ClassFieldTheory.finrank_rayClassField_mul_card)}`finrank_rayClassField_mul_card`),
  and the relative field norm is the product of Galois conjugates indexed by these kernels or
  residue-unit quotients
  ({forward (full := TauCeti.ClassFieldTheory.algebraMap_norm_rayClassField)}`algebraMap_norm_rayClassField`,
  {forward (full := TauCeti.ClassFieldTheory.algebraMap_norm_hilbertClassField_rayClassField)}`algebraMap_norm_hilbertClassField_rayClassField`,
  {forward (full := TauCeti.ClassFieldTheory.algebraMap_norm_hilbertClassField_of_infinitePart_eq_empty)}`algebraMap_norm_hilbertClassField_of_infinitePart_eq_empty`).

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §§5–7.
* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, §2.
-/

public noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-! ### Restriction compatibility between ray class fields -/

/-- *Restriction between ray class fields is the transition map on ray class groups*: for
$`h : \mathfrak{m} \mid \mathfrak{n}`, restricting {lean}`rayClassArtinEquiv 𝔫 x` to
{lean}`rayClassField 𝔪` gives {lean}`rayClassArtinEquiv 𝔪 (classMap h x)`. -/
theorem restrictNormalHom_rayClassArtinEquiv {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] (x : RayClassGroup 𝔫) :
    AlgEquiv.restrictNormalHom (rayClassField 𝔪) (rayClassArtinEquiv 𝔫 x) =
      rayClassArtinEquiv 𝔪 (classMap h x) := by
  rw [rayClassArtinEquiv_apply, rayClassArtinEquiv_apply]
  exact restrictNormalHom_rayClassArtinMap (rayClassField 𝔪) h
    (isAdmissibleModulus_rayClassField 𝔪) (isAdmissibleModulus_rayClassField 𝔫) x

/-- *Restriction between ray class fields along their inclusion is the transition map*: for
$`h : \mathfrak{m} \mid \mathfrak{n}`, restricting {lean}`rayClassArtinEquiv 𝔫 x` along the
inclusion {lean}`rayClassField 𝔪 ≤ rayClassField 𝔫` gives
{lean}`rayClassArtinEquiv 𝔪 (classMap h x)`. This is {name}`restrictNormalHom_rayClassArtinEquiv`
without a chosen scalar tower. -/
theorem restrictNormalHom_inclusion_rayClassArtinEquiv {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (x : RayClassGroup 𝔫) :
    (IntermediateField.inclusion (rayClassField_mono h)).restrictNormalHom
        (rayClassArtinEquiv 𝔫 x) =
      rayClassArtinEquiv 𝔪 (classMap h x) := by
  -- Make the inclusion the algebra map of a scalar tower, whose `IsScalarTower.toAlgHom` is the
  -- inclusion itself.
  let := (IntermediateField.inclusion (rayClassField_mono h)).toAlgebra
  have : IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [← restrictNormalHom_rayClassArtinEquiv h, ← AlgHom.restrictNormalHom_toAlgHom]
  rfl

/-- *Restriction from a ray class field to the Hilbert class field* sends the Artin symbol of a
ray class {lean}`x` to the Hilbert-class Artin symbol of its ordinary ideal class
{lean}`rayClassToClassGroup 𝔪 x`. -/
theorem restrictNormalHom_hilbertClassField_rayClassArtinEquiv (𝔪 : Modulus K)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] (x : RayClassGroup 𝔪) :
    AlgEquiv.restrictNormalHom (hilbertClassField K) (rayClassArtinEquiv 𝔪 x) =
      hilbertClassArtinEquiv K (rayClassToClassGroup 𝔪 x) := by
  rw [restrictNormalHom_rayClassArtinEquiv (Modulus.one_dvd 𝔪),
    rayClassToClassGroup_eq_oneEquivClassGroup_comp_classMap, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, hilbertClassArtinEquiv_oneEquivClassGroup]

/-! ### Relative Galois groups in ray class field towers -/

/-- *Relative reciprocity for a pair of ray class fields*: for
$`h : \mathfrak{m} \mid \mathfrak{n}`, the Artin map of {lean}`rayClassField 𝔫` identifies
{lean}`(classMap h).ker` with the relative Galois group
{lean}`Gal(rayClassField 𝔫 / rayClassField 𝔪)`. This is
{name}`MonoidHom.kerEquivOfRestrictNormalHom` for the restriction square
{name}`restrictNormalHom_rayClassArtinEquiv`. -/
def kerClassMapArtinEquiv {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] :
    (classMap h).ker ≃* Gal(rayClassField 𝔫/rayClassField 𝔪) :=
  (classMap h).kerEquivOfRestrictNormalHom (rayClassArtinEquiv 𝔫) (rayClassArtinEquiv 𝔪)
    (rayClassArtinEquiv 𝔪).injective (restrictNormalHom_rayClassArtinEquiv h)

/-- Restricting scalars of {lean}`kerClassMapArtinEquiv h x` to {lean}`K` recovers
{lean}`rayClassArtinEquiv 𝔫 x`. -/
@[simp]
theorem restrictScalars_kerClassMapArtinEquiv {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] (x : (classMap h).ker) :
    (kerClassMapArtinEquiv h x).restrictScalars K = rayClassArtinEquiv 𝔫 x :=
  MonoidHom.restrictScalars_kerEquivOfRestrictNormalHom _ _ _ _ _ x

/-- Pointwise evaluation of {name}`kerClassMapArtinEquiv` agrees with {lean}`rayClassArtinEquiv 𝔫`.
-/
@[simp]
theorem kerClassMapArtinEquiv_apply {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] (x : (classMap h).ker)
    (y : rayClassField 𝔫) : kerClassMapArtinEquiv h x y = rayClassArtinEquiv 𝔫 x y := by
  rw [← AlgEquiv.restrictScalars_apply K, restrictScalars_kerClassMapArtinEquiv]

/-- *Relative reciprocity over the Hilbert class field*: the Artin map of {lean}`rayClassField 𝔪`
identifies {lean}`(rayClassToClassGroup 𝔪).ker` with
{lean}`Gal(rayClassField 𝔪 / hilbertClassField K)`. -/
def kerRayClassToClassGroupArtinEquiv (𝔪 : Modulus K)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] :
    (rayClassToClassGroup 𝔪).ker ≃* Gal(rayClassField 𝔪/hilbertClassField K) :=
  (MulEquiv.subgroupCongr (ker_rayClassToClassGroup_eq_ker_classMap_one_dvd 𝔪)).trans
    (kerClassMapArtinEquiv (Modulus.one_dvd 𝔪))

/-- Restricting scalars of {lean}`kerRayClassToClassGroupArtinEquiv 𝔪 x` to {lean}`K` recovers
{lean}`rayClassArtinEquiv 𝔪 x`. -/
@[simp]
theorem restrictScalars_kerRayClassToClassGroupArtinEquiv (𝔪 : Modulus K)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)]
    (x : (rayClassToClassGroup 𝔪).ker) :
    (kerRayClassToClassGroupArtinEquiv 𝔪 x).restrictScalars K = rayClassArtinEquiv 𝔪 x := by
  rw [kerRayClassToClassGroupArtinEquiv, MulEquiv.trans_apply,
    restrictScalars_kerClassMapArtinEquiv, MulEquiv.subgroupCongr_apply]

/-- Pointwise evaluation of {name}`kerRayClassToClassGroupArtinEquiv` agrees with
{lean}`rayClassArtinEquiv 𝔪`. -/
@[simp]
theorem kerRayClassToClassGroupArtinEquiv_apply (𝔪 : Modulus K)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)]
    (x : (rayClassToClassGroup 𝔪).ker) (y : rayClassField 𝔪) :
    kerRayClassToClassGroupArtinEquiv 𝔪 x y = rayClassArtinEquiv 𝔪 x y := by
  rw [← AlgEquiv.restrictScalars_apply K, restrictScalars_kerRayClassToClassGroupArtinEquiv]

/-- *Residue-unit reciprocity over the Hilbert class field*: when {lean}`𝔪.infinitePart = ∅`, the
quotient of {lean}`(𝓞 K ⧸ 𝔪.finitePart)ˣ` by the image of {lean}`(𝓞 K)ˣ` maps isomorphically onto
{lean}`Gal(rayClassField 𝔪 / hilbertClassField K)`. -/
def residueUnitsQuotientArtinEquiv {𝔪 : Modulus K} (h : 𝔪.infinitePart = ∅)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] :
    (𝓞 K ⧸ 𝔪.finitePart)ˣ ⧸
        (Units.map (Ideal.Quotient.mk 𝔪.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔪.finitePart)).range ≃*
      Gal(rayClassField 𝔪/hilbertClassField K) :=
  (residueUnitsQuotientEquivKerRayClassToClassGroup h).trans
    (kerRayClassToClassGroupArtinEquiv 𝔪)

/-- Restricting scalars of {lean}`residueUnitsQuotientArtinEquiv h u` to {lean}`K` gives
{lean}`rayClassArtinEquiv 𝔪 (residueRayClass 𝔪 u)`. -/
@[simp]
theorem restrictScalars_residueUnitsQuotientArtinEquiv_mk {𝔪 : Modulus K}
    (h : 𝔪.infinitePart = ∅)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] (u : (𝓞 K ⧸ 𝔪.finitePart)ˣ) :
    (residueUnitsQuotientArtinEquiv h u).restrictScalars K =
      rayClassArtinEquiv 𝔪 (residueRayClass 𝔪 u) := by
  rw [residueUnitsQuotientArtinEquiv, MulEquiv.trans_apply,
    restrictScalars_kerRayClassToClassGroupArtinEquiv,
    coe_residueUnitsQuotientEquivKerRayClassToClassGroup_mk]

/-- Pointwise evaluation of {name}`residueUnitsQuotientArtinEquiv` on the coset of {lean}`u` agrees
with {lean}`rayClassArtinEquiv 𝔪 (residueRayClass 𝔪 u)`. -/
@[simp]
theorem residueUnitsQuotientArtinEquiv_mk_apply {𝔪 : Modulus K} (h : 𝔪.infinitePart = ∅)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)]
    (u : (𝓞 K ⧸ 𝔪.finitePart)ˣ) (y : rayClassField 𝔪) :
    residueUnitsQuotientArtinEquiv h u y = rayClassArtinEquiv 𝔪 (residueRayClass 𝔪 u) y := by
  rw [← AlgEquiv.restrictScalars_apply K, restrictScalars_residueUnitsQuotientArtinEquiv_mk]

/-- The ray extension of a purely finite prime modulus over the Hilbert class field is cyclic.
This follows from reciprocity on the quotient of the cyclic residue-unit group by global units. -/
theorem isCyclic_hilbertClassField_rayClassField {𝔪 : Modulus K}
    (hprime : 𝔪.finitePart.IsPrime) (hempty : 𝔪.infinitePart = ∅)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] :
    IsCyclic Gal(rayClassField 𝔪/hilbertClassField K) := by
  have : 𝔪.finitePart.IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime 𝔪.finitePart_ne_bot hprime
  let _ := Ideal.Quotient.field 𝔪.finitePart
  exact isCyclic_of_surjective
    ((residueUnitsQuotientArtinEquiv hempty).toMonoidHom.comp (QuotientGroup.mk' _))
    ((residueUnitsQuotientArtinEquiv hempty).surjective.comp (QuotientGroup.mk'_surjective _))

/-! ### Relative degrees and Galois norms -/

section RelativeDegreesAndNorms

private theorem isGalois_rayClassField_of_tower (M : Type*) [Field M] [Algebra K M]
    {𝔫 : Modulus K} [Algebra M (rayClassField 𝔫)] [IsScalarTower K M (rayClassField 𝔫)] :
    IsGalois M (rayClassField 𝔫) :=
  IsGalois.tower_top_of_isGalois K M (rayClassField 𝔫)

private theorem finiteDimensional_rayClassField_of_tower (M : Type*) [Field M] [Algebra K M]
    {𝔫 : Modulus K} [Algebra M (rayClassField 𝔫)] [IsScalarTower K M (rayClassField 𝔫)] :
    FiniteDimensional M (rayClassField 𝔫) :=
  FiniteDimensional.right K M (rayClassField 𝔫)

/-- For any {lean}`rayClassField 𝔪`-vector space structure on {lean}`rayClassField 𝔫`,
$`[\operatorname{rayClassField}(\mathfrak{n}) : \operatorname{rayClassField}(\mathfrak{m})] \cdot \#\operatorname{Cl}_{\mathfrak{m}} = \#\operatorname{Cl}_{\mathfrak{n}}`.
-/
theorem finrank_rayClassField_mul_card (𝔪 𝔫 : Modulus K)
    [Module (rayClassField 𝔪) (rayClassField 𝔫)] :
    Module.finrank (rayClassField 𝔪) (rayClassField 𝔫) * Nat.card (RayClassGroup 𝔪) =
      Nat.card (RayClassGroup 𝔫) := by
  rw [← finrank_rayClassField 𝔪, ← finrank_rayClassField 𝔫, mul_comm,
    Module.finrank_mul_finrank_of_numberField K (rayClassField 𝔪) (rayClassField 𝔫)]

/-- *Relative degree of ray class fields*: for $`h : \mathfrak{m} \mid \mathfrak{n}`,
$`[\operatorname{rayClassField}(\mathfrak{n}) : \operatorname{rayClassField}(\mathfrak{m})] = \#\ker(\operatorname{classMap}(h))`.
The formula holds for every module structure, in particular for every embedding of the lower field
into the upper field. -/
theorem finrank_rayClassField_rayClassField {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Module (rayClassField 𝔪) (rayClassField 𝔫)] :
    Module.finrank (rayClassField 𝔪) (rayClassField 𝔫) = Nat.card (classMap h).ker := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := RayClassGroup 𝔪))
  rw [finrank_rayClassField_mul_card,
    Subgroup.card_ker_mul_card_of_surjective (classMap_surjective h)]

/-- *Degree of a ray class field over the Hilbert class field*:
$`[\operatorname{rayClassField}(\mathfrak{m}) : \operatorname{hilbertClassField}(K)] = \#\ker(\operatorname{rayClassToClassGroup}(\mathfrak{m}))`.
-/
theorem finrank_hilbertClassField_rayClassField (𝔪 : Modulus K)
    [Module (hilbertClassField K) (rayClassField 𝔪)] :
    Module.finrank (hilbertClassField K) (rayClassField 𝔪) =
      Nat.card (rayClassToClassGroup 𝔪).ker := by
  rw [finrank_rayClassField_rayClassField (Modulus.one_dvd 𝔪),
    ker_rayClassToClassGroup_eq_ker_classMap_one_dvd]

/-- The degree of a ray class field over {lean}`K` factors through the Hilbert class field:
$`\operatorname{classNumber}(K) \cdot [\operatorname{rayClassField}(\mathfrak{m}) : \operatorname{hilbertClassField}(K)] = [\operatorname{rayClassField}(\mathfrak{m}) : K]`.
-/
theorem classNumber_mul_finrank_hilbertClassField_rayClassField (𝔪 : Modulus K)
    [Module (hilbertClassField K) (rayClassField 𝔪)] :
    classNumber K * Module.finrank (hilbertClassField K) (rayClassField 𝔪) =
      Module.finrank K (rayClassField 𝔪) := by
  rw [← finrank_hilbertClassField K,
    Module.finrank_mul_finrank_of_numberField K (hilbertClassField K) (rayClassField 𝔪)]

/-- *Relative ray class degree formula* over the Hilbert class field:
$`[\operatorname{rayClassField}(\mathfrak{m}) : \operatorname{hilbertClassField}(K)] \cdot [(\mathcal{O}_K)^\times : \operatorname{unitsCongruenceSubgroup}(\mathfrak{m})] = \#(\mathcal{O}_K / \operatorname{finitePart}(\mathfrak{m}))^\times \cdot 2^{\#\operatorname{infinitePart}(\mathfrak{m})}`.
-/
theorem finrank_hilbertClassField_rayClassField_mul_index (𝔪 : Modulus K)
    [Module (hilbertClassField K) (rayClassField 𝔪)] :
    Module.finrank (hilbertClassField K) (rayClassField 𝔪) * (unitsCongruenceSubgroup 𝔪).index =
      Nat.card (𝓞 K ⧸ 𝔪.finitePart)ˣ * 2 ^ 𝔪.infinitePart.card := by
  rw [finrank_hilbertClassField_rayClassField, card_ker_rayClassToClassGroup_mul_index]

/-- Purely finite specialization of {name}`finrank_hilbertClassField_rayClassField_mul_index`. -/
theorem finrank_hilbertClassField_rayClassField_mul_index_of_infinitePart_eq_empty
    {𝔪 : Modulus K} (h : 𝔪.infinitePart = ∅)
    [Module (hilbertClassField K) (rayClassField 𝔪)] :
    Module.finrank (hilbertClassField K) (rayClassField 𝔪) * (unitsCongruenceSubgroup 𝔪).index =
      Nat.card (𝓞 K ⧸ 𝔪.finitePart)ˣ := by
  rw [finrank_hilbertClassField_rayClassField,
    card_ker_rayClassToClassGroup_mul_index_of_infinitePart_eq_empty h]

/-- *Norm in a ray class field tower as a product over {lean}`(classMap h).ker`.* -/
theorem algebraMap_norm_rayClassField {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] (y : rayClassField 𝔫) :
    algebraMap (rayClassField 𝔪) (rayClassField 𝔫) (Algebra.norm (rayClassField 𝔪) y) =
      ∏ᶠ x : (classMap h).ker, rayClassArtinEquiv 𝔫 x y := by
  classical
  have := isGalois_rayClassField_of_tower (K := K) (rayClassField 𝔪) (𝔫 := 𝔫)
  have := finiteDimensional_rayClassField_of_tower (K := K) (rayClassField 𝔪) (𝔫 := 𝔫)
  rw [Algebra.norm_eq_prod_automorphisms, ← finprod_eq_prod_of_fintype,
    ← finprod_comp_equiv (kerClassMapArtinEquiv h).toEquiv]
  simp

/-- *Norm from a ray class field to the Hilbert class field* as a product over
{lean}`(rayClassToClassGroup 𝔪).ker`. -/
theorem algebraMap_norm_hilbertClassField_rayClassField (𝔪 : Modulus K)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] (y : rayClassField 𝔪) :
    algebraMap (hilbertClassField K) (rayClassField 𝔪) (Algebra.norm (hilbertClassField K) y) =
      ∏ᶠ x : (rayClassToClassGroup 𝔪).ker, rayClassArtinEquiv 𝔪 x y := by
  rw [algebraMap_norm_rayClassField (Modulus.one_dvd 𝔪),
    ← finprod_comp_equiv (MulEquiv.subgroupCongr
      (ker_rayClassToClassGroup_eq_ker_classMap_one_dvd 𝔪)).toEquiv]
  simp

/-- *Norm from a purely finite ray class field to the Hilbert class field* as a product over the
quotient of {lean}`(𝓞 K ⧸ 𝔪.finitePart)ˣ` by the image of {lean}`(𝓞 K)ˣ`. -/
theorem algebraMap_norm_hilbertClassField_of_infinitePart_eq_empty {𝔪 : Modulus K}
    (h : 𝔪.infinitePart = ∅)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] (y : rayClassField 𝔪) :
    algebraMap (hilbertClassField K) (rayClassField 𝔪) (Algebra.norm (hilbertClassField K) y) =
      ∏ᶠ g : (𝓞 K ⧸ 𝔪.finitePart)ˣ ⧸
        (Units.map (Ideal.Quotient.mk 𝔪.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔪.finitePart)).range,
          residueUnitsQuotientArtinEquiv h g y := by
  rw [algebraMap_norm_hilbertClassField_rayClassField 𝔪,
    ← finprod_comp_equiv (residueUnitsQuotientEquivKerRayClassToClassGroup h).toEquiv]
  simp [residueUnitsQuotientArtinEquiv]

end RelativeDegreesAndNorms

end TauCeti.ClassFieldTheory
