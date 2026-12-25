/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
public import TauCeti.NumberTheory.NumberField.Global.Orders.Overorder
import TauCeti.NumberTheory.NumberField.Embeddings
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction in the tower of ring class fields

Let $`O \subseteq O'` be orders of a number field $`K`. The ring class field of the larger order
lies in that of the smaller one
({name (full := TauCeti.ClassFieldTheory.ringClassField_le_ringClassField)}`ringClassField_le_ringClassField`),
so there is a restriction map a group homomorphism from
$`\operatorname{Gal}(\operatorname{ringClassField}(O) / K)` to
$`\operatorname{Gal}(\operatorname{ringClassField}(O') / K)`, which is surjective because both
extensions are Galois over $`K` ({name}`AlgEquiv.restrictNormalHom_surjective`). On the other side,
extending invertible ideals from $`O` to $`O'` gives the surjective group homomorphism
$`\operatorname{Pic} O \to \operatorname{Pic} O'`, the map
{name (full := TauCeti.GlobalNumberFields.NumberFieldOrder.Hom.mapPic)}`Hom.mapPic` of
{name (full := TauCeti.GlobalNumberFields.NumberFieldOrder.Hom.ofLE)}`Hom.ofLE`
({name (full := TauCeti.GlobalNumberFields.NumberFieldOrder.mapPic_ofLE_surjective)}`NumberFieldOrder.mapPic_ofLE_surjective`).

This file shows that ring-class reciprocity
{name (full := TauCeti.ClassFieldTheory.ringClassArtinEquiv)}`ringClassArtinEquiv` intertwines the
two maps, and reads the relative Galois theory of
$`\operatorname{ringClassField}(O) / \operatorname{ringClassField}(O')` off this square:

* Restricting $`\operatorname{ringClassArtinEquiv}(O, x)` to $`\operatorname{ringClassField}(O')`
  gives $`\operatorname{ringClassArtinEquiv}(O', \operatorname{mapPic}(x))`
  ({forward (full := TauCeti.ClassFieldTheory.restrictNormalHom_ringClassArtinEquiv)}`restrictNormalHom_ringClassArtinEquiv`,
  and
  {forward (full := TauCeti.ClassFieldTheory.restrictNormalHom_inclusion_ringClassArtinEquiv)}`restrictNormalHom_inclusion_ringClassArtinEquiv`
  along the inclusion of intermediate fields). Since both reciprocity maps send the Picard class of
  a prime $`\mathfrak{p}` prime to the conductor to its Frobenius
  ({name (full := TauCeti.ClassFieldTheory.isArithFrobAt_ringClassArtinEquiv_picClass)}`isArithFrobAt_ringClassArtinEquiv_picClass`),
  and extension sends the class of $`\mathfrak{p} \cap O` to that of $`\mathfrak{p} \cap O'`
  ({name (full := TauCeti.GlobalNumberFields.NumberFieldOrder.mapPic_ofLE_picClass)}`NumberFieldOrder.mapPic_ofLE_picClass`),
  restriction is compatible with Frobenius elements away from the conductor of $`O`.
* Hence the Artin map of $`\operatorname{ringClassField}(O)` identifies the kernel of
  $`\operatorname{Pic} O \to \operatorname{Pic} O'` with the relative Galois group:
  {forward (full := TauCeti.ClassFieldTheory.kerMapPicArtinEquiv)}`kerMapPicArtinEquiv` is a
  multiplicative isomorphism from $`\ker(\operatorname{Pic} O \to \operatorname{Pic} O')` to
  $`\operatorname{Gal}(\operatorname{ringClassField}(O) / \operatorname{ringClassField}(O'))`.
* Consequently
  $`[\operatorname{ringClassField}(O) : \operatorname{ringClassField}(O')] = \#\ker(\operatorname{Pic} O \to \operatorname{Pic} O')`
  ({forward (full := TauCeti.ClassFieldTheory.finrank_ringClassField_ringClassField)}`finrank_ringClassField_ringClassField`).

For the orders $`O_c = \mathbb{Z} + c \mathcal{O} K` of an imaginary quadratic field these are the
layers $`K[c] \subseteq K[c \mathcal{l}]` of the tower of ring class fields, whose degrees are
computed in
{module -checked}`TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.ConductorChange`.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §9, Theorem 9.18 and Exercise 9.20.
* B. H. Gross, _Kolyvagin's work on modular elliptic curves_, §3.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {O O' : NumberFieldOrder K}

/-! ### Restriction between ring class fields -/

/-- *Restriction between ring class fields is extension of Picard classes*: for orders
$`O \subseteq O'`, restricting {lean}`ringClassArtinEquiv O x` to {lean}`ringClassField O'` gives
{lean}`ringClassArtinEquiv O'` of the extension of {lean}`x` to {lean}`O'`. -/
theorem restrictNormalHom_ringClassArtinEquiv (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] (x : Pic O) :
    AlgEquiv.restrictNormalHom (ringClassField O') (ringClassArtinEquiv O x) =
      ringClassArtinEquiv O' ((Hom.ofLE h).mapPic x) := by
  -- Both sides factor through the ray class group of the conductor of `O`.
  obtain ⟨r, rfl⟩ := O.rayClassToPic_surjective x
  rw [ringClassArtinEquiv_rayClassToPic,
    restrictNormalHom_rayClassArtinMap (ringClassField O')
      (conductorModulus_dvd_conductorModulus h) (isAdmissibleModulus_ringClassField O'),
    ← ringClassArtinEquiv_rayClassToPic, ← MonoidHom.comp_apply,
    ← mapPic_ofLE_comp_rayClassToPic h, MonoidHom.comp_apply]

/-- *Restriction between ring class fields along their inclusion is extension of Picard classes*:
for orders $`O \subseteq O'`, restricting {lean}`ringClassArtinEquiv O x` along the inclusion
{lean}`ringClassField O' ≤ ringClassField O` gives {lean}`ringClassArtinEquiv O'` of the extension
of {lean}`x` to {lean}`O'`. This is {name}`restrictNormalHom_ringClassArtinEquiv` without a chosen
scalar tower. -/
@[simp]
theorem restrictNormalHom_inclusion_ringClassArtinEquiv (h : O.toSubalgebra ≤ O'.toSubalgebra)
    (x : Pic O) :
    (IntermediateField.inclusion (ringClassField_le_ringClassField h)).restrictNormalHom
        (ringClassArtinEquiv O x) =
      ringClassArtinEquiv O' ((Hom.ofLE h).mapPic x) := by
  -- Make the inclusion the algebra map of a scalar tower, whose `IsScalarTower.toAlgHom` is the
  -- inclusion itself.
  let := (IntermediateField.inclusion (ringClassField_le_ringClassField h)).toAlgebra
  have : IsScalarTower K (ringClassField O') (ringClassField O) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [← restrictNormalHom_ringClassArtinEquiv h, ← AlgHom.restrictNormalHom_toAlgHom]
  rfl

/-! ### The relative Galois group -/

/-- *Relative reciprocity in the tower of ring class fields*: for orders $`O \subseteq O'`, the
Artin map of {lean}`ringClassField O` identifies the kernel of extension {lean}`Pic O → Pic O'` with
the relative Galois group {lean}`Gal(ringClassField O / ringClassField O')`. This is
{name}`MonoidHom.kerEquivOfRestrictNormalHom` for the restriction square
{name}`restrictNormalHom_ringClassArtinEquiv`. -/
def kerMapPicArtinEquiv (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] :
    (Hom.ofLE h).mapPic.ker ≃* Gal(ringClassField O/ringClassField O') :=
  (Hom.ofLE h).mapPic.kerEquivOfRestrictNormalHom (ringClassArtinEquiv O) (ringClassArtinEquiv O')
    (ringClassArtinEquiv O').injective (restrictNormalHom_ringClassArtinEquiv h)

/-- Restricting scalars of {lean}`kerMapPicArtinEquiv h x` to {lean}`K` recovers
{lean}`ringClassArtinEquiv O x`. -/
@[simp]
theorem restrictScalars_kerMapPicArtinEquiv (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] (x : (Hom.ofLE h).mapPic.ker) :
    (kerMapPicArtinEquiv h x).restrictScalars K = ringClassArtinEquiv O x :=
  MonoidHom.restrictScalars_kerEquivOfRestrictNormalHom _ _ _ _ _ x

/-- Pointwise evaluation of {name}`kerMapPicArtinEquiv` agrees with {lean}`ringClassArtinEquiv O`.
-/
@[simp]
theorem kerMapPicArtinEquiv_apply (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] (x : (Hom.ofLE h).mapPic.ker)
    (y : ringClassField O) : kerMapPicArtinEquiv h x y = ringClassArtinEquiv O x y := by
  rw [← AlgEquiv.restrictScalars_apply K, restrictScalars_kerMapPicArtinEquiv]

/-- *The relative degree in the tower of ring class fields*: for orders $`O \subseteq O'`,
$`[\operatorname{ringClassField}(O) : \operatorname{ringClassField}(O')]` is the order of the kernel
of extension {lean}`Pic O → Pic O'`. The formula holds for every module structure, in particular for
every embedding of the lower field into the upper field. -/
theorem finrank_ringClassField_ringClassField (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Module (ringClassField O') (ringClassField O)] :
    Module.finrank (ringClassField O') (ringClassField O) =
      Nat.card (Hom.ofLE h).mapPic.ker := by
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := ringClassField O'))
  rw [Module.finrank_mul_finrank_of_numberField, finrank_ringClassField, finrank_ringClassField,
    card_pic_eq_card_ker_mapPic_ofLE_mul h, mul_comm]

end TauCeti.ClassFieldTheory
