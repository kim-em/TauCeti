/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import scripts.DocRoles

set_option doc.verso true

/-!
# Properties closed under finite products

If a property $`P` of objects of $`D` is closed under finite products and a functor $`F` from $`C`
to $`D` preserves finite products, then the inverse image
{name}`CategoryTheory.ObjectProperty.inverseImage` of $`P` under $`F` is closed under finite
products.

A property closed under binary products that holds for some terminal object is closed under
isomorphisms ({forward}`CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_isTerminal`), in
particular one that holds for a zero object
({forward}`CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_containsZero`).

In a category with zero morphisms, zero objects are closed under limits of any shape
({forward}`CategoryTheory.ObjectProperty.isClosedUnderLimitsOfShape_isZero`), hence under finite
products ({forward}`CategoryTheory.ObjectProperty.isClosedUnderFiniteProducts_isZero`).

For a property closed under isomorphisms, closure under binary products only has to be checked on
one limit binary fan for each pair of objects satisfying the property
({forward}`CategoryTheory.ObjectProperty.isClosedUnderBinaryProducts_of_exists_isLimit`), and in a
category with binary biproducts on the chosen biproducts $`X \boxplus Y`
({forward}`CategoryTheory.ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod`). Conversely, a
property closed under binary products holds on an existing biproduct $`X \boxplus Y` whenever it
holds on $`X` and on $`Y`, with the conclusion in that syntactic form
({forward}`CategoryTheory.ObjectProperty.prop_biprod_of_isClosedUnderBinaryProducts`).
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

/-- A limit of zero objects is a zero object: both $`\mathbb{1}_X` and $`0` are the lift of the zero
cone. -/
instance isClosedUnderLimitsOfShape_isZero {C : Type*} [Category* C] [HasZeroMorphisms C]
    (J : Type*) [Category* J] : IsClosedUnderLimitsOfShape (IsZero (C := C)) J where
  limitsOfShape_le X := fun ⟨h⟩ ↦ (IsZero.iff_id_eq_zero X).2 <|
    h.isLimit.hom_ext fun j ↦ (h.prop_diag_obj j).eq_of_tgt _ _

/-- Zero objects are closed under finite products. -/
instance isClosedUnderFiniteProducts_isZero {C : Type*} [Category* C] [HasZeroMorphisms C] :
    IsClosedUnderFiniteProducts (IsZero (C := C)) := {}

/-- The inverse image of a property closed under finite products, along a functor preserving
finite products, is closed under finite products. -/
instance isClosedUnderFiniteProducts_inverseImage {C D : Type*} [Category* C] [Category* D]
    (P : ObjectProperty D) [P.IsClosedUnderFiniteProducts] (F : C ⥤ D)
    [PreservesFiniteProducts F] : (P.inverseImage F).IsClosedUnderFiniteProducts :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- *A property holding for a terminal object and closed under binary products is closed under
isomorphisms.* An isomorphism $`e : X \cong Y` exhibits $`Y` as a product of the terminal object
with $`X`, the second projection being {name}`CategoryTheory.Iso.inv` of $`e`.

Here {lean}`hT` exhibits one terminal object {lean}`T`, and {lean}`hTP` asks for the property at
that {lean}`T` only, not at every terminal object. Mathlib's
{name}`CategoryTheory.ObjectProperty.IsClosedUnderBinaryProducts.closedUnderIsomorphisms` is the
same argument, but it assumes {lean}`HasTerminal C` together with closure under the empty limit,
which says that the property holds at every limit of the empty diagram, that is, at every terminal
object. Before repleteness is known, the property at one terminal object does not give this. -/
theorem isClosedUnderIsomorphisms_of_isTerminal {C : Type*} [Category* C]
    (P : ObjectProperty C) [P.IsClosedUnderBinaryProducts] {T : C} (hT : IsTerminal T)
    (hTP : P T) : P.IsClosedUnderIsomorphisms where
  of_iso {_ Y} e hX := by
    obtain ⟨hB⟩ := (BinaryFan.isLimit_iff_isIso_snd hT (BinaryFan.mk (hT.from Y) e.inv)).2
      (by rw [BinaryFan.mk_snd]; infer_instance)
    exact P.prop_of_isLimit_binaryFan hB hTP hX

/-- *A property holding for a zero object and closed under binary products is closed under
isomorphisms.* This is {name}`CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_isTerminal`
for the zero object supplied by {name}`CategoryTheory.ObjectProperty.ContainsZero`, so that it
applies by type class inference alone. -/
theorem isClosedUnderIsomorphisms_of_containsZero {C : Type*} [Category* C]
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderBinaryProducts] :
    P.IsClosedUnderIsomorphisms := by
  obtain ⟨Z, hZ, hZP⟩ := P.exists_prop_of_containsZero
  exact P.isClosedUnderIsomorphisms_of_isTerminal hZ.isTerminal hZP

/-- *For a replete property, closure under binary products only has to be checked on one limit
binary fan for each pair.* Every binary product of $`X` and $`Y` is isomorphic to the point of any
limit binary fan over $`X` and $`Y`. -/
theorem isClosedUnderBinaryProducts_of_exists_isLimit {C : Type*} [Category* C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (h : ∀ X Y : C, P X → P Y → ∃ c : BinaryFan X Y, Nonempty (IsLimit c) ∧ P c.pt) :
    P.IsClosedUnderBinaryProducts := by
  refine IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  obtain ⟨c, ⟨hc⟩, hP⟩ := h _ _ (hF ⟨WalkingPair.left⟩) (hF ⟨WalkingPair.right⟩)
  exact P.prop_of_iso (hc.conePointsIsoOfNatIso (limit.isLimit F) (diagramIsoPair F).symm) hP

/-- *For a replete property, closure under binary products only has to be checked on biproducts*,
since in a category with binary biproducts every binary product is one. This is
{name}`CategoryTheory.ObjectProperty.isClosedUnderBinaryProducts_of_exists_isLimit` for the
biproduct fans {name}`CategoryTheory.Limits.BinaryBiproduct.isLimit`. -/
theorem isClosedUnderBinaryProducts_of_prop_biprod {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasBinaryBiproducts C] (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] (h : ∀ X Y : C, P X → P Y → P (X ⊞ Y)) :
    P.IsClosedUnderBinaryProducts :=
  P.isClosedUnderBinaryProducts_of_exists_isLimit fun X Y hX hY ↦
    ⟨_, ⟨BinaryBiproduct.isLimit X Y⟩, h X Y hX hY⟩

/-- *A property closed under binary products holds on an existing biproduct {lean}`X ⊞ Y` whenever
it holds on {lean}`X` and on {lean}`Y`.* A binary biproduct is a binary product, so this is
{name}`CategoryTheory.ObjectProperty.prop_of_isLimit_binaryFan` applied to
{name}`CategoryTheory.Limits.BinaryBiproduct.isLimit`; naming it keeps the index of the conclusion
syntactically {lean}`X ⊞ Y`, which matters when the conclusion is the type index of a dependent
family. -/
theorem prop_biprod_of_isClosedUnderBinaryProducts {C : Type*} [Category* C]
    [HasZeroMorphisms C] (P : ObjectProperty C) [P.IsClosedUnderBinaryProducts]
    {X Y : C} [HasBinaryBiproduct X Y] (hX : P X) (hY : P Y) : P (X ⊞ Y) :=
  P.prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit X Y) hX hY

end CategoryTheory.ObjectProperty
