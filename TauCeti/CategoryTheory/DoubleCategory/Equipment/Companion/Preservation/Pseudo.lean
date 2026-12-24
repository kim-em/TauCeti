/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

set_option doc.verso true

/-!
# Preservation of companions and conjoints by pseudo double functors

For a pseudo double functor $`F \colon D \to E`,
{forward}`CategoryTheory.PseudoDoubleFunctor.mapCompanion` of $`F` and
{forward}`CategoryTheory.PseudoDoubleFunctor.mapConjoint` of $`F` are abbreviations for
{name (full := TauCeti.LaxDoubleFunctor.mapCompanion)}`LaxDoubleFunctor.mapCompanion` and
{name (full := TauCeti.LaxDoubleFunctor.mapConjoint)}`LaxDoubleFunctor.mapConjoint` of the
underlying lax double functor {name (full := TauCeti.PseudoDoubleFunctor.toLax)}`toLax` of $`F`,
which agree with the oplax preservation constructions
{name (full := TauCeti.OplaxDoubleFunctor.mapCompanion)}`OplaxDoubleFunctor.mapCompanion` and
{name (full := TauCeti.OplaxDoubleFunctor.mapConjoint)}`OplaxDoubleFunctor.mapConjoint` of the
underlying oplax double functor {name (full := TauCeti.PseudoDoubleFunctor.toOplax)}`toOplax`.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct

/-! ## Pseudo double functors -/

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A pseudo double functor preserves companions of tight arrows (via {lean}`F.toLax`). -/
noncomputable abbrev mapCompanion (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) : Companion (F.map f) :=
  F.toLax.mapCompanion C

/-- For a pseudo double functor, {lean}`F.mapCompanion C` (defined via {lean}`F.toLax`) agrees with
the oplax construction {lean}`F.toOplax.mapCompanion C`. -/
theorem mapCompanion_eq_toOplax_mapCompanion (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.mapCompanion C = F.toOplax.mapCompanion C := by
  -- `toLax` and `toOplax` both extend `F.toPrelaxDoubleFunctor` definitionally
  -- (`toLax_toPrelaxDoubleFunctor`, `toOplax_toPrelaxDoubleFunctor`).
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  simp only [mapCompanion, LaxDoubleFunctor.mapCompanion_unit,
    OplaxDoubleFunctor.mapCompanion_unit, toLax_mapUnit, toOplax_mapUnitIso,
    CellIso.symm_inv]
  dsimp only [toLax, toOplax]

/-- A pseudo double functor preserves conjoints of tight arrows (via {lean}`F.toLax`). -/
noncomputable abbrev mapConjoint (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) : Conjoint (F.map f) :=
  F.toLax.mapConjoint C

/-- For a pseudo double functor, {lean}`F.mapConjoint C` (defined via {lean}`F.toLax`) agrees with
the oplax construction {lean}`F.toOplax.mapConjoint C`. -/
theorem mapConjoint_eq_toOplax_mapConjoint (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    F.mapConjoint C = F.toOplax.mapConjoint C := by
  -- `toLax` and `toOplax` both extend `F.toPrelaxDoubleFunctor` definitionally
  -- (`toLax_toPrelaxDoubleFunctor`, `toOplax_toPrelaxDoubleFunctor`).
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  simp only [mapConjoint, LaxDoubleFunctor.mapConjoint_unit,
    OplaxDoubleFunctor.mapConjoint_unit, toLax_mapUnit, toOplax_mapUnitIso,
    CellIso.symm_inv]
  dsimp only [toLax, toOplax]

end PseudoDoubleFunctor

end TauCeti
