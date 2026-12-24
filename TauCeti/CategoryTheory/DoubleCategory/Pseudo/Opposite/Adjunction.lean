/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Co
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjunction transport for tight opposites of pseudo double categories

Transport formulas identifying the unit and counit of a 2-cell-dual bicategorical adjunction
{name (scope := "TauCeti.CategoryTheory.Bicategory.Adjunction.Co")}`CategoryTheory.Bicategory.Adjunction.co`
of $`adj` in {forward_lean (ns := TauCeti.TightOp)}`Bicategory.Co (LooseBicat D)` after mapping
along {name (full := TauCeti.TightOp.looseBicatOfCo)}`TightOp.looseBicatOfCo` into the loose
bicategory of $`D^{\mathrm{op}}`.

## Main declarations

* {forward}`TauCeti.TightOp.mapAdjunction_co_unit`: the unit of the image of the 2-cell dual of
  $`adj` under {name (full := CategoryTheory.Pseudofunctor.mapAdjunction)}`mapAdjunction` for
  {name (full := TauCeti.TightOp.looseBicatOfCo)}`TightOp.looseBicatOfCo` is the
  {name (full := TauCeti.TightOp.Cell.op)}`Cell.op` of the counit of $`adj`.
* {forward}`TauCeti.TightOp.mapAdjunction_co_counit`: the counit of that image is the opposite
  cell of the unit of $`adj`.
-/

public section

universe u v w x

namespace TauCeti.TightOp

open CategoryTheory

section Lawful

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Transporting the 2-cell dual {lean}`adj.co` of an adjunction in {lean}`LooseBicat D` along
{name}`looseBicatOfCo` has unit equal to the opposite of {lean}`adj.counit`. -/
theorem mapAdjunction_co_unit {a b : D}
    {l : PseudoDoubleCategoryStruct.Loose a b} {r : PseudoDoubleCategoryStruct.Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    (looseBicatOfCo.mapAdjunction adj.co).unit = Cell.op adj.counit := by
  have h := looseBicatOfCo.mapAdjunction_unit_heq adj.co
  simp only [looseBicatOfCo_map₂, CategoryTheory.Bicategory.Adjunction.co_unit] at h
  exact eq_of_heq h

/-- Transporting the 2-cell dual {lean}`adj.co` of an adjunction in {lean}`LooseBicat D` along
{name}`looseBicatOfCo` has counit equal to the opposite of {lean}`adj.unit`. -/
theorem mapAdjunction_co_counit {a b : D}
    {l : PseudoDoubleCategoryStruct.Loose a b} {r : PseudoDoubleCategoryStruct.Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    (looseBicatOfCo.mapAdjunction adj.co).counit = Cell.op adj.unit := by
  have h := looseBicatOfCo.mapAdjunction_counit_heq adj.co
  simp only [looseBicatOfCo_map₂, CategoryTheory.Bicategory.Adjunction.co_counit] at h
  exact eq_of_heq h

end Lawful

end TauCeti.TightOp
