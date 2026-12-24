/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.InducedQuiver
import scripts.DocRoles

set_option doc.verso true

/-!
# Full subquivers of graded linear quivers

The *full subquiver* of a graded linear quiver $`C` on the objects satisfying a predicate $`P` has
those objects, and between two of them the graded hom module of $`C`. It is the induced quiver
{name}`TauCeti.GradedLinearQuiver.InducedQuiver` along the inclusion {name}`Subtype.val` of the
objects satisfying $`P`, as Mathlib builds full subcategories as induced categories, so its graded
linear quiver structure and its map of total modules of morphisms
{name}`TauCeti.GradedLinearQuiver.InducedQuiver.totalHomMap` are those of the induced quiver.

Since {name}`Subtype.val` is injective, the results on induced quivers along injective maps apply:
the map of total modules is injective and detects degrees
({name}`TauCeti.GradedLinearQuiver.InducedQuiver.totalHomMap_injective` and
{name}`TauCeti.GradedLinearQuiver.InducedQuiver.totalHomMap_mem_totalGrading_piece_iff` with
{name}`Subtype.val_injective`).

## Main definitions

* {forward}`TauCeti.GradedLinearQuiver.FullSubquiver`: the objects of $`C` satisfying a predicate,
  with the graded hom modules of $`C`.

## References

* B. Keller, _Introduction to A-infinity algebras and modules_, Section 7, for $`A_\infty`
  categories. A full subcategory keeps the morphisms between the chosen objects and the operations
  on them.
-/

public section

namespace TauCeti.GradedLinearQuiver

universe u

variable {C : Type u}

/-- The objects of the *full subquiver* of {lean}`C` on the objects satisfying {lean}`P`: the
induced quiver along the inclusion of the objects satisfying {lean}`P`. When {lean}`C` is a graded
linear quiver, so is the full subquiver, with the hom modules of {lean}`C`. -/
abbrev FullSubquiver (P : C → Prop) : Type u :=
  InducedQuiver C (Subtype.val : Subtype P → C)

end TauCeti.GradedLinearQuiver
