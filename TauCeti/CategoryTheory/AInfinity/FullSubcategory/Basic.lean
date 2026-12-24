/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AInfinity.Induced
public import TauCeti.CategoryTheory.Graded.FullSubquiver
import scripts.DocRoles

set_option doc.verso true

/-!
# Full subcategories of A-infinity categories

Restricting the objects of an $`A_\infty` category $`\mathcal{C}` on a graded linear quiver $`C` to
those satisfying a predicate $`P` leaves its hom modules and its operations on composable strings
intact. This is the *full subcategory* $`\operatorname{fullSubcategory}(\mathcal{C}, P)`, the
$`A_\infty` category induced along the inclusion {name}`Subtype.val` of the objects satisfying $`P`
({name}`TauCeti.AInfinityCategory.induced`), on the full subquiver
{forward_lean}`TauCeti.GradedLinearQuiver.FullSubquiver P`. It is reducible, so the API of induced
categories (operations on composable strings, differential, composition) applies to it directly.

Since {name}`Subtype.val` is injective, the map of total modules of morphisms of the full subquiver
into that of $`C` intertwines the operations on all strings, not only on composable ones: a string
of morphisms which is not composable in the full subquiver is not composable in $`C`. It is
therefore a strict $`A_\infty` morphism of total algebras,
{name}`TauCeti.AInfinityCategory.inducedInclusion` applied to $`\mathcal{C}` and
{name}`Subtype.val_injective`. The homotopy-level consequences are in
{module -checked}`TauCeti.CategoryTheory.AInfinity.FullSubcategory.HomotopyCategory`.

## Main definitions

* {forward}`TauCeti.AInfinityCategory.fullSubcategory`: the full $`A_\infty` subcategory on the
  objects satisfying a predicate.

## References

* B. Keller, _Introduction to A-infinity algebras and modules_, Section 7, for $`A_\infty`
  categories. A full subcategory keeps the morphisms between the chosen objects and the operations
  on them.
-/

public section

namespace TauCeti

universe u v w

open GradedLinearQuiver

namespace AInfinityCategory

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]
  (𝒞 : AInfinityCategory R C) (P : C → Prop)

/-- The *full subcategory* of an $`A_\infty` category on the objects satisfying {lean}`P`: the
$`A_\infty` category induced along the inclusion of these objects, whose operations on composable
strings are those of {lean}`𝒞`. -/
noncomputable abbrev fullSubcategory : AInfinityCategory R (FullSubquiver P) :=
  𝒞.induced Subtype.val

end AInfinityCategory

end TauCeti
