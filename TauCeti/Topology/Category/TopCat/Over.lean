/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.Category.TopCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Isomorphisms in $`\operatorname{TopCat} / X`

A morphism in the over category $`\operatorname{TopCat} / X` is an isomorphism exactly when its map
of total spaces is a homeomorphism, and the same holds in every full subcategory of
$`\operatorname{TopCat} / X`, such as the categories of covering spaces in
{module -checked}`TauCeti.Topology.Covering.Category`.

## Main declarations

* {forward}`TauCeti.Over.isIso_iff_isHomeomorph_left`: a morphism in $`\operatorname{TopCat} / X` is
  an isomorphism exactly when its map on left objects is a homeomorphism.
* {forward}`TauCeti.Over.isIso_iff_isHomeomorph_hom_left`: a morphism in a full subcategory of
  $`\operatorname{TopCat} / X` is an isomorphism exactly when its map of total spaces is a
  homeomorphism.
-/

public section

universe u

namespace TauCeti.Over

open CategoryTheory

/-- A morphism in $`\operatorname{TopCat} / X` is an isomorphism exactly when its map on left
objects is a homeomorphism. -/
theorem isIso_iff_isHomeomorph_left {X : TopCat.{u}} {p q : CategoryTheory.Over X}
    (f : p ⟶ q) : IsIso f ↔ IsHomeomorph f.left := by
  rw [← TopCat.isIso_iff_isHomeomorph]
  exact (isIso_iff_of_reflects_iso _ (CategoryTheory.Over.forget X)).symm

/-- A morphism in a full subcategory of $`\operatorname{TopCat} / X` is an isomorphism exactly when
its map of total spaces is a homeomorphism. This applies to maps in
{name (scope := "TauCeti.Topology.Covering.Category")}`TauCeti.CoveringSpace` over $`X` and in every
{name (scope := "TauCeti.Topology.Covering.Category")}`TauCeti.CoveringSpace.FullSubcategory` for
$`X` and a property $`P`. -/
theorem isIso_iff_isHomeomorph_hom_left {X : TopCat.{u}}
    {Q : ObjectProperty (CategoryTheory.Over X)} {p q : Q.FullSubcategory} (f : p ⟶ q) :
    IsIso f ↔ IsHomeomorph f.hom.left := by
  rw [← ObjectProperty.isIso_hom_iff, isIso_iff_isHomeomorph_left]

end TauCeti.Over
