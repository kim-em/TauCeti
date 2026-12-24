/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Basic

set_option doc.verso true

/-!
# Associativity with named composites

When a comparison map depends on a chosen composite and a proof of its factorization,
associativity supplies the fourth factorization from the other three.
-/

public section

namespace CategoryTheory.Category

/-- If {lean}`fg` and {lean}`gh` name the adjacent composites of three arrows, then a composite of
{lean}`fg` with {lean}`h` is also a composite of {lean}`f` with {lean}`gh`. -/
lemma comp_eq_of_comp_eq {C : Type*} [Category C] {W X Y Z : C}
    {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {fg : W ⟶ Y} {gh : X ⟶ Z} {fgh : W ⟶ Z}
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) : f ≫ gh = fgh := by
  rw [← hgh, ← assoc, hfg, hfgh]

end CategoryTheory.Category
