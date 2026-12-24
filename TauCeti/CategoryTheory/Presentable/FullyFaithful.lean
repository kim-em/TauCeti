/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Basic

set_option doc.verso true

/-!
# Reflection of presentability by fully faithful functors

A fully faithful functor preserving $`\kappa`-filtered colimits reflects $`\kappa`-presentability.
In particular, generators that are $`\kappa`-presentable in the ambient category remain so in a
full subcategory whose inclusion preserves $`\kappa`-filtered colimits.
-/

public section

universe w v v' u u'

namespace CategoryTheory.Functor.FullyFaithful

/-- A fully faithful {lean}`κ`-accessible functor reflects {lean}`κ`-presentability. -/
theorem isCardinalPresentable_of_obj {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] {F : C ⥤ D} (hF : F.FullyFaithful)
    [F.IsCardinalAccessible κ] {X : C} (hX : IsCardinalPresentable (F.obj X) κ) :
    IsCardinalPresentable X κ := by
  rw [isCardinalPresentable_iff_isCardinalAccessible_uliftCoyoneda_obj.{v'}]
  exact Functor.isCardinalAccessible_of_natIso (hF.homNatIso' X) κ

end CategoryTheory.Functor.FullyFaithful
