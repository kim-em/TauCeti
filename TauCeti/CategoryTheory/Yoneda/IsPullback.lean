/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pullbacks of representable presheaves

If `C` has pullbacks, a pullback square of presheaves on `C` whose three corners `X`, `Y`, `Z` are
representable has a representable apex: the Yoneda embedding preserves pullbacks, so the apex is
represented by the pullback in `C` of the morphisms representing the two legs.
-/

public section

universe v u

namespace CategoryTheory

open Limits

/-- In a category with pullbacks, the apex of a pullback square of presheaves whose other three
corners are representable is representable. -/
theorem Functor.isRepresentable_of_isPullback {C : Type u} [Category.{v} C] [HasPullbacks C]
    {W X Y Z : Cᵒᵖ ⥤ Type v} {fst : W ⟶ X} {snd : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) [X.IsRepresentable] [Y.IsRepresentable] [Z.IsRepresentable] :
    W.IsRepresentable := by
  let f' := Yoneda.fullyFaithful.preimage (X.reprW.hom ≫ f ≫ Z.reprW.inv)
  let g' := Yoneda.fullyFaithful.preimage (Y.reprW.hom ≫ g ≫ Z.reprW.inv)
  have hy := (IsPullback.of_hasPullback f' g').map yoneda
  have h' : IsPullback (yoneda.map (pullback.fst f' g') ≫ X.reprW.hom)
      (yoneda.map (pullback.snd f' g') ≫ Y.reprW.hom) f g :=
    hy.of_iso (Iso.refl _) X.reprW Y.reprW Z.reprW (by simp) (by simp)
      (by simp [f']) (by simp [g'])
  exact isRepresentable_of_natIso _ (h'.isoIsPullback _ _ h)

end CategoryTheory
