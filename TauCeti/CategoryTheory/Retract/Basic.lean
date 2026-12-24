/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Retract
import scripts.DocRoles

set_option doc.verso true

/-!
# Retracts

This module extends {module}`Mathlib.CategoryTheory.Retract` with two composition lemmas and the
reflection of retracts along a fully faithful functor.

* {forward}`CategoryTheory.Retract.r_comp_i_idempotent`: the ambient idempotence equation of a
  retract.
* {forward}`CategoryTheory.Retract.preimage_comp_preimage`: composition of preimages of transition
  maps between objects in the image of a fully faithful functor that share a common retract.
* {forward}`CategoryTheory.Functor.FullyFaithful.preimageRetract`: if $`G(X)` is a retract of
  $`G(Y)` for a fully faithful $`G`, then $`X` is a retract of $`Y`.
-/

public section

namespace CategoryTheory.Retract

variable {C : Type*} [Category* C]

/-- The projection followed by the inclusion of a {name}`Retract` is idempotent. -/
theorem r_comp_i_idempotent {X Y : C} (e : Retract X Y) :
    (e.r ≫ e.i) ≫ (e.r ≫ e.i) = e.r ≫ e.i := by
  simp only [Category.assoc, Retract.retract_assoc]

/-- If {lean}`Q` is a common retract of three objects in the image of a fully faithful functor
{lean}`F`, the preimages of {lean}`s₁.r ≫ s₂.i` and {lean}`s₂.r ≫ s₃.i` compose to the preimage of
{lean}`s₁.r ≫ s₃.i`. -/
@[reassoc (attr := simp)]
theorem preimage_comp_preimage {D : Type*} [Category* D] {F : C ⥤ D} [F.Full] [F.Faithful]
    {Q : D} {A₁ A₂ A₃ : C}
    (s₁ : Retract Q (F.obj A₁)) (s₂ : Retract Q (F.obj A₂)) (s₃ : Retract Q (F.obj A₃)) :
    F.preimage (s₁.r ≫ s₂.i) ≫ F.preimage (s₂.r ≫ s₃.i) = F.preimage (s₁.r ≫ s₃.i) :=
  F.map_injective (by simp)

end CategoryTheory.Retract

namespace CategoryTheory.Functor.FullyFaithful

/-- A fully faithful functor reflects retracts: if {lean}`G.obj X` is a retract of {lean}`G.obj Y`,
then {lean}`X` is a retract of {lean}`Y`, through the preimages of the two morphisms. -/
@[expose, simps]
def preimageRetract {D E : Type*} [Category* D] [Category* E] {G : D ⥤ E}
    (hG : G.FullyFaithful) {X Y : D} (r : Retract (G.obj X) (G.obj Y)) : Retract X Y where
  i := hG.preimage r.i
  r := hG.preimage r.r
  retract := hG.map_injective (by simp)

end CategoryTheory.Functor.FullyFaithful
