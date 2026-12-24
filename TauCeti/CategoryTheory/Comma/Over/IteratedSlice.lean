/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic

set_option doc.verso true

/-!
# Naturality of the inverse of the iterated slice equivalence

For an object $`f : \operatorname{Over}(X)` of $`T`, Mathlib's
{name}`CategoryTheory.Over.iteratedSliceEquiv` applied to $`f` identifies the iterated slice
{name}`CategoryTheory.Over` $`f` with {name}`CategoryTheory.Over` of
{name}`CategoryTheory.Comma.left` of $`f`, and
{name}`CategoryTheory.Over.iteratedSliceForwardNaturalityIso` states the naturality of its functor
in $`f`. This file gives the naturality of its inverse
{name (full := CategoryTheory.Over.iteratedSliceBackward)}`Over.iteratedSliceBackward`: for
$`p : f \longrightarrow g`, regarding an object over {name}`CategoryTheory.Comma.left` of $`f` as an
object over $`f` and then mapping it along $`p` is mapping it along
{name}`CategoryTheory.CommaMorphism.left` of $`p` and then regarding it as an object over $`g`.

It compares the restrictions of sheaves along these functors, for instance in the naturality of the
fibres of a stack defined on a slice category.
-/

@[expose] public section

namespace CategoryTheory.Over

variable {T : Type*} [Category* T] {X : T} {f g : Over X}

/-- *Naturality of {name}`Over.iteratedSliceBackward`.* For $`p : f \longrightarrow g` in
{lean}`Over X`, the two functors from {lean}`Over f.left` to {lean}`Over g`, regarding an object as
an object over {lean}`f` and mapping it along {lean}`p`, or mapping it along {lean}`p.left` and
regarding it as an object over {lean}`g`, are isomorphic by identities of the underlying objects of
{lean}`T`.

It is Mathlib's {lean}`Over.iteratedSliceEquivOverMapIso p`, precomposed with
{lean}`iteratedSliceBackward f` and cancelled against the counit of
{lean}`Over.iteratedSliceEquiv f`. -/
def iteratedSliceBackwardNaturalityIso (p : f ⟶ g) :
    iteratedSliceBackward f ⋙ Over.map p ≅ Over.map p.left ⋙ iteratedSliceBackward g :=
  (Functor.isoWhiskerLeft f.iteratedSliceBackward (iteratedSliceEquivOverMapIso p)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight f.iteratedSliceEquiv.counitIso _ ≪≫ Functor.leftUnitor _

/-- The components of {lean}`iteratedSliceBackwardNaturalityIso p` are identities in {lean}`T`. -/
@[simp]
lemma iteratedSliceBackwardNaturalityIso_hom_app_left_left (p : f ⟶ g) (W : Over f.left) :
    ((iteratedSliceBackwardNaturalityIso p).hom.app W).left.left = 𝟙 W.left := by
  simp [iteratedSliceBackwardNaturalityIso, iteratedSliceEquiv, iteratedSliceBackward]

/-- The components of the inverse of {lean}`iteratedSliceBackwardNaturalityIso p` are identities in
{lean}`T`. -/
@[simp]
lemma iteratedSliceBackwardNaturalityIso_inv_app_left_left (p : f ⟶ g) (W : Over f.left) :
    ((iteratedSliceBackwardNaturalityIso p).inv.app W).left.left = 𝟙 W.left := by
  simp [iteratedSliceBackwardNaturalityIso, iteratedSliceEquiv, iteratedSliceBackward]

end CategoryTheory.Over
