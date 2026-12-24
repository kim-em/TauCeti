/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
import scripts.DocRoles

set_option doc.verso true

/-!
# Subobject lattices along an equivalence of categories

An equivalence of categories $`e : C \simeq D` induces, for every object $`X` of $`C`, an
equivalence between {name}`CategoryTheory.MonoOver` $`X` and {name}`CategoryTheory.MonoOver` of the
image of $`X` under the functor of $`e` (Mathlib's {name}`CategoryTheory.MonoOver.congr`), hence an
equivalence between the thin skeletons, which are the subobject lattices. Since these lattices are
partial orders, that equivalence is an order isomorphism. This file records it as such, so that
lattice-theoretic properties of subobjects -- compactness, atoms, chain conditions -- can be
transported along equivalences.

## Main definitions

* {forward}`CategoryTheory.Equivalence.subobjectOrderIso`: the order isomorphism between
  {name}`CategoryTheory.Subobject` $`X` and {name}`CategoryTheory.Subobject` of the image of $`X`
  under the functor of $`e` induced by an equivalence $`e`.

## Main results

* {forward}`CategoryTheory.isNoetherianObject_iff_of_orderIso`: an object is Noetherian iff any
  partial order isomorphic to its subobject lattice satisfies the ascending chain condition.
* {forward}`CategoryTheory.Equivalence.subobjectOrderIso_mk`: it sends the subobject represented by
  a monomorphism $`f` to the one represented by the image of $`f` under
  {name}`CategoryTheory.Functor.map` for the functor of $`e`.
* {forward}`CategoryTheory.Equivalence.isNoetherianObject_functor_obj_iff`: an equivalence preserves
  and reflects Noetherian objects.
-/

public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂ w

/-- An object is Noetherian iff any partial order isomorphic to its subobject lattice satisfies the
ascending chain condition. -/
theorem isNoetherianObject_iff_of_orderIso {C : Type u₁} [Category.{v₁} C] {X : C}
    {α : Type w} [PartialOrder α] (e : Subobject X ≃o α) :
    IsNoetherianObject X ↔ WellFoundedGT α := by
  rw [IsNoetherianObject, ObjectProperty.is_iff, isNoetherianObject]
  exact ⟨fun _ ↦ e.symm.strictMono.wellFoundedGT, fun _ ↦ e.strictMono.wellFoundedGT⟩

namespace Equivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) (X : C)

/-- *Subobjects along an equivalence.* An equivalence of categories {lean}`e` induces an order
isomorphism from the subobjects of {lean}`X` to the subobjects of {lean}`e.functor.obj X`. -/
noncomputable def subobjectOrderIso : Subobject X ≃o Subobject (e.functor.obj X) :=
  (Subobject.lowerEquivalence (MonoOver.congr X e)).toOrderIso

/-- The induced order isomorphism sends the subobject represented by a monomorphism {lean}`f` to the
subobject represented by {lean}`e.functor.map f`. -/
@[simp]
theorem subobjectOrderIso_mk {Y : C} (f : Y ⟶ X) [Mono f] :
    e.subobjectOrderIso X (Subobject.mk f) = Subobject.mk (e.functor.map f) :=
  -- The proof is definitional, and no lemma-based proof is available: `Subobject.mk` and
  -- `Subobject.lower` are definitional wrappers around `toThinSkeleton` and `ThinSkeleton.map`,
  -- whose commutation `ThinSkeleton.comp_toThinSkeleton` is itself `rfl`, and Mathlib has no
  -- evaluation lemma for `MonoOver.congr` on `MonoOver.mk`. The functor equation
  -- `MonoOver.congr_functor` cannot be rewritten under `MonoOver.arrow` either, because the source
  -- of that arrow depends on the functor. Both sides reduce to `Subobject.mk` of the same
  -- `Over.post` image, which is why `rfl` closes the goal.
  (rfl)

/-- An equivalence of categories preserves and reflects Noetherian objects, since it identifies
their subobject lattices. -/
theorem isNoetherianObject_functor_obj_iff :
    IsNoetherianObject (e.functor.obj X) ↔ IsNoetherianObject X := by
  rw [isNoetherianObject_iff_of_orderIso (e.subobjectOrderIso X).symm,
    isNoetherianObject_iff_of_orderIso (OrderIso.refl (Subobject X))]

end Equivalence

end CategoryTheory
