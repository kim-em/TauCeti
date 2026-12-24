/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence

set_option doc.verso true

/-!
# Unit and counit of a composite equivalence

The unit and counit isomorphisms of the composite
{name (full := CategoryTheory.Equivalence.trans)}`trans` of equivalences $`e` from $`C` to $`D` and
$`f` from $`D` to $`E` are assembled from those of $`e` and $`f` by whiskering. At an object $`X`,
the unit isomorphism of $`e` is followed by the image under the
{name (full := CategoryTheory.Equivalence.inverse)}`inverse` of $`e` of the unit isomorphism of
$`f` at the image of $`X` under the {name (full := CategoryTheory.Equivalence.functor)}`functor`
of $`e`. The counit has the dual description.

The {attr}`@[simp↓]` rules compute the isomorphism components and their forward and inverse
morphisms before {tactic}`simp` expands the natural isomorphisms into whiskerings, associators, and
unitors. For example, the same rule handles, at $`X`, the component of the
{name (full := CategoryTheory.Equivalence.unit)}`unit` of the composite and the component of the
forward morphism {name (full := CategoryTheory.Iso.hom)}`hom` of its
{name (full := CategoryTheory.Equivalence.unitIso)}`unitIso`. The morphism rules also have
reassociated forms for postcomposition.
-/

public section

namespace CategoryTheory.Equivalence

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] (e : C ≌ D) (f : D ≌ E)

/-- The unit isomorphism of a composite equivalence {lean}`e.trans f` at {lean}`X` is the unit
isomorphism of {lean}`e` at {lean}`X`, followed by {lean}`e.inverse` applied to the unit isomorphism
of {lean}`f` at {lean}`e.functor.obj X`. -/
@[simp↓]
theorem trans_unitIso_app (X : C) :
    (e.trans f).unitIso.app X =
      e.unitIso.app X ≪≫ e.inverse.mapIso (f.unitIso.app (e.functor.obj X)) := by
  ext
  simp

/-- The counit isomorphism of a composite equivalence {lean}`e.trans f` at {lean}`Y` is
{lean}`f.functor` applied to the counit isomorphism of {lean}`e` at {lean}`f.inverse.obj Y`,
followed by the counit isomorphism of {lean}`f` at {lean}`Y`. -/
@[simp↓]
theorem trans_counitIso_app (Y : E) :
    (e.trans f).counitIso.app Y =
      f.functor.mapIso (e.counitIso.app (f.inverse.obj Y)) ≪≫ f.counitIso.app Y := by
  ext
  simp

/-- The unit of a composite equivalence {lean}`e.trans f` at {lean}`X` is the unit of {lean}`e` at
{lean}`X`, followed by {lean}`e.inverse` applied to the unit of {lean}`f` at
{lean}`e.functor.obj X`. -/
@[to_dual (attr := reassoc (attr := simp↓)) trans_unitInv_app
  /-- The inverse unit of a composite equivalence `e.trans f` at `X` is `e.inverse` applied to the
  inverse unit of `f` at `e.functor.obj X`, followed by the inverse unit of `e` at `X`. -/]
theorem trans_unit_app (X : C) :
    dsimp% (e.trans f).unit.app X = e.unit.app X ≫ e.inverse.map (f.unit.app (e.functor.obj X)) :=
  congrArg Iso.hom (trans_unitIso_app e f X)

/-- The counit of a composite equivalence {lean}`e.trans f` at {lean}`Y` is {lean}`f.functor`
applied to the counit of {lean}`e` at {lean}`f.inverse.obj Y`, followed by the counit of {lean}`f`
at {lean}`Y`. -/
@[to_dual (attr := reassoc (attr := simp↓)) trans_counitInv_app
  /-- The inverse counit of a composite equivalence `e.trans f` at `Y` is the inverse counit of `f`
  at `Y`, followed by `f.functor` applied to the inverse counit of `e` at `f.inverse.obj Y`. -/]
theorem trans_counit_app (Y : E) :
    dsimp% (e.trans f).counit.app Y =
      f.functor.map (e.counit.app (f.inverse.obj Y)) ≫ f.counit.app Y :=
  congrArg Iso.hom (trans_counitIso_app e f Y)

end CategoryTheory.Equivalence
