/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic

set_option doc.verso true

/-!
# Representations as functors on a one-object category

A $`k`-linear representation $`A` of a monoid $`G` is a functor {forward}`Rep.toFunctor` of $`A`
from the one-object category {forward_lean (ns := CategoryTheory)}`SingleObj G` to $`k`-modules,
sending the object to $`A` and $`g : G` to {name}`Rep.ρ` of $`A` at $`g`, and a morphism of
representations is a natural transformation between such functors. This defines the functor
{forward}`Rep.toFunctorCategory` $`k` $`G` from {name}`Rep` $`k` $`G` to functors from
{name}`CategoryTheory.SingleObj` $`G` to {name}`ModuleCat` $`k`, an equivalence of categories: up to
definitional equality it is the composite of Mathlib's {name}`Rep.RepToAction` with the equivalence
{name (scope := "Mathlib.CategoryTheory.Action.Basic")}`CategoryTheory.Action.functorCategoryEquivalence`.
Through it, constructions on functors out of {forward_lean (ns := CategoryTheory)}`SingleObj G`,
such as the homology of a category with coefficients in a functor, apply to representations.

Unlike Mathlib's composite, both definitions are reducible, so that {forward}`Rep.toFunctor` of $`A`
takes the value {name}`ModuleCat.of` of $`k` and $`A` and sends $`g` to {name}`ModuleCat.ofHom`
of {name}`Rep.ρ` of $`A` at $`g` up to reducible unfolding. Morphisms between such values
built from linear maps on $`A` then typecheck at the transparency
used by {tactic}`simp` and {tactic}`rw`.

## Main definitions

* {forward}`Rep.toFunctor` of $`A`: a representation as a functor from
  {name}`CategoryTheory.SingleObj` $`G` to {name}`ModuleCat` $`k`.
* {forward}`Rep.toFunctorCategory` for $`k` and $`G`: the functor from {name}`Rep` $`k` $`G` to
  functors from {name}`CategoryTheory.SingleObj` $`G` to {name}`ModuleCat` $`k` sending $`A` to
  {forward}`Rep.toFunctor` of $`A`.

## Main results

* The instance {name}`CategoryTheory.Functor.IsEquivalence` for {forward}`Rep.toFunctorCategory`
  with $`k` and $`G`.
-/

public section

noncomputable section

open CategoryTheory

universe w u v

namespace Rep

variable {k : Type u} {G : Type v} [Ring k] [Monoid G]

/-- A representation {lean}`A` of {lean}`G` as the functor {lean}`SingleObj G ⥤ ModuleCat k` sending
the object to {lean}`A` and $`g` to {name}`Rep.ρ` of $`A` at $`g`. -/
abbrev toFunctor (A : Rep.{w} k G) : SingleObj G ⥤ ModuleCat.{w} k where
  obj _ := ModuleCat.of k A
  map g := ModuleCat.ofHom (A.ρ g)
  map_id _ := by ext; simp [SingleObj.id_as_one]
  map_comp _ _ := by ext; simp [SingleObj.comp_as_mul]

variable (k G)

/-- Representations of {lean}`G` as functors {lean}`SingleObj G ⥤ ModuleCat k`: a representation
$`A` goes to {forward}`Rep.toFunctor` of $`A`, and a morphism of representations to the natural
transformation whose components are its underlying linear map. -/
abbrev toFunctorCategory : Rep.{w} k G ⥤ SingleObj G ⥤ ModuleCat.{w} k where
  obj A := A.toFunctor
  map f :=
    { app _ := ModuleCat.ofHom f.hom.toLinearMap
      naturality _ _ g := by ext; simp [hom_comm_apply] }

-- `toFunctorCategory k G` unfolds to Mathlib's composite, which is an equivalence.
instance : (toFunctorCategory.{w} k G).IsEquivalence :=
  Functor.isEquivalence_of_iso
    (F := RepToAction k G ⋙ (Action.functorCategoryEquivalence (ModuleCat.{w} k) G).functor)
    (Iso.refl _)

end Rep
