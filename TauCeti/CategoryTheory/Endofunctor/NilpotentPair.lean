/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.CategoryTheory.Endofunctor.Identity
import scripts.DocRoles

set_option doc.verso true

/-!
# Nilpotent pairs

In a preadditive category $`C`, a *nilpotent pair* is a pair $`(x, \theta)` of an object $`x` and a
nilpotent endomorphism $`\theta` of $`x`, seen as an algebra of the identity functor
$`\mathbb{1}_C`; a morphism $`(x, \theta) \longrightarrow (y, \theta')` is an arrow
$`f : x \longrightarrow y` with $`\theta \gg f = f \gg \theta'`. Nilpotency is preserved by
isomorphisms of pairs, since these conjugate the endomorphisms
({name}`CategoryTheory.Endofunctor.Algebra.carrierIso_conj_endOf_str`), so the nilpotent pairs form
an isomorphism-closed full subcategory {forward_lean (ns := TauCeti)}`TauCeti.NilpotentPair C` of
{forward_lean (ns := TauCeti)}`CategoryTheory.Endofunctor.Algebra (CategoryTheory.Functor.id C)`.

For coherent sheaves on a curve over a finite field these are the sheaves with a nilpotent
endomorphism with which Schiffmann counts absolutely indecomposable vector bundles; their mass is
computed in
{name (scope := "TauCeti.CategoryTheory.Groupoid.Mass.Endomorphism")}`TauCeti.groupoidMass_nilpotentPair`.

## Main definitions

* {forward}`TauCeti.isNilpotentEndomorphism` of $`C`: the property of a pair $`(x, \theta)` that
  $`\theta` is nilpotent.
* {forward}`TauCeti.NilpotentPair` of $`C`: the category of nilpotent pairs.
* {forward}`TauCeti.NilpotentPair.mk`, {forward}`TauCeti.NilpotentPair.isoMk`,
  {forward}`TauCeti.NilpotentPair.forget`: the nilpotent pair of an object and a nilpotent
  endomorphism, the isomorphism of nilpotent pairs given by a conjugating isomorphism, and the
  functor forgetting the endomorphism.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. (2) 183 (2016), §2.2.
-/

public section

open CategoryTheory

universe v u

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The property of a pair $`(x, \theta)` of an object of a preadditive category and an endomorphism
that $`\theta` is nilpotent. -/
def isNilpotentEndomorphism : ObjectProperty (Endofunctor.Algebra (𝟭 C)) :=
  fun A => IsNilpotent (End.of A.str)

variable {C} in
@[simp]
theorem isNilpotentEndomorphism_iff (A : Endofunctor.Algebra (𝟭 C)) :
    isNilpotentEndomorphism C A ↔ IsNilpotent (End.of A.str) :=
  Iff.rfl

instance : (isNilpotentEndomorphism C).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨n, hn⟩ =>
    ⟨n, by rw [← Endofunctor.Algebra.carrierIso_conj_endOf_str e, ← Iso.conj_pow, hn]; ext; simp⟩

/-- The category of *nilpotent pairs* $`(x, \theta)` of an object $`x` of a preadditive category
{lean}`C` and a nilpotent endomorphism $`\theta` of $`x`; a morphism
$`(x, \theta) \longrightarrow (y, \theta')` is an arrow $`f : x \longrightarrow y` with
$`\theta \gg f = f \gg \theta'`. Its isomorphisms are the isomorphisms of {lean}`C` intertwining the
endomorphisms. -/
abbrev NilpotentPair : Type _ :=
  (isNilpotentEndomorphism C).FullSubcategory

namespace NilpotentPair

variable {C}

/-- The nilpotent pair $`(x, \theta)` of an object {lean}`x` and a nilpotent endomorphism {lean}`θ`
of {lean}`x`. -/
@[expose, simps]
def mk (x : C) (θ : End x) (hθ : IsNilpotent θ) : NilpotentPair C :=
  ⟨Endofunctor.Algebra.ofEnd x θ, (isNilpotentEndomorphism_iff _).mpr hθ⟩

/-- An isomorphism $`e : x \cong y` conjugating the nilpotent endomorphism {lean}`θ` into {lean}`θ'`
is an isomorphism of nilpotent pairs $`(x, \theta) \cong (y, \theta')`. -/
def isoMk {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (hθ : IsNilpotent θ)
    (hθ' : IsNilpotent θ') (h : e.conj θ = θ') : mk x θ hθ ≅ mk y θ' hθ' :=
  ObjectProperty.isoMk _ (Endofunctor.Algebra.ofEndIsoMk e h)

/-- The forward map of {name}`TauCeti.NilpotentPair.isoMk` on carriers is {lean}`e.hom`. -/
@[simp]
theorem isoMk_hom_hom_f {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (hθ : IsNilpotent θ)
    (hθ' : IsNilpotent θ') (h : e.conj θ = θ') : (isoMk e hθ hθ' h).hom.hom.f = e.hom :=
  Endofunctor.Algebra.ofEndIsoMk_hom_f e h

/-- The inverse map of {name}`TauCeti.NilpotentPair.isoMk` on carriers is {lean}`e.inv`. -/
@[simp]
theorem isoMk_inv_hom_f {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (hθ : IsNilpotent θ)
    (hθ' : IsNilpotent θ') (h : e.conj θ = θ') : (isoMk e hθ hθ' h).inv.hom.f = e.inv :=
  Endofunctor.Algebra.ofEndIsoMk_inv_f e h

variable (C) in
/-- The functor from nilpotent pairs to {lean}`C` forgetting the endomorphism. -/
@[expose, simps!]
def forget : NilpotentPair C ⥤ C :=
  (isNilpotentEndomorphism C).ι ⋙ Endofunctor.Algebra.forget (𝟭 C)

end NilpotentPair

end TauCeti
