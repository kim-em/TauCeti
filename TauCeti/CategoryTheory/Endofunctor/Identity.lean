/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import TauCeti.CategoryTheory.Aut.Conjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebras of the identity functor: objects with an endomorphism

An algebra of the identity functor $`\mathbb{1}_C` is a pair $`(x, \theta)` of an object $`x` of
$`C` and an endomorphism $`\theta` of $`x`, and a morphism
$`(x, \theta) \longrightarrow (y, \theta')` is an arrow $`f : x \longrightarrow y` intertwining the
endomorphisms, $`\theta \gg f = f \gg \theta'`. This file describes the isomorphisms of such pairs
through conjugation: an isomorphism $`e : x \cong y` conjugating $`\theta` into $`\theta'` is an
isomorphism of pairs ({forward}`CategoryTheory.Endofunctor.Algebra.ofEndIsoMk`), every isomorphism
of pairs conjugates one endomorphism into the other
({forward}`CategoryTheory.Endofunctor.Algebra.carrierIso_conj_endOf_str`), and the automorphisms of
$`(x, \theta)` form the stabilizer of $`\theta` for the conjugation action
{name}`CategoryTheory.Aut.conjMulAction` of $`\operatorname{Aut} x` on $`\operatorname{End} x`
({forward}`CategoryTheory.Endofunctor.Algebra.autOfEndMulEquivStabilizer`).

## Main definitions

* {forward_lean}`CategoryTheory.Endofunctor.Algebra.ofEnd x θ`: the pair $`(x, \theta)`.
* {forward}`CategoryTheory.Endofunctor.Algebra.ofEndIsoMk`: the isomorphism of pairs given by an
  isomorphism conjugating the endomorphisms.
* {forward}`CategoryTheory.Endofunctor.Algebra.carrierIso`: the isomorphism of carriers underlying
  an isomorphism of algebras.
* {forward}`CategoryTheory.Endofunctor.Algebra.autOfEndMulEquivStabilizer`: the automorphisms of
  $`(x, \theta)` are the stabilizer of $`\theta` under conjugation.

## Main results

* {forward}`CategoryTheory.Endofunctor.Algebra.carrierIso_conj_endOf_str`,
  {forward}`CategoryTheory.Endofunctor.Algebra.carrierIso_conj`: an isomorphism of pairs conjugates
  one endomorphism into the other.
-/

public section

universe v u

namespace CategoryTheory.Endofunctor.Algebra

variable {C : Type u} [Category.{v} C]

/-- The pair $`(x, \theta)` of an object and an endomorphism, as an algebra of the identity functor.
It is reducible, so that the carrier of {lean}`ofEnd x θ` is {lean}`x` up to reducible unfolding. -/
@[simps]
abbrev ofEnd (x : C) (θ : End x) : Algebra (𝟭 C) where
  a := x
  str := θ.asHom

/-- Every algebra of the identity functor is the pair of its carrier and its structure map. -/
@[simp]
theorem ofEnd_eta (A : Algebra (𝟭 C)) : ofEnd A.a (End.of A.str) = A :=
  rfl

/-- An isomorphism $`e : x \cong y` conjugating {lean}`θ` into {lean}`θ'` is an isomorphism of pairs
$`(x, \theta) \cong (y, \theta')`. -/
def ofEndIsoMk {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (h : e.conj θ = θ') :
    ofEnd x θ ≅ ofEnd y θ' :=
  isoMk e (by subst h; simp [Iso.conj_apply_asHom])

/-- The forward map of {lean}`CategoryTheory.Endofunctor.Algebra.ofEndIsoMk e h` is {lean}`e.hom`.
-/
@[simp]
theorem ofEndIsoMk_hom_f {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (h : e.conj θ = θ') :
    (ofEndIsoMk e h).hom.f = e.hom :=
  (rfl)

/-- The inverse map of {lean}`CategoryTheory.Endofunctor.Algebra.ofEndIsoMk e h` is {lean}`e.inv`.
-/
@[simp]
theorem ofEndIsoMk_inv_f {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (h : e.conj θ = θ') :
    (ofEndIsoMk e h).inv.f = e.inv :=
  (rfl)

/-- The isomorphism of carriers underlying an isomorphism of algebras, the image of the isomorphism
under {name}`CategoryTheory.Endofunctor.Algebra.forget`, stated between the carriers {lean}`A.a` and
{lean}`B.a` (as Mathlib's {name}`CategoryTheory.Comma.leftIso` is for comma categories). -/
def carrierIso {F : C ⥤ C} {A B : Algebra F} (e : A ≅ B) : A.a ≅ B.a :=
  (forget F).mapIso e

/-- The forward map of {lean}`CategoryTheory.Endofunctor.Algebra.carrierIso e` is {lean}`e.hom.f`.
-/
@[simp]
theorem carrierIso_hom {F : C ⥤ C} {A B : Algebra F} (e : A ≅ B) :
    (carrierIso e).hom = e.hom.f :=
  (rfl)

/-- The inverse map of {lean}`CategoryTheory.Endofunctor.Algebra.carrierIso e` is {lean}`e.inv.f`.
-/
@[simp]
theorem carrierIso_inv {F : C ⥤ C} {A B : Algebra F} (e : A ≅ B) :
    (carrierIso e).inv = e.inv.f :=
  (rfl)

/-- An isomorphism of pairs conjugates one endomorphism into the other. -/
theorem carrierIso_conj_endOf_str {A B : Algebra (𝟭 C)} (e : A ≅ B) :
    (carrierIso e).conj (End.of A.str) = End.of B.str := by
  ext
  rw [Iso.conj_apply_asHom, Iso.inv_comp_eq, carrierIso_hom]
  simpa using e.hom.h.symm

/-- An isomorphism of pairs $`(x, \theta) \cong (y, \theta')` conjugates {lean}`θ` into {lean}`θ'`.
-/
theorem carrierIso_conj {x y : C} {θ : End x} {θ' : End y} (e : ofEnd x θ ≅ ofEnd y θ') :
    (carrierIso e).conj θ = θ' :=
  carrierIso_conj_endOf_str e

attribute [local instance] Aut.conjMulAction

/-- The automorphisms of a pair $`(x, \theta)` are the automorphisms of {lean}`x` commuting with
{lean}`θ`: the stabilizer of {lean}`θ` for the conjugation action of {lean}`Aut x` on {lean}`End x`.
-/
def autOfEndMulEquivStabilizer (x : C) (θ : End x) :
    Aut (ofEnd x θ) ≃* MulAction.stabilizer (Aut x) θ where
  toFun a := ⟨.of (carrierIso a.asIso),
    Aut.mem_stabilizer_conj_iff.mpr (by simpa using a.asIso.hom.h.symm)⟩
  invFun e := .of (ofEndIsoMk e.val.asIso
    ((Aut.conj_smul_def _ _).symm.trans (MulAction.mem_stabilizer_iff.mp e.property)))
  left_inv a := by ext; simp
  right_inv e := by ext; simp
  map_mul' a b := by ext; simp

/-- An automorphism of $`(x, \theta)` is sent to its isomorphism of carriers. -/
@[simp]
theorem autOfEndMulEquivStabilizer_apply_coe_asIso (x : C) (θ : End x) (a : Aut (ofEnd x θ)) :
    (autOfEndMulEquivStabilizer x θ a : Aut x).asIso = carrierIso a.asIso :=
  (rfl)

/-- An automorphism of {lean}`x` stabilizing {lean}`θ` is sent to the isomorphism of pairs it
induces. -/
@[simp]
theorem autOfEndMulEquivStabilizer_symm_apply_asIso (x : C) (θ : End x)
    (e : MulAction.stabilizer (Aut x) θ) :
    ((autOfEndMulEquivStabilizer x θ).symm e).asIso =
      ofEndIsoMk e.val.asIso
        ((Aut.conj_smul_def _ _).symm.trans (MulAction.mem_stabilizer_iff.mp e.property)) :=
  (rfl)

end CategoryTheory.Endofunctor.Algebra
