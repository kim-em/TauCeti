/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.LocalRing.Basic
import TauCeti.CategoryTheory.Endomorphism
import TauCeti.CategoryTheory.IrreducibleMorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# Endomorphism rings under isomorphisms and additive functors

In a preadditive category, isomorphic objects have isomorphic endomorphism rings: conjugation
{name (full := CategoryTheory.Iso.conj)}`Iso.conj` is additive. The corner of
$`\operatorname{End} X` at a split idempotent is the endomorphism ring of its image. An additive
functor $`F` induces a ring homomorphism from $`\operatorname{End} X` to
$`\operatorname{End}(F(X))`, refining the monoid homomorphism
{name (full := CategoryTheory.Functor.mapEnd)}`Functor.mapEnd`, and it is surjective when $`F` is
full.

## Main definitions

* {forward}`CategoryTheory.Iso.endRingEquiv`: the ring isomorphism
  $`\operatorname{End} X \simeq_{+*} \operatorname{End} Y` induced by $`X \cong Y`.
* {forward}`CategoryTheory.End.opRingEquiv`: the endomorphism ring of an object in the opposite
  category is the opposite of its original endomorphism ring.
* {forward}`CategoryTheory.Functor.mapEndRingHom`: the ring homomorphism from
  $`\operatorname{End} X` to $`\operatorname{End}(F(X))` of an additive functor.
* {forward}`IsIdempotentElem.endRingEquivCorner`: for an idempotent $`e = p \gg i` of $`X` split
  through $`Y` ($`i \gg p = 𝟙 Y`), the corner $`e \, (\operatorname{End} X) \, e` is the
  endomorphism ring of $`Y`.

## Main results

* {forward}`CategoryTheory.Iso.endRingEquiv_apply_asHom` and
  {forward}`CategoryTheory.Functor.mapEndRingHom_apply_asHom`: the underlying morphisms.
* {forward}`CategoryTheory.Functor.coe_mapEndRingHom`: the ring homomorphism has the underlying
  function of {name (full := CategoryTheory.Functor.mapEnd)}`Functor.mapEnd`.
* {forward}`CategoryTheory.Functor.mapEndRingHom_surjective`: a full additive functor is surjective
  on endomorphism rings.
* {forward}`TauCeti.isSplitEpi_or_isSplitEpi_of_add_eq_id` and
  {forward}`TauCeti.isSplitMono_or_isSplitMono_of_add_eq_id`: when an object has a local
  endomorphism ring, a decomposition of its identity into two composites singles out a split factor.
-/

public section

namespace CategoryTheory.End

variable {C : Type*} [Category* C] [Preadditive C]

/-- Taking the opposite of an endomorphism reverses the order of multiplication. -/
def opRingEquiv (X : C) : (End X)ᵐᵒᵖ ≃+* End (Opposite.op X) where
  toFun f := End.of f.unop.asHom.op
  invFun f := MulOpposite.op (End.of f.asHom.unop)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := End.ext op_comp
  map_add' f g := End.ext (op_add C f.unop.asHom g.unop.asHom)

/-- The opposite ring equivalence takes the opposite of the underlying morphism. -/
@[simp]
theorem opRingEquiv_apply_asHom (X : C) (f : (End X)ᵐᵒᵖ) :
    (opRingEquiv X f).asHom = f.unop.asHom.op :=
  (rfl)

/-- The inverse of the opposite ring equivalence unopposes the underlying morphism. -/
@[simp]
theorem opRingEquiv_symm_apply_unop_asHom (X : C) (f : End (Opposite.op X)) :
    ((opRingEquiv X).symm f).unop.asHom = f.asHom.unop :=
  (rfl)

end CategoryTheory.End

namespace CategoryTheory.Iso

variable {C : Type*} [Category* C] [Preadditive C]

/-- Isomorphic objects have isomorphic endomorphism rings: {name}`Iso.conj` is additive. -/
def endRingEquiv {X Y : C} (φ : X ≅ Y) : End X ≃+* End Y where
  __ := φ.conj
  map_add' f g := by ext; simp

/-- The ring isomorphism of $`\varphi : X \cong Y` conjugates an endomorphism by {lean}`φ`. -/
@[simp]
theorem endRingEquiv_apply_asHom {X Y : C} (φ : X ≅ Y) (f : End X) :
    (φ.endRingEquiv f).asHom = φ.inv ≫ f.asHom ≫ φ.hom := by
  simp [endRingEquiv]

end CategoryTheory.Iso

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- An additive functor induces a ring homomorphism on endomorphism rings, refining
{name}`CategoryTheory.Functor.mapEnd`. -/
def mapEndRingHom (F : C ⥤ D) [F.Additive] (X : C) : End X →+* End (F.obj X) where
  __ := F.mapEnd X
  map_zero' := by ext; simp [mapEnd]
  map_add' f g := by ext; simp [mapEnd]

/-- The ring homomorphism of an additive functor applies the functor to an endomorphism. -/
@[simp]
theorem mapEndRingHom_apply_asHom (F : C ⥤ D) [F.Additive] (X : C) (f : End X) :
    (F.mapEndRingHom X f).asHom = F.map f.asHom := by
  simp [mapEndRingHom, mapEnd]

/-- The ring homomorphism of an additive functor has the same underlying function as the monoid
homomorphism {name}`Functor.mapEnd`. -/
theorem coe_mapEndRingHom (F : C ⥤ D) [F.Additive] (X : C) : ⇑(F.mapEndRingHom X) = F.mapEnd X :=
  (rfl)

/-- A full additive functor induces a surjection on endomorphism rings. -/
theorem mapEndRingHom_surjective (F : C ⥤ D) [F.Additive] [F.Full] (X : C) :
    Function.Surjective (F.mapEndRingHom X) := by
  rw [coe_mapEndRingHom, mapEnd_surjective_iff]
  exact F.map_surjective

end CategoryTheory.Functor

namespace IsIdempotentElem

open CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C]

/-- *The corner of {lean}`End X` at a split idempotent is the endomorphism ring of its image*: if
$`e = p \gg i` with $`i \gg p = 𝟙 Y`, then $`g \mapsto p \gg g \gg i` identifies {lean}`End Y` with
$`e \, (\operatorname{End} X) \, e`. -/
noncomputable def endRingEquivCorner {X Y : C} {e : End X} (he : IsIdempotentElem e)
    (i : Y ⟶ X) (p : X ⟶ Y) (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e.asHom) :
    End Y ≃+* he.Corner where
  toFun g := ⟨End.of (p ≫ g.asHom ≫ i), by
    refine (Subsemigroup.mem_corner_iff he).2 ⟨End.ext ?_, End.ext ?_⟩ <;>
      simp [← hpi, reassoc_of% hip]⟩
  invFun c := End.of (i ≫ c.val.asHom ≫ p)
  left_inv g := End.ext (by simp [reassoc_of% hip, hip])
  right_inv c := by
    obtain ⟨c, hc⟩ := c
    obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).1 hc
    have hl' : c.asHom ≫ e.asHom = c.asHom := by simpa using congrArg End.asHom hl
    have hr' : e.asHom ≫ c.asHom = c.asHom := by simpa using congrArg End.asHom hr
    refine Subtype.ext (End.ext ?_)
    -- Unfold the two `End.of` wrappers to compare the underlying morphisms.
    change p ≫ (i ≫ c.asHom ≫ p) ≫ i = c.asHom
    calc p ≫ (i ≫ c.asHom ≫ p) ≫ i = (p ≫ i) ≫ c.asHom ≫ (p ≫ i) := by simp only [Category.assoc]
      _ = c.asHom := by rw [hpi, hl', hr']
  map_mul' g h := by
    apply Subtype.ext
    -- The corner is a subtype of `End X` whose product is the product of `End X`.
    change End.of (p ≫ (g * h).asHom ≫ i) = End.of (p ≫ g.asHom ≫ i) * End.of (p ≫ h.asHom ≫ i)
    ext
    simp [reassoc_of% hip]
  map_add' g h := by
    apply Subtype.ext
    -- The corner is a subtype of `End X` whose sum is the sum of `End X`.
    change End.of (p ≫ (g + h).asHom ≫ i) = End.of (p ≫ g.asHom ≫ i) + End.of (p ≫ h.asHom ≫ i)
    ext
    simp

@[simp]
theorem endRingEquivCorner_apply_val_asHom {X Y : C} {e : End X} (he : IsIdempotentElem e)
    (i : Y ⟶ X) (p : X ⟶ Y) (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e.asHom) (g : End Y) :
    (he.endRingEquivCorner i p hip hpi g).val.asHom = p ≫ g.asHom ≫ i :=
  (rfl)

@[simp]
theorem endRingEquivCorner_symm_apply_asHom {X Y : C} {e : End X} (he : IsIdempotentElem e)
    (i : Y ⟶ X) (p : X ⟶ Y) (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e.asHom) (c : he.Corner) :
    ((he.endRingEquivCorner i p hip hpi).symm c).asHom = i ≫ c.val.asHom ≫ p :=
  (rfl)

end IsIdempotentElem

namespace TauCeti

open CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] {Z A B : C}

/-- *The identity of an object with a local endomorphism ring cannot be a sum of two morphisms
factoring through non-split-epimorphisms into it.* -/
theorem isSplitEpi_or_isSplitEpi_of_add_eq_id [IsLocalRing (End Z)] {a : Z ⟶ A} {x : A ⟶ Z}
    {b : Z ⟶ B} {y : B ⟶ Z} (h : a ≫ x + b ≫ y = 𝟙 Z) : IsSplitEpi x ∨ IsSplitEpi y := by
  have hab : End.of (a ≫ x) + End.of (b ≫ y) = (1 : End Z) := End.ext h
  refine (IsLocalRing.isUnit_or_isUnit_of_add_one hab).imp (fun hu ↦ ?_) fun hu ↦ ?_
  · have : IsIso (a ≫ x) := (isUnit_iff_isIso _).mp hu
    exact isSplitEpi_of_isSplitEpi_comp a x
  · have : IsIso (b ≫ y) := (isUnit_iff_isIso _).mp hu
    exact isSplitEpi_of_isSplitEpi_comp b y

/-- *The identity of an object with a local endomorphism ring cannot be a sum of two morphisms
factoring through non-split-monomorphisms out of it.* -/
theorem isSplitMono_or_isSplitMono_of_add_eq_id [IsLocalRing (End Z)] {x : Z ⟶ A} {a : A ⟶ Z}
    {y : Z ⟶ B} {b : B ⟶ Z} (h : x ≫ a + y ≫ b = 𝟙 Z) : IsSplitMono x ∨ IsSplitMono y := by
  have hab : End.of (x ≫ a) + End.of (y ≫ b) = (1 : End Z) := End.ext h
  refine (IsLocalRing.isUnit_or_isUnit_of_add_one hab).imp (fun hu ↦ ?_) fun hu ↦ ?_
  · have : IsIso (x ≫ a) := (isUnit_iff_isIso _).mp hu
    exact isSplitMono_of_isSplitMono_comp x a
  · have : IsIso (y ≫ b) := (isUnit_iff_isIso _).mp hu
    exact isSplitMono_of_isSplitMono_comp y b

end TauCeti
