/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# Binary products with a terminal object and base change along projections

Mathlib's {name}`CategoryTheory.Limits.prod.leftUnitor` and
{name}`CategoryTheory.Limits.prod.rightUnitor` identify $`\top_C \times X` and $`X \times \top_C`
with $`X` for the chosen terminal object $`\top_C`. This file gives the same identifications,
natural in $`X`, for an arbitrary terminal object $`T`.

It also gives {forward}`CategoryTheory.IsPullback.of_prod_snd_with_id`, the second-factor
counterpart of Mathlib's {name}`CategoryTheory.IsPullback.of_prod_fst_with_id`, and deduces that
$`(X \times -)` and $`(- \times X)` preserve epimorphisms whenever epimorphisms in $`C` are stable
under base change.

## Main definitions and results

* {forward}`CategoryTheory.Limits.IsTerminal.prodRightUnitor`: the projections $`X \times T \to X`,
  as a natural isomorphism $`(- \times T) \cong \mathbf{1}_C`.
* {forward}`CategoryTheory.Limits.IsTerminal.prodLeftUnitor`: the projections $`T \times X \to X`,
  as a natural isomorphism $`(T \times -) \cong \mathbf{1}_C`.
* {forward}`CategoryTheory.IsPullback.of_prod_snd_with_id`: $`\mathbf{1}_X \times f` is the base
  change of $`f` along {name}`CategoryTheory.Limits.prod.snd` $`: X \times B \to B`.
* {forward}`CategoryTheory.Limits.preservesEpimorphisms_prod_functor_obj` and
  {forward}`CategoryTheory.Limits.preservesEpimorphisms_prod_functor_flip_obj`: $`(X \times -)` and
  $`(- \times X)` preserve epimorphisms when epimorphisms are stable under base change.
* {forward}`CategoryTheory.Limits.prod.map_epi_of_isStableUnderBaseChange`: a product of two
  epimorphisms is an epimorphism when epimorphisms are stable under base change.
* {forward}`CategoryTheory.IsPullback.prodMap`: the product of two pullback squares is a pullback
  square.
-/

public section

noncomputable section

universe v u

namespace CategoryTheory.Limits.IsTerminal

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] {T : C} (hT : IsTerminal T)

/-- For a terminal object {lean}`T`, the projections $`X \times T \to X` onto the first factor form
a natural isomorphism $`(- \times T) \cong \mathbf{1}_C`. -/
def prodRightUnitor : prod.functor.flip.obj T ≅ 𝟭 C :=
  NatIso.ofComponents (fun X ↦ BinaryFan.rightUnitor hT (limit.isLimit (pair X T)))
    fun f ↦ prod.map_fst f (𝟙 T)

/-- The component of {name}`prodRightUnitor` at {lean}`X` is the first projection {lean}`X ⨯ T ⟶ X`.
-/
@[simp]
lemma prodRightUnitor_hom_app (X : C) : hT.prodRightUnitor.hom.app X = (prod.fst : X ⨯ T ⟶ X) := by
  rfl

/-- The inverse component of {name}`prodRightUnitor` at {lean}`X` is
{lean}`prod.lift (𝟙 X) (hT.from X)`. -/
@[simp]
lemma prodRightUnitor_inv_app (X : C) :
    hT.prodRightUnitor.inv.app X = (prod.lift (𝟙 X) (hT.from X) : X ⟶ X ⨯ T) := by
  apply (cancel_mono (hT.prodRightUnitor.hom.app X)).1
  rw [Iso.inv_hom_id_app, prodRightUnitor_hom_app]
  exact (prod.lift_fst (𝟙 X) (hT.from X)).symm

/-- For a terminal object {lean}`T`, the projections $`T \times X \to X` onto the second factor form
a natural isomorphism $`(T \times -) \cong \mathbf{1}_C`. -/
def prodLeftUnitor : prod.functor.obj T ≅ 𝟭 C :=
  NatIso.ofComponents (fun X ↦ BinaryFan.leftUnitor hT (limit.isLimit (pair T X)))
    fun f ↦ prod.map_snd (𝟙 T) f

/-- The component of {name}`prodLeftUnitor` at {lean}`X` is the second projection {lean}`T ⨯ X ⟶ X`.
-/
@[simp]
lemma prodLeftUnitor_hom_app (X : C) : hT.prodLeftUnitor.hom.app X = (prod.snd : T ⨯ X ⟶ X) := by
  rfl

/-- The inverse component of {name}`prodLeftUnitor` at {lean}`X` is
{lean}`prod.lift (hT.from X) (𝟙 X)`. -/
@[simp]
lemma prodLeftUnitor_inv_app (X : C) :
    hT.prodLeftUnitor.inv.app X = (prod.lift (hT.from X) (𝟙 X) : X ⟶ T ⨯ X) := by
  apply (cancel_mono (hT.prodLeftUnitor.hom.app X)).1
  rw [Iso.inv_hom_id_app, prodLeftUnitor_hom_app]
  exact (prod.lift_snd (hT.from X) (𝟙 X)).symm

end CategoryTheory.Limits.IsTerminal

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

/-- For any object {lean}`X` and morphism $`f : A \longrightarrow B`,
{lean}`prod.map (𝟙 X) f : X ⨯ A ⟶ X ⨯ B` is the base change of {lean}`f` along
{lean}`prod.snd : X ⨯ B ⟶ B`. This is the second-factor counterpart of
{name}`CategoryTheory.IsPullback.of_prod_fst_with_id`. -/
lemma IsPullback.of_prod_snd_with_id {A B : C} (X : C) (f : A ⟶ B) [HasBinaryProduct X A]
    [HasBinaryProduct X B] :
    IsPullback prod.snd (prod.map (𝟙 X) f) f prod.snd where
  isLimit' := ⟨PullbackCone.isLimitAux' _ fun s ↦
    ⟨prod.lift (s.snd ≫ prod.fst) s.fst, by simp, by ext <;> simp [PullbackCone.condition],
      fun {m} h₁ h₂ ↦ by
        dsimp at m h₁ h₂ ⊢
        ext
        · simp [← h₂]
        · simpa using h₁⟩⟩

namespace Limits

/-- In a category with binary products whose epimorphisms are stable under base change, taking the
binary product $`X \times -` on the left preserves epimorphisms. -/
instance preservesEpimorphisms_prod_functor_obj [HasBinaryProducts C]
    [(MorphismProperty.epimorphisms C).IsStableUnderBaseChange] (X : C) :
    (prod.functor.obj X).PreservesEpimorphisms where
  preserves f _ := MorphismProperty.of_isPullback (P := MorphismProperty.epimorphisms C)
    (IsPullback.of_prod_snd_with_id X f) ‹_›

/-- In a category with binary products whose epimorphisms are stable under base change, taking the
binary product $`- \times X` on the right preserves epimorphisms. -/
instance preservesEpimorphisms_prod_functor_flip_obj [HasBinaryProducts C]
    [(MorphismProperty.epimorphisms C).IsStableUnderBaseChange] (X : C) :
    (prod.functor.flip.obj X).PreservesEpimorphisms where
  preserves f _ := MorphismProperty.of_isPullback (P := MorphismProperty.epimorphisms C)
    (IsPullback.of_prod_fst_with_id f X) ‹_›

end Limits

/-- In a category with binary products whose epimorphisms are stable under base change, a product
of two epimorphisms is an epimorphism. -/
instance Limits.prod.map_epi_of_isStableUnderBaseChange [HasBinaryProducts C]
    [(MorphismProperty.epimorphisms C).IsStableUnderBaseChange] {A B A' B' : C} (f : A ⟶ B)
    (g : A' ⟶ B') [Epi f] [Epi g] : Epi (prod.map f g) := by
  have h₁ : Epi (prod.map f (𝟙 A')) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.epimorphisms C)
      (IsPullback.of_prod_fst_with_id f A') ‹_›
  have h₂ : Epi (prod.map (𝟙 B) g) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.epimorphisms C)
      (IsPullback.of_prod_snd_with_id B g) ‹_›
  simpa using epi_comp (prod.map f (𝟙 A')) (prod.map (𝟙 B) g)

/-- The product of two pullback squares is a pullback square. In particular the product of two
kernel pairs is the kernel pair of the product of the two morphisms. -/
theorem IsPullback.prodMap {W X Y Z W' X' Y' Z' : C} [HasBinaryProduct W W']
    [HasBinaryProduct X X'] [HasBinaryProduct Y Y'] [HasBinaryProduct Z Z'] {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (h : IsPullback a b f g) (h' : IsPullback a' b' f' g') :
    IsPullback (prod.map a a') (prod.map b b') (prod.map f f') (prod.map g g') := by
  refine IsPullback.mk' ?_ ?_ ?_
  · ext <;> simp [h.w, h'.w]
  · intro T φ φ' h₁ h₂
    have e₁ := congrArg (· ≫ prod.fst) h₁
    have e₂ := congrArg (· ≫ prod.snd) h₁
    have e₃ := congrArg (· ≫ prod.fst) h₂
    have e₄ := congrArg (· ≫ prod.snd) h₂
    simp only [Category.assoc, prod.map_fst, prod.map_snd] at e₁ e₂ e₃ e₄
    apply prod.hom_ext
    · exact IsPullback.hom_ext h (by simpa using e₁) (by simpa using e₃)
    · exact IsPullback.hom_ext h' (by simpa using e₂) (by simpa using e₄)
  · intro T x y hxy
    have h₁ : (x ≫ prod.fst) ≫ f = (y ≫ prod.fst) ≫ g := by
      simpa using congrArg (· ≫ prod.fst) hxy
    have h₂ : (x ≫ prod.snd) ≫ f' = (y ≫ prod.snd) ≫ g' := by
      simpa using congrArg (· ≫ prod.snd) hxy
    refine ⟨prod.lift (h.lift _ _ h₁) (h'.lift _ _ h₂), ?_, ?_⟩
    · ext <;> simp
    · ext <;> simp

end CategoryTheory
