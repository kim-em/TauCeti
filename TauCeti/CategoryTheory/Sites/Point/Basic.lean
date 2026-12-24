/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Point.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Germs of sheaves and fibres of products of presheaves of types at a point of a site

Let $`\Phi` be a point of a site $`(C, J)`. Two points of the fibre functor
$`\Phi.\operatorname{fiber}` come from a single one, because its category of elements is cofiltered
({forward}`CategoryTheory.GrothendieckTopology.Point.exists_fiber_map_eq_fiber_map_eq`).

The germ of a section of a sheaf $`S` at $`\Phi`,
{forward (full := CategoryTheory.GrothendieckTopology.Point.toSheafFiber)}`Point.toSheafFiber`, is
Mathlib's
{name (full := CategoryTheory.GrothendieckTopology.Point.toPresheafFiber)}`Point.toPresheafFiber`
for the underlying presheaf with its target written as the {name}`CategoryTheory.Functor.obj` of
{name}`CategoryTheory.GrothendieckTopology.Point.sheafFiber` (for $`\Phi`) at $`S`
({forward (full := CategoryTheory.GrothendieckTopology.Point.toSheafFiber_def)}`Point.toSheafFiber_def`).
Maps out of $`\operatorname{sheafFiber}_{\Phi}(S)` are determined by their values on germs
({forward (full := CategoryTheory.GrothendieckTopology.Point.sheafFiber_hom_ext)}`Point.sheafFiber_hom_ext`),
and germs are natural in the sheaf
({forward (full := CategoryTheory.GrothendieckTopology.Point.toSheafFiber_naturality)}`Point.toSheafFiber_naturality`),
so germ rules for such maps can be used by {tactic}`rw` and {tactic}`simp`.

The fibre of the product $`U \mapsto F_1(U) \times F_2(U)` of two presheaves of types (Mathlib's
{name}`CategoryTheory.FunctorToTypes.prod`) is the product of their fibres
({forward}`CategoryTheory.GrothendieckTopology.Point.presheafFiberProdEquiv`), because taking fibres
preserves finite limits.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (Φ : Point.{w} J)

/-- Two points of the fibre functor of {lean}`Φ` both come from a single one. -/
theorem exists_fiber_map_eq_fiber_map_eq {X Y : C} (x : Φ.fiber.obj X) (y : Φ.fiber.obj Y) :
    ∃ (Z : C) (z : Φ.fiber.obj Z) (f : Z ⟶ X) (g : Z ⟶ Y),
      Φ.fiber.map f z = x ∧ Φ.fiber.map g z = y := by
  let a := Φ.fiber.elementsMk X x
  let b := Φ.fiber.elementsMk Y y
  exact ⟨(IsCofiltered.min a b).obj, (IsCofiltered.min a b).val, (IsCofiltered.minToLeft a b).hom,
    (IsCofiltered.minToRight a b).hom, (IsCofiltered.minToLeft a b).map_val,
    (IsCofiltered.minToRight a b).map_val⟩

section SheafFiber

variable {A : Type*} [Category* A] [HasColimitsOfSize.{w, w} A]

/-- The germ at {lean}`Φ` of a section of a sheaf {lean}`S` over {lean}`X`. It is
{name}`Point.toPresheafFiber` for the underlying presheaf {lean}`S.obj`, with its target written as
{lean}`Φ.sheafFiber.obj S`, so that composing it with maps out of {lean}`Φ.sheafFiber.obj S` stays
well typed without unfolding {name}`Point.sheafFiber`. -/
noncomputable def toSheafFiber (X : C) (x : Φ.fiber.obj X) (S : Sheaf J A) :
    S.obj.obj (op X) ⟶ Φ.sheafFiber.obj S :=
  Φ.toPresheafFiber X x S.obj

/-- The germ of a section of a sheaf is the presheaf germ of the section of its underlying
presheaf. Use it to apply germ rules stated with {name}`Point.toPresheafFiber`. -/
theorem toSheafFiber_def (X : C) (x : Φ.fiber.obj X) (S : Sheaf J A) :
    Φ.toSheafFiber X x S = Φ.toPresheafFiber X x S.obj :=
  (rfl)

/-- Two maps out of the fibre of a sheaf agree if they agree on all germs. -/
theorem sheafFiber_hom_ext {S : Sheaf J A} {T : A} {f g : Φ.sheafFiber.obj S ⟶ T}
    (h : ∀ (X : C) (x : Φ.fiber.obj X), Φ.toSheafFiber X x S ≫ f = Φ.toSheafFiber X x S ≫ g) :
    f = g :=
  Φ.presheafFiber_hom_ext h

/-- Restricting a section along {lean}`f` does not change its germ at the image of the chosen fibre
element. -/
@[reassoc (attr := simp)]
theorem toSheafFiber_w {X Y : C} (f : X ⟶ Y) (x : Φ.fiber.obj X) (S : Sheaf J A) :
    S.obj.map f.op ≫ Φ.toSheafFiber X x S = Φ.toSheafFiber Y (Φ.fiber.map f x) S :=
  Φ.toPresheafFiber_w f x S.obj

/-- The fibre of a morphism of sheaves takes the germ of a section to the germ of its image. -/
@[reassoc (attr := simp)]
theorem toSheafFiber_naturality {S T : Sheaf J A} (b : S ⟶ T) (X : C) (x : Φ.fiber.obj X) :
    Φ.toSheafFiber X x S ≫ Φ.sheafFiber.map b = b.hom.app (op X) ≫ Φ.toSheafFiber X x T :=
  Φ.toPresheafFiber_naturality b.hom X x

end SheafFiber

variable [LocallySmall.{w} C] (F₁ F₂ : Cᵒᵖ ⥤ Type w)

/-- *The fibre of a product of presheaves of types is the product of the fibres*, because
taking fibres preserves finite limits. -/
noncomputable def presheafFiberProdEquiv :
    Φ.presheafFiber.obj (FunctorToTypes.prod F₁ F₂) ≃
      Φ.presheafFiber.obj F₁ × Φ.presheafFiber.obj F₂ :=
  (IsLimit.conePointUniqueUpToIso
    (mapIsLimitOfPreservesOfIsLimit Φ.presheafFiber _ _ (FunctorToTypes.binaryProductLimit _ _))
    (Types.binaryProductLimit _ _)).toEquiv

/-- The components of {name}`presheafFiberProdEquiv` are the maps of fibres induced by the two
projections. -/
theorem presheafFiberProdEquiv_apply (p : Φ.presheafFiber.obj (FunctorToTypes.prod F₁ F₂)) :
    Φ.presheafFiberProdEquiv F₁ F₂ p =
      (Φ.presheafFiber.map FunctorToTypes.prod.fst p,
        Φ.presheafFiber.map FunctorToTypes.prod.snd p) := by
  have h := fun j ↦ ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_hom_comp
    (mapIsLimitOfPreservesOfIsLimit Φ.presheafFiber _ _ (FunctorToTypes.binaryProductLimit F₁ F₂))
    (Types.binaryProductLimit (Φ.presheafFiber.obj F₁) (Φ.presheafFiber.obj F₂)) j) p
  exact Prod.ext (h ⟨.left⟩) (h ⟨.right⟩)

/-- On germs, {name}`presheafFiberProdEquiv` takes the germs of the two components. -/
@[simp]
theorem presheafFiberProdEquiv_toPresheafFiber (X : C) (x : Φ.fiber.obj X)
    (a : (FunctorToTypes.prod F₁ F₂).obj (op X)) :
    Φ.presheafFiberProdEquiv F₁ F₂ (Φ.toPresheafFiber X x (FunctorToTypes.prod F₁ F₂) a) =
      (Φ.toPresheafFiber X x F₁ a.1, Φ.toPresheafFiber X x F₂ a.2) := by
  rw [presheafFiberProdEquiv_apply, toPresheafFiber_naturality_apply,
    toPresheafFiber_naturality_apply, FunctorToTypes.prod.fst_app, FunctorToTypes.prod.snd_app,
    TypeCat.ofHom_apply, TypeCat.ofHom_apply]

end CategoryTheory.GrothendieckTopology.Point
