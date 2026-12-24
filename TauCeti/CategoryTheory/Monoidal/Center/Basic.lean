/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic identities for half-braidings

A half-braiding $`b` (a term of {name}`CategoryTheory.HalfBraiding` $`X`) on an object $`X` of a
monoidal category $`C` is a natural family of isomorphisms {name}`CategoryTheory.HalfBraiding.β` of
$`b` at $`U`, an isomorphism $`X \otimes U \cong U \otimes X`, monoidal in $`U`. This file records
consequences of these axioms that Mathlib does not state: the component at the unit object is forced
to be the composite of the unitors, the inverse components are again monoidal and natural in $`U`,
and contracting $`U \otimes X \otimes V` against the unit does not depend on which way $`X` is moved
out.

## Main declarations

* {forward}`CategoryTheory.HalfBraiding.β_tensorUnit_hom`: a half-braiding at the unit is the
  composite of the unitors;
* {forward}`CategoryTheory.HalfBraiding.β_hom_comp_tensorHom_comp_leftUnitor_hom`: contracting both
  inputs of a half-braiding to the tensor unit removes the half-braiding;
* {forward}`CategoryTheory.HalfBraiding.monoidal_inv`: the inverse of a half-braiding at a tensor
  product, computed from the factors;
* {forward}`CategoryTheory.HalfBraiding.naturality_inv`: naturality of the inverse of a
  half-braiding;
* {forward}`CategoryTheory.HalfBraiding.inv_whiskerRight_comp_whiskerLeft`: for
  $`g : U \otimes V \longrightarrow 𝟙_C`, contracting $`U \otimes X \otimes V` with $`g` after
  moving $`X` to the left of $`U` agrees with doing so after moving $`X` to the right of $`V`;
* {forward}`CategoryTheory.Center.mkIso`: an isomorphism in the centre from an isomorphism of
  underlying objects commuting with the half-braidings;
* {forward}`CategoryTheory.Center.braiding_hom_f'` and
  {forward}`CategoryTheory.Center.braiding_inv_f'`: the braiding of the centre is computed by the
  half-braiding of its first factor.

## References

* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §7.13
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace HalfBraiding

variable {X : C} (b : HalfBraiding X)

/-- A half-braiding at the unit object is the composite of the unitors. -/
@[simp]
theorem β_tensorUnit_hom : (b.β (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
  have h₁ := b.naturality (λ_ (𝟙_ C)).hom
  rw [b.monoidal] at h₁
  -- Cancel the invertible `(b.β (𝟙_ C)).hom` on the right of `h₁`.
  have h₂ : X ◁ (λ_ (𝟙_ C)).hom =
      (α_ _ _ _).inv ≫ (b.β (𝟙_ C)).hom ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ (λ_ _).hom := by
    rw [← cancel_mono (b.β (𝟙_ C)).hom, h₁]
    simp only [Category.assoc]
    monoidal
  have h₃ : ((b.β (𝟙_ C)).hom ≫ (λ_ X).hom) ▷ 𝟙_ C = (ρ_ X).hom ▷ 𝟙_ C := by
    rw [comp_whiskerRight, ← cancel_epi (α_ _ _ _).inv]
    calc
      _ = ((α_ _ _ _).inv ≫ (b.β (𝟙_ C)).hom ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ (λ_ _).hom) ≫
            (λ_ _).inv ≫ (α_ _ _ _).inv ≫ (λ_ X).hom ▷ 𝟙_ C := by monoidal
      _ = _ := by rw [← h₂]; monoidal
  rw [← cancel_mono (λ_ X).hom]
  simpa [whiskerRight_id] using congrArg (fun f ↦ (ρ_ _).inv ≫ f ≫ (ρ_ _).hom) h₃

/-- Contracting both inputs to the tensor unit removes the half-braiding. -/
theorem β_hom_comp_tensorHom_comp_leftUnitor_hom {U : C}
    (e : X ⟶ 𝟙_ C) (f : U ⟶ 𝟙_ C) :
    (b.β U).hom ≫ (f ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom =
      (e ⊗ₘ f) ≫ (λ_ (𝟙_ C)).hom := by
  calc
    _ = X ◁ f ≫ (ρ_ X).hom ≫ e := by
      rw [tensorHom_def, Category.assoc, ← b.naturality_assoc, b.β_tensorUnit_hom]
      simp
    _ = _ := by
      simp only [tensorHom_def', whiskerRight_id, Category.assoc]
      monoidal

/-- The inverse of a half-braiding at a tensor product, computed from the factors. -/
@[simp]
theorem monoidal_inv (U U' : C) :
    (b.β (U ⊗ U')).inv =
      (α_ _ _ _).hom ≫ U ◁ (b.β U').inv ≫ (α_ _ _ _).inv ≫ (b.β U).inv ▷ U' ≫
        (α_ _ _ _).hom := by
  apply Iso.inv_ext
  simp [b.monoidal]

/-- Naturality of the inverse of a half-braiding. -/
@[reassoc (attr := simp)]
theorem naturality_inv {U U' : C} (f : U ⟶ U') :
    f ▷ X ≫ (b.β U').inv = (b.β U).inv ≫ X ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, b.naturality, Iso.inv_hom_id_assoc]

/-- For $`g : U \otimes V \longrightarrow 𝟙_C`, moving {lean}`X` from the right of {lean}`U` to its
left with the inverse half-braiding and then contracting $`U \otimes V` with {lean}`g` is the same
as moving {lean}`X` from the left of {lean}`V` to its right with the half-braiding and then
contracting with {lean}`g`. -/
theorem inv_whiskerRight_comp_whiskerLeft {U V : C} (g : U ⊗ V ⟶ 𝟙_ C) :
    (b.β U).inv ▷ V ⊗≫ X ◁ g ⊗≫ 𝟙 X = 𝟙 _ ⊗≫ U ◁ (b.β V).hom ⊗≫ g ▷ X ⊗≫ 𝟙 X := by
  have h := b.naturality g
  rw [b.monoidal, β_tensorUnit_hom] at h
  calc
    _ = (b.β U).inv ▷ V ⊗≫ (X ◁ g ≫ (ρ_ X).hom ≫ (λ_ X).inv) ⊗≫ 𝟙 X := by monoidal
    _ = (b.β U).inv ▷ V ⊗≫ (b.β U).hom ▷ V ⊗≫ U ◁ (b.β V).hom ⊗≫ g ▷ X ⊗≫ 𝟙 X := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ ((b.β U).inv ▷ V ≫ (b.β U).hom ▷ V) ⊗≫ U ◁ (b.β V).hom ⊗≫ g ▷ X ⊗≫ 𝟙 X := by
      monoidal
    _ = _ := by rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]; monoidal

end HalfBraiding

namespace Center

/-- Construct an isomorphism in the Drinfeld centre from an isomorphism of underlying objects
commuting with the half-braidings. Unlike {name}`CategoryTheory.Center.isoMk`, whose inverse has
underlying morphism {name}`CategoryTheory.inv` applied to {name}`CategoryTheory.Center.Hom.f` of
$`f`, the inverse here has underlying morphism {lean}`e.inv`. -/
@[expose, simps]
def mkIso {X Y : Center C} (e : X.1 ≅ Y.1)
    (comm : ∀ U, e.hom ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ e.hom) : X ≅ Y where
  hom := ⟨e.hom, comm⟩
  inv := ⟨e.inv, fun U ↦ (CommSq.horiz_inv (f := whiskerRightIso e U) (i := whiskerLeftIso U e)
    ⟨comm U⟩).w⟩
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

/-- The braiding of the centre has underlying morphism the half-braiding of its first factor.
Mathlib's {name}`CategoryTheory.Center.braiding_hom_f` states this for the auxiliary definition
{name}`CategoryTheory.Center.braiding`; this form is stated for the braiding {lean}`β_ X Y` of the
braided category {lean}`Center C`, so that {tactic}`simp` applies to it. -/
@[simp]
theorem braiding_hom_f' (X Y : Center C) : (β_ X Y).hom.f = (X.2.β Y.1).hom :=
  braiding_hom_f X Y

/-- The inverse braiding of the centre has underlying morphism the inverse half-braiding of its
first factor. -/
@[simp]
theorem braiding_inv_f' (X Y : Center C) : (β_ X Y).inv.f = (X.2.β Y.1).inv :=
  braiding_inv_f X Y

end Center

end CategoryTheory
