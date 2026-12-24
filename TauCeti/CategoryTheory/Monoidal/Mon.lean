/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import TauCeti.CategoryTheory.Monoidal.Functor
import scripts.DocRoles

set_option doc.verso true

/-!
# Monoid objects

This file provides general-purpose facts about monoid objects, their monomorphisms, and their
commutativity.

## Main declarations

* {forward}`CategoryTheory.Mon.mono_of_mono_hom`: monicity of an underlying morphism implies
  monicity of the morphism of monoid objects.
* {forward}`CategoryTheory.Mon.mono_of_mono_left`: the corresponding reflection for monoid objects
  in a slice category.
* {forward}`TauCeti.isCommMonObj_of_grp_iso`: commutativity of a group object is preserved by
  isomorphism.
* {forward}`TauCeti.isCommMonObj_of_mono`: a monoid subobject of a commutative monoid object is
  commutative.
* {forward}`CategoryTheory.Functor.isCommMonObj_obj_iff_map_braiding_comp_mul_eq`: along a braided
  monoidal functor $`F`, the monoid object $`F(M)` is commutative exactly when $`F` identifies the
  multiplication of $`M` with its composite with the braiding.
* {forward}`TauCeti.monObj_eq_of_mono`: a monomorphism admits at most one compatible monoid
  structure.
* {forward}`TauCeti.commMon_eqToHom_hom_hom`: the underlying morphism of an
  {name}`CategoryTheory.eqToHom` between commutative monoid objects is an
  {name}`CategoryTheory.eqToHom`.
* {forward}`CategoryTheory.MonObj.isMonHom_one`: the unit of a monoid object is a monoid
  homomorphism from the trivial monoid on the tensor unit.
* {forward}`CategoryTheory.MonObj.isMonHom_mul`: the multiplication of a commutative monoid object
  is a monoid homomorphism.
* {forward}`CategoryTheory.MonObj.tensorHom_whisker_one_comp_mul`: a monoid homomorphism out of
  $`M \otimes N` is the product of its restrictions along $`m \mapsto m \otimes 1` and
  $`n \mapsto 1 \otimes n`.
* {forward}`CategoryTheory.MonObj.braiding_inv_whiskerRight_mul`: in a commutative monoid object, a
  scalar $`f(a)` may multiply on either side.
* {forward}`CategoryTheory.Adjunction.isMonHom_homEquiv_iff`: along a monoidal adjunction
  $`F \dashv G`, the transpose $`M \longrightarrow G N` of a morphism $`F M \longrightarrow N` is a
  monoid homomorphism exactly when the morphism is compatible with the unit and multiplication of
  $`M` transported by the oplax structure of $`F`. This holds without the oplax structure of $`F`
  being invertible.
-/

public section

open CategoryTheory
open scoped CategoryTheory.MonObj

namespace CategoryTheory.Mon

universe u v

/-- A morphism of monoid objects is monic if its underlying morphism is monic. -/
instance (priority := 900) mono_of_mono_hom {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {M N : Mon C} (f : M ⟶ N) [hf : Mono f.hom] : Mono f :=
  -- The forgetful functor maps `f` to `f.hom` by definition.
  (Mon.forget C).mono_of_mono_map hf

/-- A morphism of monoid objects over a base is monic if its underlying morphism is monic. -/
instance (priority := 900) mono_of_mono_left {C : Type u} [Category.{v} C] {X : C}
    [MonoidalCategory (Over X)] {M N : Mon (Over X)} (f : M ⟶ N)
    [Mono f.hom.left] : Mono f := by
  have := Over.mono_of_mono_left f.hom
  exact mono_of_mono_hom f

end CategoryTheory.Mon

namespace TauCeti

universe u v

/-- A monomorphism into a monoid object admits at most one compatible monoid structure. -/
theorem monObj_eq_of_mono
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {H G : C} [MonObj G] (i : H ⟶ G) [Mono i] (a b : MonObj H)
    (ha : @IsMonHom _ _ _ H G a inferInstance i)
    (hb : @IsMonHom _ _ _ H G b inferInstance i) : a = b := by
  apply MonObj.ext
  apply (cancel_mono i).1
  exact ha.mul_hom.trans hb.mul_hom.symm

/-- Commutativity of a group object is preserved under isomorphism. -/
theorem isCommMonObj_of_grp_iso
    {C : Type u} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
    {G H : Grp C} (e : G ≅ H) (hG : IsCommMonObj G.X) : IsCommMonObj H.X := by
  let _ := hG
  constructor
  apply (cancel_mono e.inv.hom.hom).1
  simp only [Category.assoc, IsMonHom.mul_hom]
  rw [← Category.assoc, ← BraidedCategory.braiding_naturality]
  simp only [Category.assoc, IsCommMonObj.mul_comm]

/-- A subobject of a commutative monoid object is commutative whenever its inclusion is a
homomorphism. -/
theorem isCommMonObj_of_mono
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {A B : C} [MonObj A] [MonObj B] [IsCommMonObj B]
    (i : A ⟶ B) [Mono i] [IsMonHom i] : IsCommMonObj A where
  mul_comm := by
    apply (cancel_mono i).1
    simp [IsMonHom.mul_hom, ← BraidedCategory.braiding_naturality_assoc]

/-- The morphism of underlying objects of an {name}`eqToHom` between commutative monoid objects is
an {name}`eqToHom`. -/
theorem commMon_eqToHom_hom_hom
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {A B : CommMon C} (h : A = B) (h' : A.X = B.X) :
    (eqToHom h).hom.hom = eqToHom h' := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, CommMon.id_hom]

end TauCeti

namespace CategoryTheory.Functor

open MonoidalCategory
open scoped Obj

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- Along a braided monoidal functor {lean}`F`, the image {lean}`F.obj M` of a monoid object is
commutative exactly when {lean}`F` does not distinguish the multiplication of {lean}`M` from its
composite with the braiding. So a family of braided monoidal functors which is jointly faithful
detects commutativity. -/
theorem isCommMonObj_obj_iff_map_braiding_comp_mul_eq (F : C ⥤ D) [F.Braided] (M : C)
    [MonObj M] :
    IsCommMonObj (F.obj M) ↔ F.map ((β_ M M).hom ≫ μ[M]) = F.map μ[M] := by
  -- The multiplication of `F.obj M` is `μ_F ≫ F.map μ[M]`, and `F` carries the braiding of `M`
  -- to that of `F.obj M` through the comparison `μ_F`, which is invertible.
  rw [← cancel_epi (LaxMonoidal.μ F M M), F.map_comp, LaxBraided.braided_assoc,
    ← Functor.obj.μ_def]
  exact ⟨fun h ↦ h.mul_comm, fun h ↦ ⟨h⟩⟩

end CategoryTheory.Functor

namespace CategoryTheory.MonObj

open MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (M : C) [MonObj M]

/-- The unit $`𝟙_C \longrightarrow M` of a monoid object is a monoid homomorphism, for the trivial
monoid structure on the tensor unit. -/
instance isMonHom_one : IsMonHom η[M] where
  mul_hom := by
    rw [MonObj.mul_def, tensorHom_def', Category.assoc, one_mul, leftUnitor_naturality]

/-- The multiplication $`M \otimes M \longrightarrow M` of a commutative monoid object is a monoid
homomorphism. -/
instance isMonHom_mul [BraidedCategory C] [IsCommMonObj M] : IsMonHom μ[M] where
  one_hom := by
    have h := IsMonHom.mul_hom η[M]
    simp only [MonObj.mul_def] at h
    rw [tensorObj.one_def, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  mul_hom := by
    rw [tensorObj.mul_def, Category.assoc, mul_mul_mul_comm]

section TensorHom

variable {M N T : C} [MonObj T]

/-- Multiplying $`f(m)` by $`g(1)` gives $`f(m)`, for a monoid homomorphism {lean}`g`. -/
@[reassoc]
theorem whiskerLeft_one_tensorHom_mul [MonObj N] (f : M ⟶ T) (g : N ⟶ T) [IsMonHom g] :
    M ◁ η[N] ≫ (f ⊗ₘ g) ≫ μ[T] = (ρ_ M).hom ≫ f := by
  simp only [tensorHom_def', Category.assoc, ← whiskerLeft_comp_assoc, IsMonHom.one_hom]
  rw [whisker_exchange_assoc]
  simp

/-- Multiplying $`f(1)` by $`g(n)` gives $`g(n)`, for a monoid homomorphism {lean}`f`. -/
@[reassoc]
theorem whiskerRight_one_tensorHom_mul [MonObj M] (f : M ⟶ T) (g : N ⟶ T) [IsMonHom f] :
    η[M] ▷ N ≫ (f ⊗ₘ g) ≫ μ[T] = (λ_ N).hom ≫ g := by
  simp only [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, IsMonHom.one_hom]
  rw [← whisker_exchange_assoc]
  simp

/-- In $`M \otimes N`, the product of $`m \otimes 1` and $`1 \otimes n` is $`m \otimes n`. -/
@[reassoc]
theorem whiskerLeft_one_tensorHom_whiskerRight_one_mul [BraidedCategory C] [MonObj M]
    [MonObj N] : (M ◁ η[N] ⊗ₘ η[M] ▷ N) ≫ μ[M ⊗ N] = (ρ_ M).hom ⊗ₘ (λ_ N).hom := by
  rw [tensorObj.mul_def, ← id_tensorHom, ← tensorHom_id, tensorμ_natural_assoc]
  simp only [tensorHom_comp_tensorHom, id_tensorHom, tensorHom_id, mul_one, one_mul, tensorμ,
    braiding_tensorUnit_left]
  monoidal

/-- A monoid homomorphism {lean}`h` out of $`M \otimes N` is the product of
$`m \mapsto h (m \otimes 1)` and $`n \mapsto h (1 \otimes n)`. -/
theorem tensorHom_whisker_one_comp_mul [BraidedCategory C] [MonObj M] [MonObj N]
    (h : M ⊗ N ⟶ T) [IsMonHom h] :
    ((((ρ_ M).inv ≫ M ◁ η[N]) ≫ h) ⊗ₘ (((λ_ N).inv ≫ η[M] ▷ N) ≫ h)) ≫ μ[T] = h := by
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
    ← IsMonHom.mul_hom, whiskerLeft_one_tensorHom_whiskerRight_one_mul_assoc]
  simp

/-- Multiplying by $`f(a)` on the left or on the right agrees in a commutative monoid object. -/
theorem braiding_inv_whiskerRight_mul [BraidedCategory C] {A B : C} [MonObj B] [IsCommMonObj B]
    (f : A ⟶ B) : (β_ A B).inv ≫ f ▷ B ≫ μ = B ◁ f ≫ μ := by
  rw [← BraidedCategory.braiding_inv_naturality_right_assoc, IsCommMonObj.mul_comm']

end TensorHom

end CategoryTheory.MonObj

namespace CategoryTheory.Adjunction

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Obj

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.OplaxMonoidal] [G.LaxMonoidal]
  [adj.IsMonoidal]

/-- Along a monoidal adjunction {lean}`F ⊣ G`, the transpose $`M \longrightarrow G N` of a morphism
$`\varphi : F M \longrightarrow N` is a monoid homomorphism, for the monoid structure on
{lean}`G.obj N` induced by the lax monoidal functor {lean}`G`, exactly when {lean}`φ` carries the
image under {lean}`F` of the unit and the multiplication of {lean}`M` to the unit and the
multiplication of {lean}`N`, through the oplax comparisons of {lean}`F`. -/
theorem isMonHom_homEquiv_iff {M : C} {N : D} [MonObj M] [MonObj N] (φ : F.obj M ⟶ N) :
    IsMonHom (adj.homEquiv _ _ φ) ↔
      F.map η[M] ≫ φ = Functor.OplaxMonoidal.η F ≫ η[N] ∧
        F.map μ[M] ≫ φ = δ F M M ≫ (φ ⊗ₘ φ) ≫ μ[N] := by
  rw [← (adj.homEquiv _ _).injective.eq_iff, ← (adj.homEquiv _ _).injective.eq_iff,
    homEquiv_η_comp, homEquiv_δ_comp_tensorHom_comp, homEquiv_naturality_left,
    homEquiv_naturality_left]
  exact ⟨fun h ↦ ⟨h.one_hom, h.mul_hom⟩, fun h ↦ ⟨h.1, h.2⟩⟩

end CategoryTheory.Adjunction
