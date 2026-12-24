/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import scripts.DocRoles

set_option doc.verso true

/-!
# Units of the endomorphism monoid of a functor

A unit $`z` of the monoid $`\operatorname{End} F` of natural endomorphisms of a functor
$`F \colon C \to D` acts on every object $`X` by an isomorphism: its component $`z_X` has
inverse $`(z^{-1})_X`. For
$`F = \mathbf{1}_C` these are the units of the centre $`\operatorname{CatCenter}(C)`. Evaluation at
$`X` is a group homomorphism from $`(\operatorname{End} F)^\times` to $`\operatorname{Aut}(F(X))`
({forward}`CategoryTheory.NatTrans.unitsEndEval`).

The action {name (full := CategoryTheory.Functor.mapAut)}`Functor.mapAut` of a composite functor on
automorphisms is the composite of the actions ({forward}`CategoryTheory.Functor.comp_mapAut`). The
monoid homomorphism {name (full := CategoryTheory.Functor.mapEnd)}`Functor.mapEnd` at $`X` is the
functor's action on $`X \longrightarrow X` read through
{name (full := CategoryTheory.End.homEquiv)}`End.homEquiv`
({forward}`CategoryTheory.Functor.coe_mapEnd_eq_comp`), so it is injective, surjective or bijective
exactly when the functor is so on $`X \longrightarrow X`
({forward}`CategoryTheory.Functor.mapEnd_injective_iff`,
{forward}`CategoryTheory.Functor.mapEnd_surjective_iff`,
{forward}`CategoryTheory.Functor.mapEnd_bijective_iff`).

An object with more than one endomorphism is nonzero
({forward}`TauCeti.not_isZero_of_nontrivial_end`), and conversely a nonzero object in a category
with zero morphisms has more than one endomorphism
({forward}`TauCeti.nontrivial_end_of_not_isZero`). A zero object has a single endomorphism
({forward}`CategoryTheory.Limits.IsZero.subsingleton_end`).

An action of $`G \times G \times G` on an object $`Y` contracts along two maps
$`X \longrightarrow Y \longrightarrow X` that absorb the diagonal pairs: the triple $`(a, b, c)`
acts on $`X` as $`a \cdot b^{-1} \cdot c`
({forward}`TauCeti.comp_asHom_comp_eq_asHom_mul_inv_mul_of_diagonal`).
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.NatTrans

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}

/-- The component of $`z^{-1}` at {lean}`X` is a left inverse of that of {lean}`z`. -/
@[reassoc (attr := simp)]
lemma inv_app_comp_app (z : (End F)ˣ) (X : C) :
    z⁻¹.val.asHom.app X ≫ z.val.asHom.app X = 𝟙 (F.obj X) := by
  rw [← NatTrans.comp_app, ← End.mul_asHom, z.mul_inv, End.one_asHom, NatTrans.id_app]

/-- The component of $`z^{-1}` at {lean}`X` is a right inverse of that of {lean}`z`. -/
@[reassoc (attr := simp)]
lemma app_comp_inv_app (z : (End F)ˣ) (X : C) :
    z.val.asHom.app X ≫ z⁻¹.val.asHom.app X = 𝟙 (F.obj X) := by
  rw [← NatTrans.comp_app, ← End.mul_asHom, z.inv_mul, End.one_asHom, NatTrans.id_app]

/-- The component of a unit of {lean}`End F` at every object is an isomorphism. -/
instance isIso_app (z : (End F)ˣ) (X : C) : IsIso (z.val.asHom.app X) :=
  ⟨⟨_, app_comp_inv_app z X, inv_app_comp_app z X⟩⟩

/-- The component of the inverse of a unit of {lean}`End F` is the inverse of its component. -/
lemma inv_val_app (z : (End F)ˣ) (X : C) : z⁻¹.val.asHom.app X = inv (z.val.asHom.app X) :=
  (IsIso.inv_eq_of_hom_inv_id (app_comp_inv_app z X)).symm

variable (F) in
/-- *Evaluation of a unit of {lean}`End F` at {lean}`X`*, as a group homomorphism
{lean}`(End F)ˣ →* Aut (F.obj X)`: Mathlib's {name}`Aut.unitsEndEquivAut` at {lean}`F`, followed by
the component at {lean}`X` of a natural automorphism. -/
def unitsEndEval (X : C) : (End F)ˣ →* Aut (F.obj X) :=
  (((evaluation C D).obj X).mapAut F).comp (Aut.unitsEndEquivAut F).toMonoidHom

/-- The automorphism of {lean}`F.obj X` given by a unit {lean}`z` of {lean}`End F` is the component
of {lean}`z`. -/
@[simp]
lemma unitsEndEval_asIso_hom (X : C) (z : (End F)ˣ) :
    (unitsEndEval F X z).asIso.hom = z.val.asHom.app X :=
  (rfl)

/-- The inverse of the automorphism given by {lean}`z` is the component of $`z^{-1}`. -/
@[simp]
lemma unitsEndEval_asIso_inv (X : C) (z : (End F)ˣ) :
    (unitsEndEval F X z).asIso.inv = z⁻¹.val.asHom.app X :=
  (rfl)

end CategoryTheory.NatTrans

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type*} [Category* E]

/-- The action of a composite functor on automorphisms is the composite of the actions. -/
theorem comp_mapAut (G : C ⥤ D) (H : D ⥤ E) (y : C) (b : Aut y) :
    (G ⋙ H).mapAut y b = H.mapAut (G.obj y) (G.mapAut y b) :=
  Aut.ext (Iso.ext (by simp))

/-- The induced monoid homomorphism on {lean}`End X` is the functor's action on
$`X \longrightarrow X`, read through the bijection {name}`End.homEquiv` on both sides. -/
theorem coe_mapEnd_eq_comp (F : C ⥤ D) (X : C) :
    ⇑(F.mapEnd X) = End.homEquiv.symm ∘ (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) ∘
      End.homEquiv :=
  rfl

/-- The induced monoid homomorphism on {lean}`End X` is injective exactly when the functor is
injective on the endomorphisms of {lean}`X`, as it is for a faithful functor. -/
@[simp]
theorem mapEnd_injective_iff (F : C ⥤ D) (X : C) :
    Function.Injective (F.mapEnd X) ↔
      Function.Injective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) := by
  rw [coe_mapEnd_eq_comp]
  exact (End.homEquiv.symm.comp_injective _).trans (End.homEquiv.injective_comp F.map)

/-- The induced monoid homomorphism on {lean}`End X` is surjective exactly when the functor is
surjective on the endomorphisms of {lean}`X`, as it is for a full functor. -/
@[simp]
theorem mapEnd_surjective_iff (F : C ⥤ D) (X : C) :
    Function.Surjective (F.mapEnd X) ↔
      Function.Surjective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) := by
  rw [coe_mapEnd_eq_comp]
  exact (End.homEquiv.symm.comp_surjective _).trans (End.homEquiv.surjective_comp F.map)

/-- The induced monoid homomorphism on {lean}`End X` is bijective exactly when the functor is
bijective on the endomorphisms of {lean}`X`. -/
@[simp]
theorem mapEnd_bijective_iff (F : C ⥤ D) (X : C) :
    Function.Bijective (F.mapEnd X) ↔
      Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) :=
  and_congr (F.mapEnd_injective_iff X) (F.mapEnd_surjective_iff X)

/-- The fully faithful automorphism equivalence acts by the functor on automorphisms. -/
@[simp]
theorem FullyFaithful.autMulEquivOfFullyFaithful_apply {G : C ⥤ D} (hG : G.FullyFaithful)
    (x : C) (a : Aut x) : hG.autMulEquivOfFullyFaithful x a = G.mapAut x a :=
  (rfl)

end CategoryTheory.Functor

/-- A zero object has only one endomorphism. -/
theorem CategoryTheory.Limits.IsZero.subsingleton_end {C : Type*} [Category* C] {X : C}
    (hX : IsZero X) : Subsingleton (End X) :=
  ⟨fun f g ↦ End.ext (hX.eq_of_src f.asHom g.asHom)⟩

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

/-- An object with more than one endomorphism is nonzero. -/
theorem not_isZero_of_nontrivial_end {C : Type*} [Category* C] {X : C} [Nontrivial (End X)] :
    ¬ IsZero X :=
  fun hX ↦ not_subsingleton (End X) hX.subsingleton_end

/-- In a category with zero morphisms, a nonzero object has more than one endomorphism. -/
theorem nontrivial_end_of_not_isZero {C : Type*} [Category* C] [HasZeroMorphisms C] {X : C}
    (hX : ¬ IsZero X) : Nontrivial (End X) :=
  have : Nontrivial (X ⟶ X) := nontrivial_of_ne (𝟙 X) 0 (mt (IsZero.iff_id_eq_zero X).mpr hX)
  End.homEquiv.nontrivial

/-- *Contraction of three legs.* Let {lean}`σ` be an action of $`G \times G \times G` on {lean}`Y`
and {lean}`ρ` an action of {lean}`G` on {lean}`X`. Let $`i : X \longrightarrow Y` satisfy
$`i \gg \sigma (b, b, c) = \rho c \gg i`, so the diagonal pair $`(b, b)` acts trivially on
{lean}`i`. Let $`p : Y \longrightarrow X` satisfy $`\sigma (a, 1, 1) \gg p = p \gg \rho a`. If
$`i \gg p` is the identity, then $`(a, b, c)` contracts to $`a \cdot b^{-1} \cdot c`. For example,
{lean}`i` inserts a coevaluation and {lean}`p` contracts with an evaluation. -/
theorem comp_asHom_comp_eq_asHom_mul_inv_mul_of_diagonal {C : Type*} [Category* C]
    {G : Type*} [Group G] {X Y : C} {ρ : G →* End X}
    {σ : G × G × G →* End Y} {i : X ⟶ Y} {p : Y ⟶ X}
    (hi : ∀ b c, i ≫ (σ (b, b, c)).asHom = (ρ c).asHom ≫ i)
    (hp : ∀ a, (σ (a, 1, 1)).asHom ≫ p = p ≫ (ρ a).asHom) (h : i ≫ p = 𝟙 X) (a b c : G) :
    i ≫ (σ (a, b, c)).asHom ≫ p = (ρ (a * b⁻¹ * c)).asHom := by
  have hσ : (σ (a, b, c)).asHom = (σ (b, b, c)).asHom ≫ (σ (a * b⁻¹, 1, 1)).asHom := by
    rw [← End.mul_asHom, ← map_mul]
    simp
  have hρ : (ρ (a * b⁻¹ * c)).asHom = (ρ c).asHom ≫ (ρ (a * b⁻¹)).asHom := by
    rw [map_mul, End.mul_asHom]
  simp only [hσ, hρ, Category.assoc, hp, reassoc_of% (hi b c), reassoc_of% h]

end TauCeti
