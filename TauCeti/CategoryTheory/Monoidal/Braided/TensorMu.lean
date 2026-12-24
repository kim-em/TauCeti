/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The interchange {name (full := CategoryTheory.MonoidalCategory.tensorμ)}`tensorμ` composed with
morphisms out of tensor products

In a braided monoidal category $`C`, Mathlib's
$`\operatorname{tensor\mu}(X_1, X_2, Y_1, Y_2) : (X_1 \otimes X_2) \otimes (Y_1 \otimes Y_2) \longrightarrow (X_1 \otimes Y_1) \otimes (X_2 \otimes Y_2)`
is the tensorator making the tensor product $`C \times C \to C` a monoidal functor; its naturality,
associativity and unitality are {name}`CategoryTheory.MonoidalCategory.tensorμ_natural_left`,
{name}`CategoryTheory.MonoidalCategory.tensor_left_unitality`,
{name}`CategoryTheory.MonoidalCategory.tensor_associativity`,
{name}`CategoryTheory.MonoidalCategory.associator_monoidal`,
{name}`CategoryTheory.MonoidalCategory.leftUnitor_monoidal` and
{name}`CategoryTheory.MonoidalCategory.rightUnitor_monoidal`. This file restates these identities
followed by arbitrary morphisms $`\varphi_i : t_i \otimes p_i \longrightarrow q_i` out of the
interchanged factors, in the form in which they compare composites of such morphisms. These are the
identities behind the componentwise tensor product of morphisms of the form
$`t \otimes p \longrightarrow q`, as in Quillen's category $`S^{-1}S`.

For a lax braided functor $`F`, the tensorators of $`F` move past
{name (full := CategoryTheory.MonoidalCategory.tensorμ)}`tensorμ` followed by such morphisms
({forward}`TauCeti.whiskerRight_μ_comp_whiskerLeft_μ_comp_μ_comp_map_tensorμ`), extending Mathlib's
{name}`CategoryTheory.MonoidalCategory.tensorμ_comp_μ_tensorHom_μ_comp_μ`.

In a symmetric monoidal category, {name (full := CategoryTheory.MonoidalCategory.tensorμ)}`tensorμ`
also commutes with the braiding ({forward}`TauCeti.tensorμ_comp_braiding`): the tensor product
$`C \times C \to C` is then a braided functor. This generalises Mathlib's
{name}`CategoryTheory.SymmetricCategory.tensorμ_braid_swap`, the case $`X_1 = X_2` and $`Y_1 = Y_2`.
In a category which is only braided this fails.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definition 4.2, p. IV.37.
-/

public section

universe v u v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory BraidedCategory

namespace TauCeti

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Naturality of {name}`tensorμ` in {lean}`t₁` and {lean}`t₂`, followed by morphisms
$`\varphi : s_1 \otimes p \longrightarrow r` and $`\psi : s_2 \otimes q \longrightarrow r'`:
applying $`f_1 \otimes f_2` before interchanging is interchanging and then precomposing {lean}`φ`
and {lean}`ψ` with {lean}`f₁ ▷ p` and {lean}`f₂ ▷ q`. -/
@[reassoc]
theorem whiskerRight_tensorμ_comp_tensorHom {t₁ t₂ s₁ s₂ p q r r' : C} (f₁ : t₁ ⟶ s₁)
    (f₂ : t₂ ⟶ s₂) (φ : s₁ ⊗ p ⟶ r) (ψ : s₂ ⊗ q ⟶ r') :
    (f₁ ⊗ₘ f₂) ▷ (p ⊗ q) ≫ tensorμ s₁ s₂ p q ≫ (φ ⊗ₘ ψ) =
      tensorμ t₁ t₂ p q ≫ ((f₁ ▷ p ≫ φ) ⊗ₘ (f₂ ▷ q ≫ ψ)) := by
  rw [tensorμ_natural_left_assoc, tensorHom_comp_tensorHom]

/-- Left unitality of {name}`tensorμ` followed by morphisms $`f : p \longrightarrow p'` and
$`g : q \longrightarrow q'`: removing the units from $`(𝟙_C \otimes 𝟙_C) \otimes (p \otimes q)` and
applying $`f \otimes g` is interchanging, removing the unit in each factor, and applying
$`f \otimes g`. -/
@[reassoc]
theorem leftUnitor_whiskerRight_comp_leftUnitor_comp_tensorHom {p q p' q' : C} (f : p ⟶ p')
    (g : q ⟶ q') :
    (λ_ (𝟙_ C)).hom ▷ (p ⊗ q) ≫ (λ_ (p ⊗ q)).hom ≫ (f ⊗ₘ g) =
      tensorμ (𝟙_ C) (𝟙_ C) p q ≫ (((λ_ p).hom ≫ f) ⊗ₘ ((λ_ q).hom ≫ g)) := by
  rw [tensor_left_unitality]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, tensorHom_comp_tensorHom]

/-- Associativity of {name}`tensorμ` followed by morphisms
$`\varphi_i : t_i \otimes p_i \longrightarrow q_i` and
$`\psi_i : s_i \otimes q_i \longrightarrow r_i`: interchanging
$`(s_1 \otimes s_2) \otimes (t_1 \otimes t_2)` and then
$`(s_1 \otimes t_1) \otimes (s_2 \otimes t_2)` with $`p_1 \otimes p_2` before applying $`\varphi_i`
and $`\psi_i` in each factor is interchanging $`t_1 \otimes t_2` with $`p_1 \otimes p_2`, applying
$`\varphi_1 \otimes \varphi_2`, and then interchanging $`s_1 \otimes s_2` with $`q_1 \otimes q_2`
and applying $`\psi_1 \otimes \psi_2`. -/
@[reassoc]
theorem tensorμ_whiskerRight_comp_tensorμ_comp_tensorHom {s₁ s₂ t₁ t₂ p₁ p₂ q₁ q₂ r₁ r₂ : C}
    (φ₁ : t₁ ⊗ p₁ ⟶ q₁) (φ₂ : t₂ ⊗ p₂ ⟶ q₂) (ψ₁ : s₁ ⊗ q₁ ⟶ r₁) (ψ₂ : s₂ ⊗ q₂ ⟶ r₂) :
    tensorμ s₁ s₂ t₁ t₂ ▷ (p₁ ⊗ p₂) ≫ tensorμ (s₁ ⊗ t₁) (s₂ ⊗ t₂) p₁ p₂ ≫
        (((α_ s₁ t₁ p₁).hom ≫ s₁ ◁ φ₁ ≫ ψ₁) ⊗ₘ ((α_ s₂ t₂ p₂).hom ≫ s₂ ◁ φ₂ ≫ ψ₂)) =
      (α_ (s₁ ⊗ s₂) (t₁ ⊗ t₂) (p₁ ⊗ p₂)).hom ≫
        (s₁ ⊗ s₂) ◁ (tensorμ t₁ t₂ p₁ p₂ ≫ (φ₁ ⊗ₘ φ₂)) ≫ tensorμ s₁ s₂ q₁ q₂ ≫ (ψ₁ ⊗ₘ ψ₂) := by
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, tensor_associativity_assoc,
    whiskerLeft_comp, Category.assoc, tensorμ_natural_right_assoc]

/-- Compatibility of {name}`tensorμ` with the associators, followed by morphisms
$`\varphi_i : t_i \otimes p_i \longrightarrow q_i`: the two ways of interchanging
$`t_1 \otimes t_2 \otimes t_3` with $`p_1 \otimes p_2 \otimes p_3`, bracketed on the right or on the
left, agree up to the associators. -/
@[reassoc]
theorem associator_whiskerRight_comp_whiskerLeft_associator_comp_tensorμ
    {t₁ t₂ t₃ p₁ p₂ p₃ q₁ q₂ q₃ : C} (φ₁ : t₁ ⊗ p₁ ⟶ q₁) (φ₂ : t₂ ⊗ p₂ ⟶ q₂)
    (φ₃ : t₃ ⊗ p₃ ⟶ q₃) :
    (α_ t₁ t₂ t₃).hom ▷ ((p₁ ⊗ p₂) ⊗ p₃) ≫ (t₁ ⊗ t₂ ⊗ t₃) ◁ (α_ p₁ p₂ p₃).hom ≫
        tensorμ t₁ (t₂ ⊗ t₃) p₁ (p₂ ⊗ p₃) ≫ (φ₁ ⊗ₘ (tensorμ t₂ t₃ p₂ p₃ ≫ (φ₂ ⊗ₘ φ₃))) =
      tensorμ (t₁ ⊗ t₂) t₃ (p₁ ⊗ p₂) p₃ ≫ ((tensorμ t₁ t₂ p₁ p₂ ≫ (φ₁ ⊗ₘ φ₂)) ⊗ₘ φ₃) ≫
        (α_ q₁ q₂ q₃).hom := by
  have h₁ : φ₁ ⊗ₘ (tensorμ t₂ t₃ p₂ p₃ ≫ (φ₂ ⊗ₘ φ₃)) =
      (t₁ ⊗ p₁) ◁ tensorμ t₂ t₃ p₂ p₃ ≫ (φ₁ ⊗ₘ (φ₂ ⊗ₘ φ₃)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : (tensorμ t₁ t₂ p₁ p₂ ≫ (φ₁ ⊗ₘ φ₂)) ⊗ₘ φ₃ =
      tensorμ t₁ t₂ p₁ p₂ ▷ (t₃ ⊗ p₃) ≫ ((φ₁ ⊗ₘ φ₂) ⊗ₘ φ₃) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [← tensorHom_def_assoc, h₁, ← associator_monoidal_assoc, h₂, Category.assoc,
    associator_naturality]

/-- Left unitality of {name}`tensorμ` followed by a morphism
$`\varphi : t \otimes p \longrightarrow q`: removing the units from
$`(𝟙_C \otimes t) \otimes (𝟙_C \otimes p)` and applying {lean}`φ` is interchanging, applying
{lean}`(λ_ (𝟙_ C)).hom ⊗ₘ φ`, and removing the remaining unit. -/
@[reassoc]
theorem leftUnitor_whiskerRight_comp_whiskerLeft_leftUnitor_comp {t p q : C}
    (φ : t ⊗ p ⟶ q) :
    (λ_ t).hom ▷ (𝟙_ C ⊗ p) ≫ t ◁ (λ_ p).hom ≫ φ =
      tensorμ (𝟙_ C) t (𝟙_ C) p ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ φ) ≫ (λ_ q).hom := by
  rw [← tensorHom_def_assoc, leftUnitor_monoidal_assoc, tensorHom_def_assoc,
    leftUnitor_naturality]

/-- Right unitality of {name}`tensorμ` followed by a morphism
$`\varphi : t \otimes p \longrightarrow q`: removing the units from
$`(t \otimes 𝟙_C) \otimes (p \otimes 𝟙_C)` and applying {lean}`φ` is interchanging, applying
{lean}`φ ⊗ₘ (λ_ (𝟙_ C)).hom`, and removing the remaining unit. -/
@[reassoc]
theorem rightUnitor_whiskerRight_comp_whiskerLeft_rightUnitor_comp {t p q : C}
    (φ : t ⊗ p ⟶ q) :
    (ρ_ t).hom ▷ (p ⊗ 𝟙_ C) ≫ t ◁ (ρ_ p).hom ≫ φ =
      tensorμ t (𝟙_ C) p (𝟙_ C) ≫ (φ ⊗ₘ (λ_ (𝟙_ C)).hom) ≫ (ρ_ q).hom := by
  rw [← tensorHom_def_assoc, rightUnitor_monoidal_assoc, tensorHom_def'_assoc,
    rightUnitor_naturality]

end Braided

section LaxBraided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

open Functor.LaxMonoidal in
/-- For a lax braided functor {lean}`F` and morphisms $`\varphi : t \otimes a \longrightarrow a'`
and $`\psi : t' \otimes b \longrightarrow b'`, the tensorators of {lean}`F` move past
{name}`tensorμ` and past $`\varphi \otimes \psi`: Mathlib's
{name}`CategoryTheory.MonoidalCategory.tensorμ_comp_μ_tensorHom_μ_comp_μ`, followed by
{lean}`F.map (φ ⊗ₘ ψ)`. This is the identity, in each factor, behind the naturality of the
tensorator of the functor $`S^{-1}F` induced on Quillen's category $`S^{-1}S`. -/
theorem whiskerRight_μ_comp_whiskerLeft_μ_comp_μ_comp_map_tensorμ (F : C ⥤ D) [F.LaxBraided]
    {t t' a b a' b' : C} (φ : t ⊗ a ⟶ a') (ψ : t' ⊗ b ⟶ b') :
    μ F t t' ▷ (F.obj a ⊗ F.obj b) ≫ F.obj (t ⊗ t') ◁ μ F a b ≫ μ F (t ⊗ t') (a ⊗ b) ≫
        F.map (tensorμ t t' a b) ≫ F.map (φ ⊗ₘ ψ) =
      tensorμ (F.obj t) (F.obj t') (F.obj a) (F.obj b) ≫
        ((μ F t a ≫ F.map φ) ⊗ₘ (μ F t' b ≫ F.map ψ)) ≫ μ F a' b' := by
  rw [← tensorHom_def_assoc, ← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc, ← μ_natural,
    tensorHom_comp_tensorHom_assoc]

end LaxBraided

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category, {name}`tensorμ` commutes with the braiding: interchanging and
then braiding $`X_1 \otimes Y_1` past $`X_2 \otimes Y_2` is braiding {lean}`X₁` past {lean}`X₂` and
{lean}`Y₁` past {lean}`Y₂` and then interchanging. -/
@[reassoc]
theorem tensorμ_comp_braiding (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom =
      ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding Y₁ X₂, tensorHom_def]

/-- In a symmetric monoidal category, {name}`tensorμ` followed by morphisms
$`\varphi_i : t_i \otimes p_i \longrightarrow q_i` commutes with the braiding: braiding {lean}`t₁`
past {lean}`t₂` and {lean}`p₁` past {lean}`p₂`, interchanging, and applying
$`\varphi_2 \otimes \varphi_1` is interchanging, applying $`\varphi_1 \otimes \varphi_2`, and
braiding {lean}`q₁` past {lean}`q₂`. -/
@[reassoc]
theorem braiding_whiskerRight_comp_whiskerLeft_braiding_comp_tensorμ {t₁ t₂ p₁ p₂ q₁ q₂ : C}
    (φ₁ : t₁ ⊗ p₁ ⟶ q₁) (φ₂ : t₂ ⊗ p₂ ⟶ q₂) :
    (β_ t₁ t₂).hom ▷ (p₁ ⊗ p₂) ≫ (t₂ ⊗ t₁) ◁ (β_ p₁ p₂).hom ≫ tensorμ t₂ t₁ p₂ p₁ ≫
        (φ₂ ⊗ₘ φ₁) =
      tensorμ t₁ t₂ p₁ p₂ ≫ (φ₁ ⊗ₘ φ₂) ≫ (β_ q₁ q₂).hom := by
  rw [← tensorHom_def_assoc, ← tensorμ_comp_braiding_assoc, braiding_naturality]

end Symmetric

end TauCeti
