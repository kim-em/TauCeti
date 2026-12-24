/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation actions on internal normal subgroups

Let $`\varphi : H \longrightarrow G` be a normal subgroup object in a cartesian monoidal category.
Mathlib's {name}`CategoryTheory.IsMonHom.Normal` says that conjugation in $`G` factors through
$`\varphi`. Since $`\varphi` is monic, that factor is unique. This file names it as
{forward}`TauCeti.normalConjugation` applied to $`\varphi` and proves the action laws directly at
the level of generalized points.

Thus conjugation by the identity acts trivially, conjugation by a product is the composite of the
two conjugations, and each conjugation preserves the unit, multiplication, and inverse in $`H`.
The pointwise statements avoid choosing an internal-hom object of automorphisms and are exactly
the interface needed to put a semidirect-product group structure on an internal product.

The product of two normal unipotent subgroup schemes is obtained as the
image of multiplication from the semidirect product defined by this action.

## Main declarations

* {forward}`TauCeti.normalConjugation`: the canonical factor of ambient conjugation through a normal
  subgroup object.
* {forward}`TauCeti.normalConjugation_comp`: its defining equation after inclusion in the ambient
  group.
* {forward}`TauCeti.normalConjugation_one_left` and {forward}`TauCeti.normalConjugation_mul_left`:
  the group-action laws.
* {forward}`TauCeti.normalConjugation_one_right`, {forward}`TauCeti.normalConjugation_mul_right`,
  and {forward}`TauCeti.normalConjugation_inv_right`: conjugation acts by group automorphisms.

The packaged internal action, together with its automorphisms of generalized points, is
{name (scope := "TauCeti.CategoryTheory.Monoidal.SemidirectProduct.Normal")}`TauCeti.GrpObj.Action.normalConjugation`
applied to $`φ` and $`\mathrm{id}_G` in
{module -checked}`TauCeti.CategoryTheory.Monoidal.SemidirectProduct.Normal`, which also allows
conjugation along any internal-group homomorphism into $`G`.

## References

* W. C. Waterhouse, _Introduction to Affine Group Schemes_, §§15--16.
* J. S. Milne, _Algebraic Groups_ (2017), §6.a.
-/

public section

open CategoryTheory
open scoped CategoryTheory.MonObj

namespace TauCeti

universe u v

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {G H X : C} [GrpObj G] [GrpObj H]

/-- The canonical conjugation action of a group object on a normal subgroup object.

For $`\varphi : H \longrightarrow G`, the composite
$`G \otimes H \longrightarrow H \longrightarrow G` is the ambient conjugation morphism
$`(g, h) \mapsto g \cdot \varphi(h) \cdot g^{-1}`. Normality supplies a factorization and monicity
of {lean}`φ` makes it unique. -/
noncomputable def normalConjugation (φ : H ⟶ G) [IsMonHom.Normal φ] : G ⊗ H ⟶ H :=
  Classical.choose (IsMonHom.Normal.exists_comp_eq_conj φ)

/-- Including the conjugate of a normal-subgroup element gives its ambient conjugate. This is the
defining equation of {name}`normalConjugation`. -/
@[simp, reassoc]
theorem normalConjugation_comp (φ : H ⟶ G) [IsMonHom.Normal φ] :
    normalConjugation φ ≫ φ = G ◁ φ ≫ GrpObj.conj G :=
  Classical.choose_spec (IsMonHom.Normal.exists_comp_eq_conj φ)

/-- The factorization of ambient conjugation through a normal subgroup object is unique. -/
theorem normalConjugation_unique (φ : H ⟶ G) [IsMonHom.Normal φ] (ψ : G ⊗ H ⟶ H)
    (hψ : ψ ≫ φ = G ◁ φ ≫ GrpObj.conj G) :
    ψ = normalConjugation φ := by
  apply (cancel_mono φ).1
  rw [hψ, normalConjugation_comp]

/-- On generalized points, {name}`normalConjugation` is ambient conjugation after applying the
subgroup inclusion. -/
@[reassoc]
theorem lift_normalConjugation_comp (φ : H ⟶ G) [IsMonHom.Normal φ]
    (g : X ⟶ G) (h : X ⟶ H) :
    lift g h ≫ normalConjugation φ ≫ φ = g * (h ≫ φ) * g⁻¹ := by
  rw [normalConjugation_comp]
  simp

/-- Conjugation by the identity fixes every generalized point of a normal subgroup object. -/
@[simp]
theorem normalConjugation_one_left (φ : H ⟶ G) [IsMonHom.Normal φ] (h : X ⟶ H) :
    lift 1 h ≫ normalConjugation φ = h := by
  apply (cancel_mono φ).1
  simp

/-- Conjugation fixes the identity generalized point of a normal subgroup object. -/
@[simp]
theorem normalConjugation_one_right (φ : H ⟶ G) [IsMonHom.Normal φ] (g : X ⟶ G) :
    lift g 1 ≫ normalConjugation φ = 1 := by
  apply (cancel_mono φ).1
  simp

/-- Conjugation by a product is successive conjugation, with the right factor acting first. -/
@[simp]
theorem normalConjugation_mul_left (φ : H ⟶ G) [IsMonHom.Normal φ]
    (g₁ g₂ : X ⟶ G) (h : X ⟶ H) :
    lift (g₁ * g₂) h ≫ normalConjugation φ =
      lift g₁ (lift g₂ h ≫ normalConjugation φ) ≫ normalConjugation φ := by
  apply (cancel_mono φ).1
  simp only [Category.assoc, lift_normalConjugation_comp]
  group

/-- Conjugation preserves multiplication in a normal subgroup object. -/
@[simp]
theorem normalConjugation_mul_right (φ : H ⟶ G) [IsMonHom.Normal φ]
    (g : X ⟶ G) (h₁ h₂ : X ⟶ H) :
    lift g (h₁ * h₂) ≫ normalConjugation φ =
      (lift g h₁ ≫ normalConjugation φ) * (lift g h₂ ≫ normalConjugation φ) := by
  apply (cancel_mono φ).1
  simp only [Category.assoc, lift_normalConjugation_comp, MonObj.mul_comp]
  group

/-- Conjugation preserves inverses in a normal subgroup object. -/
@[simp]
theorem normalConjugation_inv_right (φ : H ⟶ G) [IsMonHom.Normal φ]
    (g : X ⟶ G) (h : X ⟶ H) :
    lift g h⁻¹ ≫ normalConjugation φ = (lift g h ≫ normalConjugation φ)⁻¹ := by
  apply (cancel_mono φ).1
  simp only [Category.assoc, lift_normalConjugation_comp, GrpObj.inv_comp]
  group

end TauCeti
