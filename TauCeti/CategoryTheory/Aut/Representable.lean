/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Yoneda
import TauCeti.CategoryTheory.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# Automorphisms of a represented presheaf

Let a presheaf $`F : C^{\mathrm{op}} \longrightarrow \operatorname{Type}_w` be represented by an
object $`Y`, through natural bijections
$`\operatorname{homEquiv} : (X \longrightarrow Y) \simeq F(X)`. By the Yoneda lemma, automorphisms
of $`F` are the same as automorphisms of $`Y`: an automorphism $`\sigma` of $`F` corresponds to the
unique automorphism $`s` of $`Y` with
$`\operatorname{homEquiv}(f \gg s) = \sigma(\operatorname{homEquiv}(f))` for every
$`f : X \longrightarrow Y`. This file records the correspondence as an isomorphism of groups
$`\operatorname{Aut}(F) \simeq_{*} \operatorname{Aut}(Y)`
({forward}`CategoryTheory.Functor.RepresentableBy.autMulEquiv`). Composing with it turns an action
of a group on a represented presheaf into an action on the representing object.

The presheaf may take values in any universe $`w`, unrelated to the universe $`v` of morphisms of
$`C`. This is the generality of moduli problems, which take values in a larger universe than the
morphisms of their category of test objects. Mathlib identifies a representation with an isomorphism
to the Yoneda functor only when $`F` takes values in {forward_lean}`Type v`
({name}`CategoryTheory.Functor.RepresentableBy.toIso`), or with an isomorphism to the lifted Yoneda
functor when $`F` takes values in {forward_lean}`Type (max w v)`
({name}`CategoryTheory.Functor.RepresentableBy.equivUliftYonedaIso`), where the universe $`w` cannot
be inferred from $`F` and has to be given explicitly. The correspondence here needs neither: the
automorphism of $`Y` attached to $`\sigma` compares the representation of $`F` by $`Y` with its
transport along $`\sigma`, by uniqueness of representing objects
({name}`CategoryTheory.Functor.RepresentableBy.uniqueUpToIso`).

## Main definitions

* {forward}`CategoryTheory.Functor.RepresentableBy.autMulEquiv`: automorphisms of a represented
  presheaf are automorphisms of the representing object.

## Main results

* {forward}`CategoryTheory.Functor.RepresentableBy.homEquiv_comp_autMulEquiv_hom`: the automorphism
  of $`Y` attached to $`\sigma` acts on $`\operatorname{homEquiv}(f)` as $`\sigma`.
* {forward}`CategoryTheory.Functor.RepresentableBy.homEquiv_autMulEquiv_hom`: the automorphism of
  $`Y` attached to $`\sigma` classifies $`\sigma(\operatorname{homEquiv}(𝟙 Y))`.
* {forward}`CategoryTheory.Functor.RepresentableBy.autMulEquiv_symm_hom_app`: conversely, the
  automorphism of $`F` attached to an automorphism $`s` of $`Y` is postcomposition with $`s`.
-/

public section

namespace CategoryTheory.Functor.RepresentableBy

open Opposite

universe w v u

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} {Y : C} (R : F.RepresentableBy Y)

/-- The automorphism of the presheaf {lean}`F` given by postcomposition with an automorphism
{lean}`s` of the representing object: it sends $`\operatorname{homEquiv}(f)` to
$`\operatorname{homEquiv}(f \gg s)`. -/
private def postcompIso (s : Aut Y) : F ≅ F :=
  NatIso.ofComponents
    (fun X ↦ Equiv.toIso ((R.homEquiv.symm.trans s.asIso.homToEquiv).trans R.homEquiv))
    (fun f ↦ by
      ext x
      simpa using R.homEquiv_homEquiv_symm_comp_naturality R s.asIso.hom f.unop x)

/-- {lean}`R.postcompIso s` sends $`x = \operatorname{homEquiv}(f)` to
$`\operatorname{homEquiv}(f \gg s)`.
-/
private theorem postcompIso_hom_app (s : Aut Y) {X : C} (x : F.obj (op X)) :
    (R.postcompIso s).hom.app (op X) x = R.homEquiv (R.homEquiv.symm x ≫ s.asIso.hom) := by
  simp [postcompIso]

/-- The automorphism of {lean}`Y` attached to an automorphism {lean}`σ` of {lean}`F`: by uniqueness
of representing objects, it compares the representation {lean}`R` with its transport along
{lean}`σ`. -/
private def toAutObj (σ : Aut F) : Aut Y :=
  .of ((R.ofIso σ.asIso).uniqueUpToIso R)

private theorem homEquiv_toAutObj_hom (σ : Aut F) :
    R.homEquiv (R.toAutObj σ).asIso.hom = σ.asIso.hom.app (op Y) (R.homEquiv (𝟙 Y)) := by
  simpa only [toAutObj, ofIso_homEquiv_apply] using (R.ofIso σ.asIso).homEquiv_uniqueUpToIso_hom R

private theorem homEquiv_comp_toAutObj_hom (σ : Aut F) {X : C} (f : X ⟶ Y) :
    R.homEquiv (f ≫ (R.toAutObj σ).asIso.hom) = σ.asIso.hom.app (op X) (R.homEquiv f) := by
  rw [homEquiv_comp, homEquiv_toAutObj_hom, ← NatTrans.naturality_apply, ← homEquiv_comp,
    Category.comp_id]

/-- *Automorphisms of a represented presheaf are automorphisms of the representing object.* If
{lean}`F` is represented by {lean}`Y`, an automorphism $`\sigma` of {lean}`F` corresponds to the
automorphism $`s` of {lean}`Y` with
$`\operatorname{homEquiv}(f \gg s) = \sigma(\operatorname{homEquiv}(f))` for every
$`f : X \longrightarrow Y` ({forward}`homEquiv_comp_autMulEquiv_hom`); an automorphism $`s` of
{lean}`Y` corresponds to postcomposition with $`s` ({forward}`autMulEquiv_symm_hom_app`). -/
def autMulEquiv : Aut F ≃* Aut Y where
  toFun := R.toAutObj
  invFun s := .of (R.postcompIso s)
  left_inv σ := by
    ext ⟨X⟩ x
    obtain ⟨f, rfl⟩ := R.homEquiv.surjective x
    simp [postcompIso_hom_app, homEquiv_comp_toAutObj_hom]
  right_inv s := by
    ext
    refine R.homEquiv.injective ?_
    simp [homEquiv_toAutObj_hom, postcompIso_hom_app]
  map_mul' σ τ := by
    ext
    refine R.homEquiv.injective ?_
    simp [homEquiv_comp_toAutObj_hom, homEquiv_toAutObj_hom]

/-- The automorphism of {lean}`Y` attached to an automorphism {lean}`σ` of {lean}`F` acts on
$`\operatorname{homEquiv}(f)` as {lean}`σ`. -/
@[simp]
theorem homEquiv_comp_autMulEquiv_hom (σ : Aut F) {X : C} (f : X ⟶ Y) :
    R.homEquiv (f ≫ (R.autMulEquiv σ).asIso.hom) = σ.asIso.hom.app (op X) (R.homEquiv f) :=
  R.homEquiv_comp_toAutObj_hom σ f

/-- The inverse of the automorphism of {lean}`Y` attached to an automorphism {lean}`σ` of {lean}`F`
acts on $`\operatorname{homEquiv}(f)` as the inverse of {lean}`σ`. -/
@[simp]
theorem homEquiv_comp_autMulEquiv_inv (σ : Aut F) {X : C} (f : X ⟶ Y) :
    R.homEquiv (f ≫ (R.autMulEquiv σ).asIso.inv) = σ.asIso.inv.app (op X) (R.homEquiv f) := by
  -- the automorphism of `Y` attached to `σ⁻¹` is the inverse of the one attached to `σ`
  simpa only [_root_.map_inv, Aut.inv_asIso, Iso.symm_hom] using
    R.homEquiv_comp_autMulEquiv_hom σ⁻¹ f

/-- The automorphism of {lean}`Y` attached to an automorphism {lean}`σ` of {lean}`F` classifies the
image under {lean}`σ` of the universal element {lean}`R.homEquiv (𝟙 Y)`. -/
@[simp]
theorem homEquiv_autMulEquiv_hom (σ : Aut F) :
    R.homEquiv (R.autMulEquiv σ).asIso.hom = σ.asIso.hom.app (op Y) (R.homEquiv (𝟙 Y)) := by
  rw [← R.homEquiv_comp_autMulEquiv_hom, Category.id_comp]

/-- The inverse of the automorphism of {lean}`Y` attached to an automorphism {lean}`σ` of {lean}`F`
classifies the image under $`\sigma^{-1}` of the universal element {lean}`R.homEquiv (𝟙 Y)`. -/
@[simp]
theorem homEquiv_autMulEquiv_inv (σ : Aut F) :
    R.homEquiv (R.autMulEquiv σ).asIso.inv = σ.asIso.inv.app (op Y) (R.homEquiv (𝟙 Y)) := by
  rw [← R.homEquiv_comp_autMulEquiv_inv, Category.id_comp]

/-- The automorphism of {lean}`F` attached to an automorphism {lean}`s` of {lean}`Y` is
postcomposition with {lean}`s`. -/
@[simp]
theorem autMulEquiv_symm_hom_app (s : Aut Y) {X : C} (x : F.obj (op X)) :
    (R.autMulEquiv.symm s).asIso.hom.app (op X) x = R.homEquiv (R.homEquiv.symm x ≫ s.asIso.hom) :=
  R.postcompIso_hom_app s x

end CategoryTheory.Functor.RepresentableBy
