/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Basis elements of free presheaves of modules, and the representable case

Let $`R` be a presheaf of rings on a category $`C`. For a presheaf of sets $`F` on $`C`, the free
presheaf of modules {name}`PresheafOfModules.freeObj` of $`F` has, over $`X`, the free module on
$`F(X)`. This file first records that its modules of sections are free, and how its restriction maps
act on basis elements, for any $`F`.

It then specializes to the presheaf of sets $`\operatorname{yoneda}(U)` represented by an object
$`U` of $`C`. The free presheaf of modules on it has, over $`V`, the free module on the morphisms
$`V \longrightarrow U`, and Mathlib's {name}`PresheafOfModules.freeYonedaEquiv` identifies morphisms
out of it with sections over $`U`. The remaining results treat this representable case: restriction
of its basis elements, and the values and composites of the morphisms attached to sections.

## Main declarations

* {forward}`PresheafOfModules.free_freeObj_obj`: the modules of sections of the free presheaf of
  modules on any presheaf of sets are free;
* {forward}`TauCeti.PresheafOfModules.freeObj_map_freeMk`: for the free presheaf of modules on any
  presheaf of sets $`F`, restriction along $`f` sends the basis element indexed by $`x` to the basis
  element indexed by $`F(f)(x)`;
* {forward}`TauCeti.PresheafOfModules.freeObj_yoneda_map_freeMk`: its case
  $`F = \operatorname{yoneda}(U)`, where the basis element indexed by $`g` is sent to the one
  indexed by $`\operatorname{unop}(f) \gg g`;
* {forward}`TauCeti.PresheafOfModules.freeYonedaEquiv_symm_app_freeMk`: the morphism attached to a
  section $`x` sends the basis element indexed by $`g` to the restriction of $`x` along $`g`,
  generalizing Mathlib's {name}`PresheafOfModules.freeYonedaEquiv_symm_app` from the identity to any
  index;
* {forward}`TauCeti.PresheafOfModules.freeYonedaEquiv_symm_comp`: the morphism attached to a section
  composed with $`\varphi` is the morphism attached to the image of the section under $`\varphi`;
* {forward}`TauCeti.PresheafOfModules.freeYoneda`: the free presheaf of modules on the presheaf
  represented by $`U`, over a presheaf of commutative rings, for use with the monoidal structure of
  {name}`PresheafOfModulesOfCommRing`.
-/

public section

open CategoryTheory Opposite

universe w v u

noncomputable section

namespace PresheafOfModules

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ RingCat.{w}}

/-- The modules of sections of a free presheaf of modules are free. -/
instance free_freeObj_obj (F : Cᵒᵖ ⥤ Type w) (X : Cᵒᵖ) :
    Module.Free (R.obj X) ((freeObj (R := R) F).obj X) :=
  -- Mathlib implements the free module `(ModuleCat.free (R.obj X)).obj (F.obj X)` as
  -- `F.obj X →₀ R.obj X`.
  inferInstanceAs (Module.Free (R.obj X) (F.obj X →₀ R.obj X))

end PresheafOfModules

namespace TauCeti.PresheafOfModules

open _root_.PresheafOfModules

section Ring

variable {C : Type u} [Category.{v} C]

/-- The free presheaf of modules on a presheaf of sets {lean}`F` restricts the basis element indexed
by {lean}`x : F.obj X` along $`f : X \longrightarrow Y` to the basis element indexed by
{lean}`F.map f x`.

This is not a simp lemma: {name}`PresheafOfModules.freeObj_map` already unfolds the restriction map
of a free presheaf, so the left-hand side is not in simp normal form. -/
theorem freeObj_map_freeMk {R : Cᵒᵖ ⥤ RingCat.{w}} {F : Cᵒᵖ ⥤ Type w} {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj X) :
    (freeObj (R := R) F).map f (ModuleCat.freeMk x) = ModuleCat.freeMk (F.map f x) := by
  rw [freeObj_map]
  -- `freeDesc` lands in the restriction of scalars of the free module, whose carrier is the free
  -- module's only up to unfolding `restrictScalars`, so `ModuleCat.freeDesc_apply` is applied
  -- with `exact` rather than by `rw`.
  exact (ModuleCat.freeDesc_apply _ _).trans (TypeCat.ofHom_apply _ _)

variable {R : Cᵒᵖ ⥤ RingCat.{v}}

/-- The free presheaf of modules on the presheaf of sets represented by {lean}`U` restricts the
basis element indexed by {lean}`g : X.unop ⟶ U` along $`f : X \longrightarrow Y` to the basis
element indexed by {lean}`f.unop ≫ g`.

This is not a simp lemma, for the same reason as {name}`freeObj_map_freeMk`. -/
theorem freeObj_yoneda_map_freeMk {U : C} {X Y : Cᵒᵖ} (f : X ⟶ Y) (g : X.unop ⟶ U) :
    (freeObj (R := R) (yoneda.obj U)).map f (ModuleCat.freeMk g) =
      ModuleCat.freeMk (f.unop ≫ g) := by
  rw [freeObj_map_freeMk, yoneda_obj_map, TypeCat.ofHom_apply]

variable {P Q : PresheafOfModules.{v} R}

/-- The morphism out of the free presheaf of modules on the presheaf of sets represented by
{lean}`U` corresponding to a section {lean}`x` over {lean}`U` sends the basis element indexed by
$`g : V \longrightarrow U` to the restriction of {lean}`x` along {lean}`g`. -/
@[simp]
theorem freeYonedaEquiv_symm_app_freeMk {U V : C} (x : P.obj (op U)) (g : V ⟶ U) :
    (freeYonedaEquiv.symm x).app (op V) (ModuleCat.freeMk g) = P.map g.op x := by
  -- The basis element indexed by `g` is the restriction along `g` of the one indexed by `𝟙 U`,
  -- so the claim follows from the naturality of `freeYonedaEquiv.symm x` and its value on the
  -- latter, which is `x`.
  have h := naturality_apply (freeYonedaEquiv.symm x) g.op (ModuleCat.freeMk (𝟙 U))
  rw [freeYonedaEquiv_symm_app] at h
  rw [← h]
  congr 1
  exact ((freeObj_yoneda_map_freeMk g.op (𝟙 U)).trans
    (congrArg ModuleCat.freeMk (Category.comp_id g))).symm

/-- Composing the morphism out of the free presheaf on the presheaf represented by {lean}`U`
corresponding to a section {lean}`x` with {lean}`φ` gives the morphism corresponding to the image of
{lean}`x` under {lean}`φ`. -/
theorem freeYonedaEquiv_symm_comp {U : C} (x : P.obj (op U)) (φ : P ⟶ Q) :
    freeYonedaEquiv.symm x ≫ φ = freeYonedaEquiv.symm (φ.app (op U) x) := by
  rw [Equiv.eq_symm_apply, freeYonedaEquiv_comp, Equiv.apply_symm_apply]

end Ring

section CommRing

variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ CommRingCat.{v})

/-- The free presheaf of modules on the presheaf of sets represented by {lean}`U`, over a presheaf
of commutative rings. -/
abbrev freeYoneda (U : C) : PresheafOfModulesOfCommRing.{v} R :=
  freeObj (yoneda.obj U)

end CommRing

end TauCeti.PresheafOfModules

end
