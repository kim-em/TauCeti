/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Linear.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Ext}` in degree zero, as modules

In a $`k`-linear abelian category $`C`, Mathlib's $`\operatorname{Ext}(X, Y, 0)` is
$`\operatorname{Hom}(X, Y)`, $`k`-linearly ({name}`CategoryTheory.Abelian.Ext.linearEquiv₀`). This
file packages that identification as an isomorphism in {name}`ModuleCat` over $`k` and records that
it is natural in both variables, for the functor {name}`CategoryTheory.Abelian.linearExtFunctor`
in degree $`0` (a functor $`C^{\mathrm{op}} \to (C \to \operatorname{ModuleCat}(k))`) on one side
and the linear Yoneda functors on the other. Mathlib's local cohomology
({name (scope := "Mathlib.Algebra.Homology.LocalCohomology")}`localCohomology`) is the colimit of a
diagram of these functors.

## Main declarations

* {forward}`CategoryTheory.extZeroIso`: the isomorphism
  $`\operatorname{Ext}^0(X, Y) \cong \operatorname{Hom}(X, Y)` of $`k`-modules, sending a class to
  the morphism it represents ({forward}`CategoryTheory.extZeroIso_hom_apply`), with inverse
  {name}`CategoryTheory.Abelian.Ext.mk₀` ({forward}`CategoryTheory.extZeroIso_inv_apply`).
* {forward}`CategoryTheory.extZeroIso_hom_naturality_left` and
  {forward}`CategoryTheory.extZeroIso_hom_naturality_right`: it is natural in both variables.
-/

public section

universe v u t

open CategoryTheory Limits Opposite Abelian

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]

section Ring

variable {k : Type t} [Ring k] [Linear k C]

/-- The isomorphism $`\operatorname{Ext}^0(X, Y) \cong \operatorname{Hom}(X, Y)` of
{lean}`k`-modules: Mathlib's {name}`Ext.linearEquiv₀`, as an isomorphism in {lean}`ModuleCat k`. -/
noncomputable def extZeroIso (X Y : C) :
    ModuleCat.of k (Ext.{v} X Y 0) ≅ ModuleCat.of k (X ⟶ Y) :=
  (Ext.linearEquiv₀ (R := k)).toModuleIso

/-- $`\operatorname{Ext}^0(X, Y) \cong \operatorname{Hom}(X, Y)` sends a class to the morphism it
represents. -/
@[simp]
theorem extZeroIso_hom_apply {X Y : C} (x : Ext.{v} X Y 0) :
    (extZeroIso (k := k) X Y).hom x = Ext.addEquiv₀ x :=
  (rfl)

/-- The inverse of $`\operatorname{Ext}^0(X, Y) \cong \operatorname{Hom}(X, Y)` sends a morphism
{lean}`f` to its class {lean}`Ext.mk₀ f`. -/
@[simp]
theorem extZeroIso_inv_apply {X Y : C} (f : X ⟶ Y) :
    (extZeroIso (k := k) X Y).inv f = Ext.mk₀ f :=
  (rfl)

end Ring

section CommRing

variable {k : Type t} [CommRing k] [Linear k C]

/-- The isomorphism $`\operatorname{Ext}^0(X, Y) \cong \operatorname{Hom}(X, Y)` is natural in
{lean}`X`: precomposition with $`f : X' \longrightarrow X` on $`\operatorname{Hom}(-, Y)`
corresponds to the action of {lean}`linearExtFunctor k C 0` on {lean}`f`. -/
@[reassoc]
theorem extZeroIso_hom_naturality_left {X X' : C} (f : X' ⟶ X) (Y : C) :
    ((linearExtFunctor.{v} k C 0).map f.op).app Y ≫ (extZeroIso X' Y).hom =
      (extZeroIso X Y).hom ≫ ((linearYoneda k C).obj Y).map f.op := by
  ext x
  apply (Ext.mk₀_bijective X' Y).injective
  change Ext.mk₀ (Ext.addEquiv₀ ((Ext.mk₀ f).comp x (zero_add 0))) =
    Ext.mk₀ (f ≫ Ext.addEquiv₀ x)
  rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]

/-- The isomorphism $`\operatorname{Ext}^0(X, Y) \cong \operatorname{Hom}(X, Y)` is natural in
{lean}`Y`: postcomposition with $`g : Y \longrightarrow Y'` on $`\operatorname{Hom}(X, -)`
corresponds to the action of {lean}`linearExtFunctor k C 0` on {lean}`g`. -/
@[reassoc]
theorem extZeroIso_hom_naturality_right (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    ((linearExtFunctor.{v} k C 0).obj (op X)).map g ≫ (extZeroIso X Y').hom =
      (extZeroIso X Y).hom ≫ ((linearCoyoneda k C).obj (op X)).map g := by
  ext x
  apply (Ext.mk₀_bijective X Y').injective
  change Ext.mk₀ (Ext.addEquiv₀ (x.comp (Ext.mk₀ g) (add_zero 0))) =
    Ext.mk₀ (Ext.addEquiv₀ x ≫ g)
  rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]

end CommRing

end CategoryTheory
