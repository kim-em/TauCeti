/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibre functors on a category of elements

For a morphism $`f : Y \longrightarrow X` of set-valued functors $`X, Y` from $`C` to
$`\operatorname{Type} w`, the fibre functor
{forward}`CategoryTheory.Functor.fiberFunctor`
$`\operatorname{fiberFunctor}(X, f) : \operatorname{Elements}(X) \longrightarrow \operatorname{Type} w`
sends $`(c, x)`, an object of
{name}`CategoryTheory.Functor.Elements` of $`X`, to the fibre $`\{y \in Y(c) \mid f_c(y) = x\}`.

## Main results

* {forward}`CategoryTheory.Functor.fiberFunctor`: the fibre functor on
  {name}`CategoryTheory.Functor.Elements` of $`X`, together with its canonical object equivalence
  {forward (full := CategoryTheory.Functor.fiberFunctor.objEquiv)}`fiberFunctor.objEquiv`, morphism
  formula
  {forward (full := CategoryTheory.Functor.fiberFunctor.objEquiv_map_apply)}`fiberFunctor.objEquiv_map_apply`,
  and projection
  {forward (full := CategoryTheory.Functor.fiberFunctor.proj)}`fiberFunctor.proj`
  $`: \operatorname{fiberFunctor}(X, f) \longrightarrow Y \circ \pi` with
  {forward (full := CategoryTheory.Functor.fiberFunctor.proj_app_apply)}`fiberFunctor.proj_app_apply`.
* {forward}`CategoryTheory.Functor.constPUnitIsoFiber`: natural isomorphism identifying the constant
  one-point functor on {name}`CategoryTheory.Functor.Elements` of $`X` with
  $`\operatorname{fiberFunctor}(X, \mathbb{1}_X)`.
-/

public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (X : C ⥤ Type w)

/-- For a morphism $`f : Y \longrightarrow X` of set-valued functors, the fibre functor on
{lean}`X.Elements` sending $`(c, x)` to $`\{y \in Y(c) \mid f_c(y) = x\}`. -/
def fiberFunctor {Y : C ⥤ Type w} (f : Y ⟶ X) : X.Elements ⥤ Type w where
  obj a := { y : Y.obj a.obj // f.app a.obj y = a.val }
  map {a b} g := TypeCat.ofHom fun y ↦
    ⟨Y.map g.hom y.val, by
      have h := ConcreteCategory.congr_hom (f.naturality g.hom) y.val
      exact h.trans ((congrArg (X.map g.hom) y.property).trans g.map_val)⟩
  map_id a := by
    ext y
    exact ConcreteCategory.congr_hom (Y.map_id a.obj) y.val
  map_comp g₁ g₂ := by
    ext y
    exact ConcreteCategory.congr_hom (Y.map_comp g₁.hom g₂.hom) y.val

/-- Canonical equivalence identifying {lean}`(fiberFunctor X f).obj a` with the fibre subtype
{lean}`{y : Y.obj a.obj // f.app a.obj y = a.val}`. -/
noncomputable def fiberFunctor.objEquiv {Y : C ⥤ Type w} (f : Y ⟶ X) (a : X.Elements) :
    (fiberFunctor X f).obj a ≃ { y : Y.obj a.obj // f.app a.obj y = a.val } :=
  Equiv.refl _

/-- Action of {lean}`(fiberFunctor X f).map g` on fibre elements, read through
{name}`fiberFunctor.objEquiv`. -/
@[simp]
lemma fiberFunctor.objEquiv_map_apply {Y : C ⥤ Type w} (f : Y ⟶ X) {a b : X.Elements} (g : a ⟶ b)
    (y : (fiberFunctor X f).obj a) :
    (fiberFunctor.objEquiv X f b ((fiberFunctor X f).map g y)).val =
      Y.map g.hom (fiberFunctor.objEquiv X f a y).val := by
  rfl

/-- Projection from the fibre functor {lean}`fiberFunctor X f` to {lean}`Elements.π X ⋙ Y`. -/
noncomputable def fiberFunctor.proj {Y : C ⥤ Type w} (f : Y ⟶ X) :
    fiberFunctor X f ⟶ Elements.π X ⋙ Y where
  app _ := TypeCat.ofHom fun y ↦ y.val
  naturality _ _ _ := rfl

/-- Evaluating {lean}`(fiberFunctor.proj X f).app a` returns the underlying element of
{lean}`Y.obj a.obj`. -/
-- `show` normalizes the codomain `(Elements.π X ⋙ Y).obj a` to `Y.obj a.obj` for `simpNF`.
@[simp]
lemma fiberFunctor.proj_app_apply {Y : C ⥤ Type w} (f : Y ⟶ X) (a : X.Elements)
    (y : (fiberFunctor X f).obj a) :
    (show (fiberFunctor X f).obj a ⟶ Y.obj a.obj from (fiberFunctor.proj X f).app a) y =
      (fiberFunctor.objEquiv X f a y).val := by
  rfl

/-- Identification of the constant one-point functor on {lean}`X.Elements` with the fibre functor of
{lean}`𝟙 X`. -/
noncomputable def constPUnitIsoFiber :
    (Functor.const X.Elements).obj PUnit.{w + 1} ≅ fiberFunctor X (𝟙 X) :=
  NatIso.ofComponents
    (fun a ↦
      { hom := TypeCat.ofHom fun _ ↦ (fiberFunctor.objEquiv X (𝟙 X) a).symm ⟨a.val, rfl⟩
        inv := TypeCat.ofHom fun _ ↦ PUnit.unit
        hom_inv_id := by ext p; cases p; rfl
        inv_hom_id := by ext ⟨y, hy⟩; exact Subtype.ext hy.symm })
    fun f ↦ by
      ext p
      exact Subtype.ext f.map_val.symm

/-- Action of {lean}`(constPUnitIsoFiber X).hom.app a` read through {name}`fiberFunctor.objEquiv`.
-/
-- `show` and `@Subtype.val` normalize the functor-composition domain/codomain and fiber subtype
-- for `simpNF`.
@[simp]
lemma objEquiv_constPUnitIsoFiber_hom_app (a : X.Elements) (p : PUnit.{w + 1}) :
    @Subtype.val (X.obj a.obj) (fun y ↦ y = a.val)
      (fiberFunctor.objEquiv X (𝟙 X) a
        ((show PUnit.{w + 1} ⟶ (fiberFunctor X (𝟙 X)).obj a from
          (constPUnitIsoFiber X).hom.app a) p)) = a.val := by
  simp only [constPUnitIsoFiber, NatIso.ofComponents_hom_app, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk]
  exact congrArg Subtype.val ((fiberFunctor.objEquiv X (𝟙 X) a).apply_symm_apply _)

end CategoryTheory.Functor
