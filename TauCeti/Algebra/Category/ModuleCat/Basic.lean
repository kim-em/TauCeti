/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Module morphisms as semimodule morphisms

The standard equivalence retains the underlying linear map in the forward direction.

A submodule whose only element is zero is a zero object of {name}`ModuleCat` $`R`
({forward}`ModuleCat.isZero_of_forall_mem_eq_zero`).

An endomorphism that an isomorphism intertwines with an endomorphism acting by a scalar acts by
the same scalar ({forward}`ModuleCat.apply_eq_smul_of_iso`).

A linear map $`g`, read as a morphism
$`\operatorname{eqToHom}(h) \gg \operatorname{ofHom}(g) \gg \operatorname{eqToHom}(h')` between
objects equal to its source and target, is injective or surjective exactly when $`g` is
({forward}`ModuleCat.hom_eqToHom_comp_ofHom_comp_eqToHom_injective_iff`,
{forward}`ModuleCat.hom_eqToHom_comp_ofHom_comp_eqToHom_surjective_iff`).

Whiskering {name}`ModuleCat.smulNatTrans` $`S` with a functor $`\Phi` from $`C` to {name}`ModuleCat`
$`S` defines the natural $`S`-action
{forward_lean}`CategoryTheory.Functor.moduleScalarAction Φ` on the underlying abelian-group functor
$`\Phi` composed with {name (full := CategoryTheory.forget₂)}`forget₂` from {name}`ModuleCat` $`S`
to {name}`AddCommGrpCat`.

The underlying abelian-group functor of a module-valued coefficient functor $`\Phi` is
{forward_lean}`CategoryTheory.Functor.moduleCoeff Φ`, and a map $`\beta` of coefficient functors
induces the coefficient map {forward_lean}`CategoryTheory.Functor.moduleCoeffMap β`, whose
components are the underlying additive maps of the components of $`\beta`
({forward (full := CategoryTheory.Functor.moduleCoeffMap_app)}`moduleCoeffMap_app`,
{forward (full := CategoryTheory.Functor.moduleCoeffMap_app_apply)}`moduleCoeffMap_app_apply`) and
which commutes with the scalar actions
({forward (full := CategoryTheory.Functor.whiskerLeft_moduleScalarAction_comp_moduleCoeffMap)}`whiskerLeft_moduleScalarAction_comp_moduleCoeffMap`).
Conversely, an isomorphism of coefficient functors whose components commute with the scalar actions
lifts to an isomorphism of module-valued functors with the same underlying maps
({forward}`CategoryTheory.Functor.isoOfModuleCoeffIso`).
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u v

/-- The forward module-to-semimodule functor retains the underlying linear map. -/
@[simp]
theorem equivalenceSemimoduleCat_map_hom {R : Type u} [Ring R] {M N : ModuleCat.{v} R}
    (f : M ⟶ N) : (equivalenceSemimoduleCat.functor.map f).hom = f.hom := (rfl)

/-- A submodule whose only element is zero is a zero object of {lean}`ModuleCat R`. -/
theorem isZero_of_forall_mem_eq_zero {R : Type u} [Ring R] {M : Type v} [AddCommGroup M]
    [Module R M] {p : Submodule R M} (h : ∀ x ∈ p, x = 0) : IsZero (ModuleCat.of R p) :=
  have : Subsingleton p := Submodule.subsingleton_iff_eq_bot.2 ((Submodule.eq_bot_iff p).2 h)
  isZero_of_subsingleton _

/-- If an isomorphism $`e : M \cong N` intertwines an endomorphism {lean}`f` of {lean}`M` with an
endomorphism {lean}`g` of {lean}`N` that acts as multiplication by {lean}`r`, then {lean}`f` also
acts as multiplication by {lean}`r`. -/
theorem apply_eq_smul_of_iso {R : Type u} [Ring R] {M N : ModuleCat.{v} R} (e : M ≅ N)
    {f : M ⟶ M} {g : N ⟶ N} {r : R} (hnat : f ≫ e.hom = e.hom ≫ g)
    (hg : ∀ y : N, g y = r • y) (z : M) : f z = r • z :=
  calc
    f z = e.inv ((f ≫ e.hom) z) := (e.hom_inv_id_apply (f z)).symm
    _ = e.inv (g (e.hom z)) := by rw [hnat, comp_apply]
    _ = r • z := by rw [hg, map_smul, e.hom_inv_id_apply]

/-- A linear map, read as a morphism of {name}`ModuleCat` between objects equal to its source and
target, is injective exactly when the linear map is injective. -/
theorem hom_eqToHom_comp_ofHom_comp_eqToHom_injective_iff {R : Type u} [Ring R]
    {A B : ModuleCat.{v} R} {V W : Type v} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (h : A = of R V) (h' : of R W = B) (g : V →ₗ[R] W) :
    Function.Injective (eqToHom h ≫ ofHom g ≫ eqToHom h').hom ↔ Function.Injective g := by
  subst h h'
  simp

/-- A linear map, read as a morphism of {name}`ModuleCat` between objects equal to its source and
target, is surjective exactly when the linear map is surjective. -/
theorem hom_eqToHom_comp_ofHom_comp_eqToHom_surjective_iff {R : Type u} [Ring R]
    {A B : ModuleCat.{v} R} {V W : Type v} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (h : A = of R V) (h' : of R W = B) (g : V →ₗ[R] W) :
    Function.Surjective (eqToHom h ≫ ofHom g ≫ eqToHom h').hom ↔ Function.Surjective g := by
  subst h h'
  simp

end ModuleCat

namespace CategoryTheory.Functor

universe w v u

/-- The natural {lean}`S`-action on the underlying abelian-group functor of
{lean}`Φ : C ⥤ ModuleCat S`, obtained by whiskering {lean}`ModuleCat.smulNatTrans S` with {lean}`Φ`.
-/
def moduleScalarAction {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) :
    S →+* End (Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}) where
  toFun s := End.of (Φ.whiskerLeft (ModuleCat.smulNatTrans S s).asHom)
  map_one' := End.ext <| by simp
  map_mul' _ _ := End.ext <| by simp
  map_zero' := End.ext <| by ext c; simp
  map_add' _ _ := End.ext <| by ext c; simp

/-- Evaluation of {name}`moduleScalarAction` on an object is {name}`ModuleCat.smul`. -/
@[simp]
theorem moduleScalarAction_app {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) (s : S) (c : C) :
    (moduleScalarAction Φ s).asHom.app c = ((Φ.obj c).smul s).asHom := by rfl

/-- Evaluation of {name}`moduleScalarAction` on an element is the scalar multiplication. -/
theorem moduleScalarAction_app_apply {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) (s : S) (c : C) (x : Φ.obj c) :
    ((moduleScalarAction Φ s).asHom.app c) x = s • x := by
  rw [moduleScalarAction_app]
  rfl

universe u' v'

/-- The functor of abelian groups underlying a functor {lean}`Φ : C ⥤ ModuleCat S` of module-valued
coefficients. -/
abbrev moduleCoeff {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) : C ⥤ AddCommGrpCat.{w} :=
  Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}

/-- The map of abelian-group-valued coefficient functors induced by a map {lean}`β : φ ⋙ Φ ⟶ Φ'`
of module-valued coefficient functors. -/
abbrev moduleCoeffMap {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') :
    φ ⋙ moduleCoeff Φ ⟶ moduleCoeff Φ' :=
  Functor.whiskerRight β (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w})

/-- The components of the coefficient map induced by {lean}`β` are the underlying additive maps
of the components of {lean}`β`. -/
@[simp]
lemma moduleCoeffMap_app {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') (A : C') :
    (moduleCoeffMap β).app A =
      (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}).map (β.app A) :=
  rfl

/-- The coefficient map induced by {lean}`β`, applied to an element, is the component of {lean}`β`
applied to that element. -/
@[simp]
lemma moduleCoeffMap_app_apply {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') (A : C') (x : (φ ⋙ moduleCoeff Φ).obj A) :
    (moduleCoeffMap β).app A x = (β.app A).hom x :=
  rfl

/-- The coefficient map induced by {lean}`β` commutes with the scalar endomorphisms: {lean}`β` is a
map of module-valued functors, so each of its components is {lean}`S`-linear. -/
lemma whiskerLeft_moduleScalarAction_comp_moduleCoeffMap {C : Type u} [Category.{v} C]
    {C' : Type u'}
    [Category.{v'} C'] {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S}
    {Φ' : C' ⥤ ModuleCat.{w} S} {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') {a : S} :
    φ.whiskerLeft (moduleScalarAction Φ a).asHom ≫ moduleCoeffMap β =
      moduleCoeffMap β ≫ (moduleScalarAction Φ' a).asHom := by
  exact CategoryTheory.NatTrans.ext
    (funext fun A => (ModuleCat.smul_naturality (β.app A) a).symm)

/-- A natural isomorphism of the underlying abelian-group functors of {lean}`Φ` and {lean}`Φ'` in
{lean}`C ⥤ ModuleCat S` whose components commute with the scalar actions lifts to a natural
isomorphism $`\Phi \cong \Phi'`, with the same underlying maps
({forward}`isoOfModuleCoeffIso_hom_app_apply`). -/
def isoOfModuleCoeffIso {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    {Φ Φ' : C ⥤ ModuleCat.{w} S} (e : moduleCoeff Φ ≅ moduleCoeff Φ')
    (he : ∀ (X : C) (s : S) (x : Φ.obj X), e.hom.app X (s • x) =
      HSMul.hSMul (β := Φ'.obj X) s (e.hom.app X x)) :
    Φ ≅ Φ' :=
  NatIso.ofComponents
    (fun X ↦ ModuleCat.isoMk (e.app X) fun s ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (he X s x).symm)
    fun f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ConcreteCategory.congr_hom
      (e.hom.naturality f) x

/-- The lift {lean}`isoOfModuleCoeffIso e he` has the underlying maps of {lean}`e`. -/
@[simp]
lemma isoOfModuleCoeffIso_hom_app_apply {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    {Φ Φ' : C ⥤ ModuleCat.{w} S} (e : moduleCoeff Φ ≅ moduleCoeff Φ')
    (he : ∀ (X : C) (s : S) (x : Φ.obj X), e.hom.app X (s • x) =
      HSMul.hSMul (β := Φ'.obj X) s (e.hom.app X x)) (X : C)
    (x : Φ.obj X) : (isoOfModuleCoeffIso e he).hom.app X x = e.hom.app X x :=
  (rfl)

/-- The inverse of the lift {lean}`isoOfModuleCoeffIso e he` has the underlying maps of
{lean}`e.inv`. -/
@[simp]
lemma isoOfModuleCoeffIso_inv_app_apply {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    {Φ Φ' : C ⥤ ModuleCat.{w} S} (e : moduleCoeff Φ ≅ moduleCoeff Φ')
    (he : ∀ (X : C) (s : S) (x : Φ.obj X), e.hom.app X (s • x) =
      HSMul.hSMul (β := Φ'.obj X) s (e.hom.app X x)) (X : C)
    (x : Φ'.obj X) : (isoOfModuleCoeffIso e he).inv.app X x = e.inv.app X x :=
  (rfl)

end CategoryTheory.Functor
