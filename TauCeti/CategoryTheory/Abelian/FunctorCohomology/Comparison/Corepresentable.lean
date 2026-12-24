/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison

set_option doc.verso true

/-!
# Bijective cohomology comparisons for corepresentable functors

When $`Y \colon C \to \mathrm{Type}_w` is corepresented by $`A \in C` via a term $`e` of
{name}`CategoryTheory.Functor.CorepresentableBy`, the additive Yoneda lemma
({name}`CategoryTheory.Functor.CorepresentableBy.freeHomAddEquiv`) turns a comparison
$`(\varphi, \beta)` from $`F` to $`F'` and a map $`u \colon Y' \longrightarrow \varphi \ggg Y` into
an additive homomorphism
$`\operatorname{extComparisonValueHom}(e, \varphi, \beta, u) \colon F(A) \to (\mathbb{Z}[Y'] \longrightarrow F')`
({forward}`CategoryTheory.Functor.CorepresentableBy.extComparisonValueHom`), evaluating on the
generator of $`y \in Y'(B)` as $`\beta_B(F((e.\operatorname{homEquiv})^{-1}(u_B(y)))(x))`.

Because $`\mathbb{Z}[Y]` is projective, its positive-degree {name}`CategoryTheory.Abelian.Ext`
groups vanish, so the comparison
$`\operatorname{Ext}^n(\mathbb{Z}[Y], F) \longrightarrow \operatorname{Ext}^n(\mathbb{Z}[Y'], F')`
along $`\mathbb{Z}[u]` is bijective in every degree
({name}`CategoryTheory.Functor.IsExtComparisonBijective`) if and only if
$`\operatorname{extComparisonValueHom}(e, \varphi, \beta, u)` is bijective and
$`\operatorname{Ext}^{n+1}(\mathbb{Z}[Y'], F')` vanishes for all $`n`
({forward}`CategoryTheory.Functor.CorepresentableBy.isExtComparisonBijective_iff`). In particular,
when $`Y'` is also corepresented by $`B \in C'`, bijectivity is equivalent to bijectivity of the
induced map $`F(A) \to F'(B)`
({forward}`CategoryTheory.Functor.CorepresentableBy.isExtComparisonBijective_iff_of_corepresentable`),
and two comparisons into the same target $`G` are simultaneously bijective whenever a bijection
$`F_1(A_1) \to F_2(A_2)` intertwines their pointwise evaluation maps
({forward}`CategoryTheory.Functor.CorepresentableBy.isExtComparisonBijective_transfer_iff`).

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean, files
  src/Lib/Cohomology/Etale/BijectiveComparisons.lean (the source's homomorphism built from a value,
  its evaluation lemma, and its bijectivity criteria for corepresented functors) and
  src/Lib/PadicComparison/Descent/AlmostDescent.lean (the source's transfer lemma for bijective
  comparisons); Apache 2.0, Copyright 2026 Anthropic, PBC. Adapted to Mathlib's
  {name}`CategoryTheory.Abelian.Ext` and {name}`CategoryTheory.Functor.CorepresentableBy`.
-/

public section

open CategoryTheory Abelian

universe t t' t'' w v u v' u' v'' u''

namespace CategoryTheory.Functor.CorepresentableBy

section Single

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}}
  {Y : C ⥤ Type w} {Y' : C' ⥤ Type w} {A : C}

/-- For {lean}`e : Y.CorepresentableBy A`, a comparison $`(\varphi, \beta)` from {lean}`F` to
{lean}`F'`, and {lean}`u : Y' ⟶ φ ⋙ Y`, the additive homomorphism
$`F(A) \to (\mathbb{Z}[Y'] \longrightarrow F')` sending $`x \in F(A)` via the additive Yoneda
bijection to
$`\mathbb{Z}[u] \gg \varphi \triangleleft \operatorname{freeHomAddEquiv}^{-1}(x) \gg \beta` (with
$`\varphi \triangleleft -` the left whiskering by $`\varphi`). -/
def extComparisonValueHom (e : Y.CorepresentableBy A) (φ : C' ⥤ C)
    (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) :
    F.obj A →+ (Y' ⋙ AddCommGrpCat.free ⟶ F') :=
  (Preadditive.leftComp _ (freeComparisonMap φ u)).comp <|
    (Preadditive.rightComp _ β).comp <|
      (((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ).mapAddHom).comp
        (e.freeHomAddEquiv F).symm.toAddMonoidHom

/-- Characteristic formula for {lean}`e.extComparisonValueHom φ β u` as a composite of natural
transformations. -/
lemma extComparisonValueHom_apply (e : Y.CorepresentableBy A) (φ : C' ⥤ C)
    (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) (x : F.obj A) :
    e.extComparisonValueHom φ β u x =
      Functor.whiskerRight u AddCommGrpCat.free ≫
        (Functor.associator φ Y AddCommGrpCat.free).hom ≫
        φ.whiskerLeft ((e.freeHomAddEquiv F).symm x) ≫ β := by
  simp [extComparisonValueHom, Preadditive.leftComp, Preadditive.rightComp, Functor.mapAddHom,
    Category.assoc]

/-- Evaluating {lean}`e.extComparisonValueHom φ β u x` on the generator of $`y \in Y'(B)` gives
{lean}`β.app B (F.map (e.homEquiv.symm (u.app B y)) x)`. Not a {tactic}`simp` lemma: its left-hand
side is not in simp normal form, since {tactic}`simp` rewrites
{lean}`(Y' ⋙ AddCommGrpCat.free).obj B` through {name}`Functor.comp_obj` and
{name}`AddCommGrpCat.free_obj_coe` (matching
{name}`CorepresentableBy.freeHomAddEquiv_symm_apply_app_of`). -/
lemma extComparisonValueHom_apply_app_of (e : Y.CorepresentableBy A)
    (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) (x : F.obj A) {B : C'} (y : Y'.obj B) :
    (e.extComparisonValueHom φ β u x).app B (FreeAddCommGroup.of y) =
      β.app B (F.map (e.homEquiv.symm (u.app B y)) x) := by
  have happ : (e.extComparisonValueHom φ β u x).app B =
      AddCommGrpCat.free.map (u.app B) ≫
        ((e.freeHomAddEquiv F).symm x).app (φ.obj B) ≫ β.app B := by
    simp [extComparisonValueHom_apply]
  have hu : AddCommGrpCat.free.map (u.app B) (FreeAddCommGroup.of y) =
      FreeAddCommGroup.of (u.app B y) := by
    rw [AddCommGrpCat.free_map]
    exact FreeAddCommGroup.map_of_apply y
  calc (e.extComparisonValueHom φ β u x).app B (FreeAddCommGroup.of y)
      = (AddCommGrpCat.free.map (u.app B) ≫ ((e.freeHomAddEquiv F).symm x).app (φ.obj B) ≫
          β.app B) (FreeAddCommGroup.of y) := by rw [happ]
    _ = β.app B (((e.freeHomAddEquiv F).symm x).app (φ.obj B)
          (AddCommGrpCat.free.map (u.app B) (FreeAddCommGroup.of y))) :=
        (ConcreteCategory.comp_apply _ _ _).trans (ConcreteCategory.comp_apply _ _ _)
    _ = β.app B (((e.freeHomAddEquiv F).symm x).app (φ.obj B)
          (FreeAddCommGroup.of (u.app B y))) := by rw [hu]
    _ = β.app B (F.map (e.homEquiv.symm (u.app B y)) x) :=
        congrArg (β.app B) (e.freeHomAddEquiv_symm_apply_app_of F x (u.app B y))

/-- In degree $`0`, {name}`extComparison` along $`\mathbb{Z}[u]` intertwines
{lean}`Ext.mk₀ ∘ (e.freeHomAddEquiv F).symm` with {lean}`Ext.mk₀ ∘ e.extComparisonValueHom φ β u`.
-/
lemma extComparison_zero_mk₀_freeHomAddEquiv_symm
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    (e : Y.CorepresentableBy A) (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) (x : F.obj A) :
    extComparison.{t, t'} φ β
        (freeComparisonMap φ u) 0
        (Ext.mk₀ ((e.freeHomAddEquiv F).symm x)) =
      Ext.mk₀ (e.extComparisonValueHom φ β u x) := by
  simp [extComparisonValueHom_apply, Category.assoc]

/-- For a corepresentable functor {lean}`Y` (via {lean}`e : Y.CorepresentableBy A`) and
{lean}`u : Y' ⟶ φ ⋙ Y`, the comparison
$`\operatorname{Ext}^n(\mathbb{Z}[Y], F) \longrightarrow \operatorname{Ext}^n(\mathbb{Z}[Y'], F')`
is bijective in all degrees if and only if
{lean}`e.extComparisonValueHom φ β u : F.obj A →+ (Y' ⋙ AddCommGrpCat.free ⟶ F')` is bijective and
$`\operatorname{Ext}^{n+1}(\mathbb{Z}[Y'], F')` vanishes for all $`n`. -/
lemma isExtComparisonBijective_iff [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] (e : Y.CorepresentableBy A) (φ : C' ⥤ C)
    (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) :
    IsExtComparisonBijective.{t, t'} φ β
        (freeComparisonMap φ u) ↔
      Function.Bijective (e.extComparisonValueHom φ β u) ∧
        ∀ n : ℕ, Subsingleton (Ext.{t'} (Y' ⋙ AddCommGrpCat.free) F' (n + 1)) := by
  have : Y.IsCorepresentable := e.isCorepresentable
  have hcomp :
      (fun f : Y ⋙ AddCommGrpCat.free ⟶ F ↦
        (freeComparisonMap φ u) ≫ φ.whiskerLeft f ≫ β) ∘
        (e.freeHomAddEquiv F).symm = e.extComparisonValueHom φ β u :=
    funext fun x ↦ by simp [extComparisonValueHom_apply, Category.assoc]
  rw [Functor.isExtComparisonBijective_iff_of_projective,
    ← (e.freeHomAddEquiv F).symm.bijective.of_comp_iff, hcomp]

/-- If {lean}`Y` is corepresented by {lean}`A` and {lean}`Y'` is corepresented by {lean}`B`, then
the comparison along $`\mathbb{Z}[u]` is bijective in all degrees if and only if the induced map
$`F(A) \to F'(B)` on values is bijective. -/
lemma isExtComparisonBijective_iff_of_corepresentable
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    (e : Y.CorepresentableBy A) {B : C'} (e' : Y'.CorepresentableBy B) (φ : C' ⥤ C)
    (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) :
    IsExtComparisonBijective.{t, t'} φ β
        (freeComparisonMap φ u) ↔
      Function.Bijective
        (fun x : F.obj A ↦ β.app B (F.map (e.homEquiv.symm (u.app B (e'.homEquiv (𝟙 B)))) x)) := by
  have : Y'.IsCorepresentable := e'.isCorepresentable
  have hcomp :
      ⇑(e'.freeHomAddEquiv F') ∘ e.extComparisonValueHom φ β u =
        fun x : F.obj A ↦ β.app B (F.map (e.homEquiv.symm (u.app B (e'.homEquiv (𝟙 B)))) x) :=
    funext fun x ↦ by
      rw [Function.comp_apply, e'.freeHomAddEquiv_apply, e.extComparisonValueHom_apply_app_of]
  rw [e.isExtComparisonBijective_iff,
    and_iff_left (fun n ↦ Ext.subsingleton_of_projective _ _ n),
    ← (e'.freeHomAddEquiv F').bijective.of_comp_iff', hcomp]

end Single

/-- Transfer of bijectivity between two comparisons into the same target coefficient functor
{lean}`G`: given corepresentable functors {lean}`Y₁` and {lean}`Y₂` with maps
{lean}`u₁ : Y ⟶ φ₁ ⋙ Y₁` and {lean}`u₂ : Y ⟶ φ₂ ⋙ Y₂` from the same {lean}`Y`, if a bijection
$`\gamma : F_1(A_1) \to F_2(A_2)` intertwines their pointwise evaluation maps into {lean}`G`, then
the two comparisons are simultaneously bijective in all degrees. -/
lemma isExtComparisonBijective_transfer_iff
    {C₁ : Type u} [Category.{v} C₁] {C₂ : Type u'} [Category.{v'} C₂]
    {D : Type u''} [Category.{v''} D]
    [HasExt.{t} (C₁ ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C₂ ⥤ AddCommGrpCat.{w})]
    [HasExt.{t''} (D ⥤ AddCommGrpCat.{w})]
    {F₁ : C₁ ⥤ AddCommGrpCat.{w}} {F₂ : C₂ ⥤ AddCommGrpCat.{w}} {G : D ⥤ AddCommGrpCat.{w}}
    {Y₁ : C₁ ⥤ Type w} {Y₂ : C₂ ⥤ Type w} {Y : D ⥤ Type w} {A₁ : C₁} {A₂ : C₂}
    (e₁ : Y₁.CorepresentableBy A₁) (e₂ : Y₂.CorepresentableBy A₂)
    {φ₁ : D ⥤ C₁} {φ₂ : D ⥤ C₂} (β₁ : φ₁ ⋙ F₁ ⟶ G) (β₂ : φ₂ ⋙ F₂ ⟶ G)
    (u₁ : Y ⟶ φ₁ ⋙ Y₁) (u₂ : Y ⟶ φ₂ ⋙ Y₂)
    {γ : F₁.obj A₁ → F₂.obj A₂} (hγ : Function.Bijective γ)
    (hcompat : ∀ (B : D) (y : Y.obj B) (x : F₁.obj A₁),
      β₁.app B (F₁.map (e₁.homEquiv.symm (u₁.app B y)) x) =
        β₂.app B (F₂.map (e₂.homEquiv.symm (u₂.app B y)) (γ x))) :
    IsExtComparisonBijective.{t, t''} φ₁ β₁
        (freeComparisonMap φ₁ u₁) ↔
      IsExtComparisonBijective.{t', t''} φ₂ β₂
        (freeComparisonMap φ₂ u₂) := by
  have hsec :
      ⇑(e₁.extComparisonValueHom φ₁ β₁ u₁) = e₂.extComparisonValueHom φ₂ β₂ u₂ ∘ γ :=
    funext fun x ↦ NatTrans.ext <| funext fun B ↦ AddCommGrpCat.hom_ext <|
      FreeAddCommGroup.lift_ext _ _ fun y ↦
        (e₁.extComparisonValueHom_apply_app_of φ₁ β₁ u₁ x y).trans
          ((hcompat B y x).trans (e₂.extComparisonValueHom_apply_app_of φ₂ β₂ u₂ (γ x) y).symm)
  rw [e₁.isExtComparisonBijective_iff, e₂.isExtComparisonBijective_iff, hsec, hγ.of_comp_iff]

end CategoryTheory.Functor.CorepresentableBy
