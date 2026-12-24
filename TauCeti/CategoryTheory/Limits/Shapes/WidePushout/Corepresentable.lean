/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.FunctorCategory.Shapes.FiberPower
public import TauCeti.CategoryTheory.Limits.Shapes.WidePushout.Basic
import TauCeti.CategoryTheory.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# Corepresentability of fibre powers via wide pushouts

When $`J` is nonempty and $`p : E \longrightarrow Y` is compatible with corepresentations
{name}`CategoryTheory.Functor.CorepresentableBy` of $`E` by $`X` and
{name}`CategoryTheory.Functor.CorepresentableBy` of $`Y` by $`B` along
$`\varphi : B \longrightarrow X`, the $`J`-fold fibre power
{name (full := TauCeti.CategoryTheory.Limits.fiberPower)}`fiberPower` of $`p` and $`J` is
corepresented by the wide pushout of $`J` copies of $`\varphi`
({forward}`CategoryTheory.Functor.CorepresentableBy.fiberPower`), compatibly with index reindexing.
Specializing to {name}`CategoryTheory.coyoneda` and {name}`CategoryTheory.uliftCoyoneda` yields
{forward}`TauCeti.CategoryTheory.Limits.fiberPowerCoyonedaMapCorepresentableBy` and
{forward}`TauCeti.CategoryTheory.Limits.fiberPowerUliftCoyonedaMapCorepresentableBy`.

## Main definitions

* {forward}`CategoryTheory.Functor.CorepresentableBy.fiberPower`: corepresentation of
  $`\operatorname{fiberPower}(p, J)` by
  $`\operatorname{widePushout}(B, (\_ \mapsto X), (\_ \mapsto \varphi))` for any compatible
  corepresentations of $`E` and $`Y`.
* {forward}`TauCeti.CategoryTheory.Limits.fiberPowerCoyonedaMapCorepresentableBy`: specialization to
  $`\operatorname{coyoneda}(\varphi^{\mathrm{op}})`.
* {forward}`TauCeti.CategoryTheory.Limits.fiberPowerUliftCoyonedaMapCorepresentableBy`:
  specialization to $`\operatorname{uliftCoyoneda}(\varphi^{\mathrm{op}})`.

## Main results

* {forward}`CategoryTheory.Functor.CorepresentableBy.fiberPower_homEquiv_apply`,
  {forward}`CategoryTheory.Functor.CorepresentableBy.multiequalizer_ι_fiberPower_homEquiv`,
  {forward}`CategoryTheory.Functor.CorepresentableBy.ι_fiberPower_homEquiv_symm`:
  characterization and leg evaluation of the general corepresentation equivalence and its inverse.
* {forward}`CategoryTheory.Functor.CorepresentableBy.fiberPower_homEquiv_widePushoutReindex_comp`:
  compatibility of the general corepresentation with wide-pushout reindexing.
* {forward (full := TauCeti.CategoryTheory.Limits.multiequalizer_ι_fiberPowerCoyonedaMapCorepresentableBy_homEquiv)}`multiequalizer_ι_fiberPowerCoyonedaMapCorepresentableBy_homEquiv`,
  {forward (full := TauCeti.CategoryTheory.Limits.ι_fiberPowerCoyonedaMapCorepresentableBy_homEquiv_symm)}`ι_fiberPowerCoyonedaMapCorepresentableBy_homEquiv_symm`,
  {forward (full := TauCeti.CategoryTheory.Limits.multiequalizer_ι_fiberPowerUliftCoyonedaMapCorepresentableBy_homEquiv)}`multiequalizer_ι_fiberPowerUliftCoyonedaMapCorepresentableBy_homEquiv`,
  {forward (full := TauCeti.CategoryTheory.Limits.ι_fiberPowerUliftCoyonedaMapCorepresentableBy_homEquiv_symm)}`ι_fiberPowerUliftCoyonedaMapCorepresentableBy_homEquiv_symm`,
  {forward (full := TauCeti.CategoryTheory.Limits.fiberPowerCoyonedaMapCorepresentableBy_homEquiv_widePushoutReindex_comp)}`fiberPowerCoyonedaMapCorepresentableBy_homEquiv_widePushoutReindex_comp`,
  {forward (full := TauCeti.CategoryTheory.Limits.fiberPowerUliftCoyonedaMapCorepresentableBy_homEquiv_widePushoutReindex_comp)}`fiberPowerUliftCoyonedaMapCorepresentableBy_homEquiv_widePushoutReindex_comp`:
  leg evaluation and reindex compatibility for the {name}`CategoryTheory.coyoneda` and
  {name}`CategoryTheory.uliftCoyoneda` specializations.

## References

* Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), files [src/Lib/Cohomology/Etale/Basic.lean][Basic] (the source's Čech construction, the
  source's Čech projection) and [src/Lib/PadicComparison/Descent/AlmostDescent.lean][AlmostDescent]
  (the source's lemma on representatives of Čech classes).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean
[AlmostDescent]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Descent/AlmostDescent.lean
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.CategoryTheory.Limits

universe u v w w'

namespace CategoryTheory.Functor.CorepresentableBy

section General

variable {C : Type u} [Category.{v} C] {E Y : C ⥤ Type w'} {p : E ⟶ Y} {B X : C} {φ : B ⟶ X}
  (hE : E.CorepresentableBy X) (hY : Y.CorepresentableBy B)
  (hp : ∀ {A : C} (g : X ⟶ A), p.app A (hE.homEquiv g) = hY.homEquiv (φ ≫ g))

private noncomputable def fiberPowerWidePushoutHomEquiv (J : Type w) [Nonempty J]
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] (A : C) :
    (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) ≃
      (TauCeti.CategoryTheory.Limits.fiberPower p J).obj A :=
  (widePushoutHomEquiv (fun _ : J ↦ φ) A).trans <|
    ((Equiv.piCongrRight fun _ : J ↦ hE.homEquiv (Y := A)).subtypeEquiv fun _ ↦
      forall₂_congr fun _ _ ↦ by
        simp only [Equiv.piCongrRight_apply, Pi.map_apply, hp]
        exact hY.homEquiv.injective.eq_iff.symm).trans
    (fiberPowerObjEquiv p J A).symm

private theorem multiequalizer_ι_fiberPowerWidePushoutHomEquiv (J : Type w) [Nonempty J]
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] (A : C)
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    (Multiequalizer.ι (fiberPowerIndex p J) j).app A
        (fiberPowerWidePushoutHomEquiv hE hY hp J A g) =
      ULift.up (hE.homEquiv (WidePushout.ι (fun _ : J ↦ φ) j ≫ g)) :=
  ULift.ext <| by simp [fiberPowerWidePushoutHomEquiv]

/-- If {lean}`E.CorepresentableBy X` and {lean}`Y.CorepresentableBy B` are compatible with
$`p : E \longrightarrow Y` along $`\varphi : B \longrightarrow X`, then for nonempty {lean}`J` the
{lean}`J`-fold fibre power {name (full := TauCeti.CategoryTheory.Limits.fiberPower)}`fiberPower` of
$`p` and $`J` is corepresented by the wide pushout of {lean}`J` copies of {lean}`φ`. -/
noncomputable def fiberPower (J : Type w) [Nonempty J]
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] :
    (TauCeti.CategoryTheory.Limits.fiberPower p J).CorepresentableBy
      (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) where
  homEquiv {A} := fiberPowerWidePushoutHomEquiv hE hY hp J A
  homEquiv_comp f g := TauCeti.CategoryTheory.Limits.fiberPower.obj_ext fun j ↦ by
    have hnat := NatTrans.naturality_apply (Multiequalizer.ι (fiberPowerIndex p J) j) f
      (fiberPowerWidePushoutHomEquiv hE hY hp J _ g)
    simp only [multiequalizer_ι_fiberPowerWidePushoutHomEquiv, hE.homEquiv_comp, Functor.map_comp,
      ConcreteCategory.comp_apply] at hnat ⊢
    exact hnat.symm

/-- The corepresentation equivalence sends {lean}`g` to the fibre-power element whose $`j`-th
component is {lean}`fun j : J ↦ hE.homEquiv (WidePushout.ι (fun _ ↦ φ) j ≫ g)` evaluated at
$`j`. -/
theorem fiberPower_homEquiv_apply
    (J : Type w) [Nonempty J] [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (hE.fiberPower hY hp J).homEquiv g =
      (fiberPowerObjEquiv p J A).symm
        ⟨fun j ↦ hE.homEquiv (WidePushout.ι (fun _ : J ↦ φ) j ≫ g),
          fun j₁ j₂ ↦ by simp only [hp, WidePushout.arrow_ι_assoc (arrows := fun _ : J ↦ φ)]⟩ := by
  refine TauCeti.CategoryTheory.Limits.fiberPower.obj_ext fun j ↦ ?_
  rw [multiequalizer_ι_fiberPowerObjEquiv_symm]
  exact multiequalizer_ι_fiberPowerWidePushoutHomEquiv hE hY hp J A g j

/-- The {lean}`j`-th component of the corepresenting section of {lean}`g` is
{lean}`ULift.up (hE.homEquiv (WidePushout.ι (fun _ : J ↦ φ) j ≫ g))`. -/
@[simp] theorem multiequalizer_ι_fiberPower_homEquiv
    (J : Type w) [Nonempty J] [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    (Multiequalizer.ι (fiberPowerIndex p J) j).app A
        ((hE.fiberPower hY hp J).homEquiv g) =
      ULift.up (hE.homEquiv (WidePushout.ι (fun _ : J ↦ φ) j ≫ g)) := by
  rw [fiberPower_homEquiv_apply, multiequalizer_ι_fiberPowerObjEquiv_symm]

/-- Composing {lean}`WidePushout.ι (fun _ : J ↦ φ) j` with the inverse of the corepresentation
equivalence recovers {lean}`hE.homEquiv.symm` of the {lean}`j`-th projection of {lean}`e`. -/
@[reassoc (attr := simp)]
theorem ι_fiberPower_homEquiv_symm
    (J : Type w) [Nonempty J] [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] {A : C}
    (e : (TauCeti.CategoryTheory.Limits.fiberPower p J).obj A) (j : J) :
    WidePushout.ι (fun _ : J ↦ φ) j ≫ (hE.fiberPower hY hp J).homEquiv.symm e =
      hE.homEquiv.symm ((Multiequalizer.ι (fiberPowerIndex p J) j).app A e).down := by
  have h := hE.multiequalizer_ι_fiberPower_homEquiv hY hp J
    ((hE.fiberPower hY hp J).homEquiv.symm e) j
  rw [Equiv.apply_symm_apply] at h
  exact hE.homEquiv.injective (by simpa using (congrArg ULift.down h).symm)

/-- Under {name}`CorepresentableBy.fiberPower`, precomposition with {lean}`widePushoutReindex φ σ`
corresponds to reindexing along {lean}`σ`. -/
theorem fiberPower_homEquiv_widePushoutReindex_comp
    {J J' : Type w} [Nonempty J] [Nonempty J']
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)]
    [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]
    (σ : J' → J) {A : C} (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (hE.fiberPower hY hp J').homEquiv (widePushoutReindex φ σ ≫ g) =
      (TauCeti.CategoryTheory.Limits.fiberPower.reindex p σ).app A
        ((hE.fiberPower hY hp J).homEquiv g) :=
  TauCeti.CategoryTheory.Limits.fiberPower.obj_ext fun j' ↦
    ULift.ext <| by simp [ι_widePushoutReindex_assoc]

end General

end CategoryTheory.Functor.CorepresentableBy

namespace TauCeti.CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

section ConstantCopies

variable {B X : C} (φ : B ⟶ X) (J : Type w) [Nonempty J]
  [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)]

/-- The {lean}`J`-fold fibre power of {lean}`coyoneda.map φ.op` is corepresented by the wide pushout
of {lean}`J` copies of {lean}`φ`. -/
noncomputable def fiberPowerCoyonedaMapCorepresentableBy :
    (fiberPower (coyoneda.map φ.op) J).CorepresentableBy
      (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) :=
  (Functor.CorepresentableBy.coyoneda (Opposite.op X)).fiberPower
    (Functor.CorepresentableBy.coyoneda (Opposite.op B))
    (Functor.CorepresentableBy.coyoneda_map_app_homEquiv φ) J

/-- The {lean}`j`-th component of the corepresenting section of {lean}`g` for
{lean}`coyoneda.map φ.op` is {lean}`ULift.up (WidePushout.ι _ j ≫ g)`. -/
@[simp] theorem multiequalizer_ι_fiberPowerCoyonedaMapCorepresentableBy_homEquiv {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    (Multiequalizer.ι (fiberPowerIndex (coyoneda.map φ.op) J) j).app A
        ((fiberPowerCoyonedaMapCorepresentableBy φ J).homEquiv g) =
      ULift.up (WidePushout.ι (fun _ : J ↦ φ) j ≫ g) :=
  (Functor.CorepresentableBy.coyoneda (Opposite.op X)).multiequalizer_ι_fiberPower_homEquiv
    (Functor.CorepresentableBy.coyoneda (Opposite.op B))
    (Functor.CorepresentableBy.coyoneda_map_app_homEquiv φ) J g j

/-- Composing {lean}`WidePushout.ι (fun _ : J ↦ φ) j` with the inverse of
{name}`fiberPowerCoyonedaMapCorepresentableBy` recovers the {lean}`j`-th projection of {lean}`e`. -/
@[reassoc (attr := simp)] theorem ι_fiberPowerCoyonedaMapCorepresentableBy_homEquiv_symm {A : C}
    (e : (fiberPower (coyoneda.map φ.op) J).obj A) (j : J) :
    WidePushout.ι (fun _ : J ↦ φ) j ≫
        (fiberPowerCoyonedaMapCorepresentableBy φ J).homEquiv.symm e =
      ((Multiequalizer.ι (fiberPowerIndex (coyoneda.map φ.op) J) j).app A e).down :=
  (Functor.CorepresentableBy.coyoneda (Opposite.op X)).ι_fiberPower_homEquiv_symm
    (Functor.CorepresentableBy.coyoneda (Opposite.op B))
    (Functor.CorepresentableBy.coyoneda_map_app_homEquiv φ) J e j

/-- The {lean}`J`-fold fibre power of {lean}`uliftCoyoneda.map φ.op` is corepresented by the wide
pushout of {lean}`J` copies of {lean}`φ`. -/
noncomputable def fiberPowerUliftCoyonedaMapCorepresentableBy :
    (fiberPower (uliftCoyoneda.{w'}.map φ.op) J).CorepresentableBy
      (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) :=
  (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op X))).fiberPower
    (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op B)))
    (Functor.CorepresentableBy.uliftCoyoneda_map_app_homEquiv φ) J

/-- The {lean}`j`-th component of the corepresenting section of {lean}`g` for
{lean}`uliftCoyoneda.map φ.op` is {lean}`ULift.up (ULift.up (WidePushout.ι _ j ≫ g))`. -/
@[simp] theorem multiequalizer_ι_fiberPowerUliftCoyonedaMapCorepresentableBy_homEquiv {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    (Multiequalizer.ι (fiberPowerIndex (uliftCoyoneda.{w'}.map φ.op) J) j).app A
        ((fiberPowerUliftCoyonedaMapCorepresentableBy.{u, v, w, w'} φ J).homEquiv g) =
      ULift.up (ULift.up (WidePushout.ι (fun _ : J ↦ φ) j ≫ g)) :=
  (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op X))).multiequalizer_ι_fiberPower_homEquiv
    (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op B)))
    (Functor.CorepresentableBy.uliftCoyoneda_map_app_homEquiv φ) J g j

/-- Composing {lean}`WidePushout.ι (fun _ : J ↦ φ) j` with the inverse of
{name}`fiberPowerUliftCoyonedaMapCorepresentableBy` recovers the unlifted {lean}`j`-th projection of
{lean}`e`. -/
@[reassoc (attr := simp)]
theorem ι_fiberPowerUliftCoyonedaMapCorepresentableBy_homEquiv_symm {A : C}
    (e : (fiberPower (uliftCoyoneda.{w'}.map φ.op) J).obj A) (j : J) :
    WidePushout.ι (fun _ : J ↦ φ) j ≫
      (fiberPowerUliftCoyonedaMapCorepresentableBy.{u, v, w, w'} φ J).homEquiv.symm e =
        ((Multiequalizer.ι (fiberPowerIndex (uliftCoyoneda.{w'}.map φ.op) J) j).app A
          e).down.down :=
  (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op X))).ι_fiberPower_homEquiv_symm
    (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op B)))
    (Functor.CorepresentableBy.uliftCoyoneda_map_app_homEquiv φ) J e j

end ConstantCopies

section ReindexCompat

variable {B X : C} (φ : B ⟶ X) {J J' : Type w} [Nonempty J] [Nonempty J']
  [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]

/-- Under {name}`fiberPowerCoyonedaMapCorepresentableBy`, precomposition with
{lean}`widePushoutReindex φ σ` corresponds to reindexing along {lean}`σ`. -/
theorem fiberPowerCoyonedaMapCorepresentableBy_homEquiv_widePushoutReindex_comp
    (σ : J' → J) {A : C} (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (fiberPowerCoyonedaMapCorepresentableBy φ J').homEquiv (widePushoutReindex φ σ ≫ g) =
      (fiberPower.reindex (coyoneda.map φ.op) σ).app A
        ((fiberPowerCoyonedaMapCorepresentableBy φ J).homEquiv g) :=
  (Functor.CorepresentableBy.coyoneda (Opposite.op X)).fiberPower_homEquiv_widePushoutReindex_comp
    (Functor.CorepresentableBy.coyoneda (Opposite.op B))
    (Functor.CorepresentableBy.coyoneda_map_app_homEquiv φ) σ g

/-- Under {name}`fiberPowerUliftCoyonedaMapCorepresentableBy`, precomposition with
{lean}`widePushoutReindex φ σ` corresponds to reindexing along {lean}`σ`. -/
theorem fiberPowerUliftCoyonedaMapCorepresentableBy_homEquiv_widePushoutReindex_comp
    (σ : J' → J) {A : C} (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (fiberPowerUliftCoyonedaMapCorepresentableBy.{u, v, w, w'} φ J').homEquiv
        (widePushoutReindex φ σ ≫ g) =
      (fiberPower.reindex (uliftCoyoneda.{w'}.map φ.op) σ).app A
        ((fiberPowerUliftCoyonedaMapCorepresentableBy.{u, v, w, w'} φ J).homEquiv g) :=
  (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op X)))
    |>.fiberPower_homEquiv_widePushoutReindex_comp
    (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op B)))
    (Functor.CorepresentableBy.uliftCoyoneda_map_app_homEquiv φ) σ g

end ReindexCompat

end TauCeti.CategoryTheory.Limits
