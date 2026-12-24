/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import scripts.DocRoles

set_option doc.verso true

/-!
# Universal equivalence and index reindexing for wide pushouts

When $`J` is nonempty, morphisms out of $`\operatorname{widePushout}(B, X, f)` correspond
bijectively to families of morphisms $`e : \forall j : J, X(j) \longrightarrow A` satisfying
$`f i \gg e i = f j \gg e j` for all $`i, j : J`
({forward}`TauCeti.CategoryTheory.Limits.widePushoutHomEquiv`). For wide pushouts of constant copies
of a morphism $`\varphi : B \longrightarrow X`, any map $`\sigma : J' \to J` induces a functorial
reindexing morphism {forward}`TauCeti.CategoryTheory.Limits.widePushoutReindex` applied to φ and σ.

## Main definitions

* {forward}`TauCeti.CategoryTheory.Limits.widePushoutHomEquiv`: equivalence between morphisms out of
  a nonempty-indexed wide pushout and compatible families of leg morphisms.
* {forward}`TauCeti.CategoryTheory.Limits.widePushoutReindex`: morphism between wide pushouts of
  copies of $`\varphi : B \longrightarrow X` induced by an index map $`\sigma : J' \to J`.

## Main results

* {forward}`TauCeti.CategoryTheory.Limits.wideSpan_map_comp_app`: compatibility of cocone legs over
  $`\operatorname{wideSpan}(B, X, f)`.
* {forward}`TauCeti.CategoryTheory.Limits.widePushoutHomEquiv_apply_coe`,
  {forward}`TauCeti.CategoryTheory.Limits.ι_widePushoutHomEquiv_symm`,
  {forward}`TauCeti.CategoryTheory.Limits.head_widePushoutHomEquiv_symm`: action of
  {forward (full := TauCeti.CategoryTheory.Limits.widePushoutHomEquiv)}`widePushoutHomEquiv` and its
  inverse on legs and head.
* {forward}`TauCeti.CategoryTheory.Limits.ι_widePushoutReindex`,
  {forward}`TauCeti.CategoryTheory.Limits.head_widePushoutReindex`,
  {forward}`TauCeti.CategoryTheory.Limits.widePushoutReindex_id`,
  {forward}`TauCeti.CategoryTheory.Limits.widePushoutReindex_comp`: universal characterizations and
  functoriality of
  {forward (full := TauCeti.CategoryTheory.Limits.widePushoutReindex)}`widePushoutReindex`.

## References

* Adapted and generalized from the grh-lean project (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [src/Lib/PadicComparison/Descent/AlmostDescent.lean][AlmostDescent]
  (the source's lemma on Čech representatives in the namespace New.Variety).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[AlmostDescent]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Descent/AlmostDescent.lean
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w w'' w'''

namespace TauCeti.CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- For a natural transformation
{lean}`c : WidePushoutShape.wideSpan B X f ⟶ (Functor.const _).obj A` (the legs of a cocone with
apex {lean}`A`), composing {lean}`f j` with {lean}`c.app (some j)` equals {lean}`c.app none`. -/
theorem wideSpan_map_comp_app {B A : C} {J : Type w} {X : J → C} (f : ∀ j : J, B ⟶ X j)
    (c : WidePushoutShape.wideSpan B X f ⟶ (Functor.const _).obj A) (j : J) :
    f j ≫ c.app (some j) = c.app none := by
  simpa [WidePushoutShape.wideSpan] using c.naturality (WidePushoutShape.Hom.init j)

/-- For nonempty {lean}`J`, morphisms {lean}`widePushout B X f ⟶ A` correspond bijectively to
families $`e : \forall j : J, X(j) \longrightarrow A` with $`f i \gg e i = f j \gg e j` for all
$`i, j`. -/
noncomputable def widePushoutHomEquiv {B : C} {J : Type w} [Nonempty J] {X : J → C}
    (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] (A : C) :
    (widePushout B X f ⟶ A) ≃ { e : ∀ j : J, X j ⟶ A // ∀ i j : J, f i ≫ e i = f j ≫ e j } :=
  (colimit.isColimit (WidePushoutShape.wideSpan B X f)).homEquiv.trans
    { toFun c := ⟨fun j ↦ c.app (some j), fun i j ↦
        (wideSpan_map_comp_app f c i).trans (wideSpan_map_comp_app f c j).symm⟩
      invFun e := (WidePushoutShape.mkCocone (F := WidePushoutShape.wideSpan B X f)
        (f (Classical.arbitrary J) ≫ e.val (Classical.arbitrary J)) e.val
        fun j ↦ e.property j (Classical.arbitrary J)).ι
      left_inv c := by
        ext s
        cases s with
        | none => exact wideSpan_map_comp_app f c (Classical.arbitrary J)
        | some j => exact WidePushoutShape.mkCocone_ι_app _ _ _ (some j)
      right_inv _ := Subtype.ext (funext fun j ↦ by simp [WidePushoutShape.mkCocone_ι_app]) }

/-- The inverse of {name}`widePushoutHomEquiv` restricts along {lean}`WidePushout.ι f j` to
{lean}`e.val j`. -/
@[reassoc (attr := simp)] theorem ι_widePushoutHomEquiv_symm {B : C} {J : Type w} [Nonempty J]
    {X : J → C} (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] {A : C}
    (e : { e : ∀ j : J, X j ⟶ A // ∀ i j : J, f i ≫ e i = f j ≫ e j }) (j : J) :
    WidePushout.ι f j ≫ (widePushoutHomEquiv f A).symm e = e.val j := by
  simp only [widePushoutHomEquiv, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk,
    WidePushout.ι, ← colimit.cocone_ι]
  rw [(colimit.isColimit (WidePushoutShape.wideSpan B X f)).ι_app_homEquiv_symm]
  simp [WidePushoutShape.mkCocone_ι_app]

/-- The {lean}`j`-th leg of {lean}`widePushoutHomEquiv f A g` is {lean}`WidePushout.ι f j ≫ g`. -/
@[simp] theorem widePushoutHomEquiv_apply_coe {B : C} {J : Type w} [Nonempty J] {X : J → C}
    (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] {A : C} (g : widePushout B X f ⟶ A) (j : J) :
    (widePushoutHomEquiv f A g).val j = WidePushout.ι f j ≫ g := by
  rw [← ι_widePushoutHomEquiv_symm f (widePushoutHomEquiv f A g) j, Equiv.symm_apply_apply]

/-- The inverse of {name}`widePushoutHomEquiv` restricts along {lean}`WidePushout.head f` to
{lean}`f j ≫ e.val j` for any $`j : J`. -/
@[reassoc] theorem head_widePushoutHomEquiv_symm {B : C} {J : Type w} [Nonempty J]
    {X : J → C} (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] {A : C}
    (e : { e : ∀ j : J, X j ⟶ A // ∀ i j : J, f i ≫ e i = f j ≫ e j }) (j : J) :
    WidePushout.head f ≫ (widePushoutHomEquiv f A).symm e = f j ≫ e.val j := by
  rw [← WidePushout.arrow_ι_assoc, ι_widePushoutHomEquiv_symm]

section Reindex

variable {B X : C} (φ : B ⟶ X)

/-- The morphism between wide pushouts of copies of $`\varphi : B \longrightarrow X` induced by
$`\sigma : J' \to J`. -/
noncomputable def widePushoutReindex {J : Type w} {J' : Type w''}
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]
    (σ : J' → J) :
    widePushout B (fun _ : J' ↦ X) (fun _ ↦ φ) ⟶ widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) :=
  WidePushout.desc (WidePushout.head (fun _ : J ↦ φ))
    (fun j' ↦ WidePushout.ι (fun _ : J ↦ φ) (σ j'))
    fun j' ↦ WidePushout.arrow_ι (fun _ : J ↦ φ) (σ j')

/-- {lean}`widePushoutReindex φ σ` sends the {lean}`j'`-th inclusion to the {lean}`(σ j')`-th
inclusion. -/
@[reassoc (attr := simp)] theorem ι_widePushoutReindex {J : Type w} {J' : Type w''}
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]
    (σ : J' → J) (j' : J') :
    WidePushout.ι (fun _ : J' ↦ φ) j' ≫ widePushoutReindex φ σ =
      WidePushout.ι (fun _ : J ↦ φ) (σ j') := WidePushout.ι_desc ..

/-- {lean}`widePushoutReindex φ σ` commutes with the head morphism. -/
@[reassoc (attr := simp)] theorem head_widePushoutReindex {J : Type w} {J' : Type w''}
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]
    (σ : J' → J) :
    WidePushout.head (fun _ : J' ↦ φ) ≫ widePushoutReindex φ σ =
      WidePushout.head (fun _ : J ↦ φ) := WidePushout.head_desc ..

/-- Reindexing a wide pushout along the identity index map is the identity morphism. -/
@[simp] theorem widePushoutReindex_id {J : Type w}
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] :
    widePushoutReindex φ (id : J → J) = 𝟙 _ :=
  WidePushout.hom_ext _ _ _ (fun j ↦ by simp) (by simp)

/-- Reindexing a wide pushout is covariant in the index map:
{lean}`widePushoutReindex φ (σ ∘ τ) = widePushoutReindex φ τ ≫ widePushoutReindex φ σ`. -/
@[simp] theorem widePushoutReindex_comp {J : Type w} {J' : Type w''} {J'' : Type w'''}
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)]
    [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]
    [HasWidePushout B (fun _ : J'' ↦ X) (fun _ ↦ φ)]
    (σ : J' → J) (τ : J'' → J') :
    widePushoutReindex φ (σ ∘ τ) = widePushoutReindex φ τ ≫ widePushoutReindex φ σ :=
  WidePushout.hom_ext _ _ _ (fun j'' ↦ by simp) (by simp)

end Reindex

end TauCeti.CategoryTheory.Limits
