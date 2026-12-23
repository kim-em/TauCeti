/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Products
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Modules prescribed on pairwise disjoint opens

Let $`U_j` be opens of a scheme $`X`, indexed by a possibly infinite type, and $`F_j` a module on
each $`U_j`. The product $`\prod_j (\iota_j)_* F_j` of the pushforwards along the inclusions
$`\iota_j : U j \to X` ({forward}`TauCeti.AlgebraicGeometry.Scheme.Modules.disjointGlue`) comes with
projections {forward}`TauCeti.AlgebraicGeometry.Scheme.Modules.disjointGlue.π`, a lift
{forward}`TauCeti.AlgebraicGeometry.Scheme.Modules.disjointGlue.lift` and the universal property
{forward}`TauCeti.AlgebraicGeometry.Scheme.Modules.disjointGlue.isLimit`, and isomorphisms of the
prescribed modules induce isomorphisms of the products
({forward}`TauCeti.AlgebraicGeometry.Scheme.Modules.disjointGlue.mapIso`). When the $`U_j` are
pairwise disjoint, it restricts to $`F_j` on each $`U_j`
({forward}`TauCeti.AlgebraicGeometry.Scheme.Modules.restrictDisjointGlueIso`): over an open inside
$`U_j`, every other factor has only the zero section. When the $`U_j` moreover cover $`X`, it is
quasicoherent as soon as every $`F_j` is
({forward}`TauCeti.AlgebraicGeometry.Scheme.Modules.isQuasicoherent_disjointGlue`).

This is meant for modules on a disjoint union $`\coprod_n X_n` prescribed componentwise, such as
$`O(-n-1)` on $`\mathbb{P}^n`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped Function

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {J : Type u} (U : J → X.Opens) (F : ∀ j, (U j).toScheme.Modules)

/-- The product of the pushforwards of the $`F_j` along the inclusions $`U j \to X`. When the $`U_j`
are pairwise disjoint, it restricts to $`F_j` on each $`U_j` ({forward}`restrictDisjointGlueIso`).
-/
def disjointGlue : X.Modules :=
  ∏ᶜ fun j ↦ (pushforward (U j).ι).obj (F j)

/-- Unfolding lemma for {name}`disjointGlue`. -/
theorem disjointGlue_def :
    disjointGlue U F = ∏ᶜ fun j ↦ (pushforward (U j).ι).obj (F j) :=
  (rfl)

/-- The projection of {lean}`disjointGlue U F` to the pushforward of {lean}`F j`. -/
def disjointGlue.π (j : J) : disjointGlue U F ⟶ (pushforward (U j).ι).obj (F j) :=
  Pi.π (fun i ↦ (pushforward (U i).ι).obj (F i)) j

/-- The morphism into {lean}`disjointGlue U F` with prescribed projections. -/
def disjointGlue.lift {M : X.Modules} (g : ∀ j, M ⟶ (pushforward (U j).ι).obj (F j)) :
    M ⟶ disjointGlue U F :=
  Pi.lift g

/-- The lift into {lean}`disjointGlue U F` has the prescribed projections. -/
@[reassoc (attr := simp)]
theorem disjointGlue.lift_π {M : X.Modules} (g : ∀ j, M ⟶ (pushforward (U j).ι).obj (F j))
    (j : J) : disjointGlue.lift U F g ≫ disjointGlue.π U F j = g j :=
  Pi.lift_comp_π g j

/-- Morphisms into {lean}`disjointGlue U F` agreeing after every projection are equal. -/
@[ext]
theorem disjointGlue.hom_ext {M : X.Modules} {g h : M ⟶ disjointGlue U F}
    (w : ∀ j, g ≫ disjointGlue.π U F j = h ≫ disjointGlue.π U F j) : g = h :=
  Pi.hom_ext g h w

/-- {lean}`disjointGlue U F` with its projections is a product of the pushforwards of the $`F_j`. -/
def disjointGlue.isLimit : IsLimit (Fan.mk (disjointGlue U F) (disjointGlue.π U F)) :=
  productIsProduct fun j ↦ (pushforward (U j).ι).obj (F j)

variable {F} in
/-- Isomorphisms $`F j \cong G j` of the prescribed modules induce an isomorphism of
{lean}`disjointGlue U F` with {lean}`disjointGlue U G`, factorwise the pushforward of
$`F j \cong G j`. -/
def disjointGlue.mapIso {G : ∀ j, (U j).toScheme.Modules} (e : ∀ j, F j ≅ G j) :
    disjointGlue U F ≅ disjointGlue U G :=
  Pi.mapIso fun j ↦ (pushforward (U j).ι).mapIso (e j)

variable {F} in
/-- The forward map of {forward_lean}`disjointGlue.mapIso e` is, on the {lean}`j`-th factor, the
pushforward of {lean}`(e j).hom`. -/
@[reassoc (attr := simp)]
theorem disjointGlue.mapIso_hom_π {G : ∀ j, (U j).toScheme.Modules} (e : ∀ j, F j ≅ G j)
    (j : J) :
    (disjointGlue.mapIso U e).hom ≫ disjointGlue.π U G j =
      disjointGlue.π U F j ≫ (pushforward (U j).ι).map (e j).hom :=
  Pi.map_π (fun i ↦ (pushforward (U i).ι).map (e i).hom) j

variable {F} in
/-- The inverse map of {forward_lean}`disjointGlue.mapIso e` is, on the {lean}`j`-th factor, the
pushforward of {lean}`(e j).inv`. -/
@[reassoc (attr := simp)]
theorem disjointGlue.mapIso_inv_π {G : ∀ j, (U j).toScheme.Modules} (e : ∀ j, F j ≅ G j)
    (j : J) :
    (disjointGlue.mapIso U e).inv ≫ disjointGlue.π U F j =
      disjointGlue.π U G j ≫ (pushforward (U j).ι).map (e j).inv :=
  Pi.map_π (fun i ↦ (pushforward (U i).ι).map (e i).inv) j

variable {U}

/-- Over {lean}`U j`, the projection of {lean}`disjointGlue U F` to the pushforward of {lean}`F j`
is an isomorphism: every other factor has only the zero section over an open inside {lean}`U j`. -/
theorem isIso_restrictFunctor_map_π_disjointGlue (hdisj : Pairwise (Disjoint on U)) (j : J) :
    IsIso ((restrictFunctor (U j).ι).map (disjointGlue.π U F j)) := by
  refine isIso_restrictFunctor_map_of_isIso_app _ (U j) fun V hV ↦ ?_
  refine (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_app_π_of_subsingleton _ j V ?_)
  intro i hij
  exact subsingleton_sections_pushforward_of_disjoint _ ((hdisj hij).symm.mono_left hV)

/-- The restriction of {lean}`disjointGlue U F` to {lean}`U j` is {lean}`F j`. -/
def restrictDisjointGlueIso (hdisj : Pairwise (Disjoint on U)) (j : J) :
    (disjointGlue U F).restrict (U j).ι ≅ F j :=
  @asIso _ _ _ _ ((restrictFunctor (U j).ι).map (disjointGlue.π U F j))
      (isIso_restrictFunctor_map_π_disjointGlue F hdisj j) ≪≫
    asIso ((restrictAdjunction (U j).ι).counit.app (F j))

/-- The identification of the restriction of {lean}`disjointGlue U F` to {lean}`U j` with
{lean}`F j` is the restricted projection followed by the counit of the restriction adjunction. -/
@[simp]
theorem restrictDisjointGlueIso_hom (hdisj : Pairwise (Disjoint on U)) (j : J) :
    (restrictDisjointGlueIso F hdisj j).hom =
      (restrictFunctor (U j).ι).map (disjointGlue.π U F j) ≫
        (restrictAdjunction (U j).ι).counit.app (F j) := by
  simp [restrictDisjointGlueIso]

/-- When the pairwise disjoint opens $`U_j` cover {lean}`X` and every $`F_j` is quasicoherent,
{lean}`disjointGlue U F` is quasicoherent. -/
theorem isQuasicoherent_disjointGlue (hdisj : Pairwise (Disjoint on U)) (hcover : ⨆ j, U j = ⊤)
    [∀ j, (F j).IsQuasicoherent] : (disjointGlue U F).IsQuasicoherent :=
  ((disjointGlue U F).isQuasicoherent_iff_of_iSup_eq_top U hcover).2 fun j ↦
    (SheafOfModules.isQuasicoherent (U j).toScheme.ringCatSheaf).prop_of_iso
      (restrictDisjointGlueIso F hdisj j).symm inferInstance

end TauCeti.AlgebraicGeometry.Scheme.Modules
