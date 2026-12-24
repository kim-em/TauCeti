/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject
public import Mathlib.Algebra.Homology.SpectralObject.HasSpectralSequence
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import TauCeti.Algebra.Homology.SpectralObject.Abutment
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectral sequence of a homological functor on a t-structure

Let $`t` be a t-structure on a triangulated category $`C`, let $`X` be an object of $`C` and let
$`H : C \to A` be a homological functor to an abelian category, with its shift sequence $`n \mapsto`
{name}`CategoryTheory.Functor.shift` of $`H` at $`n`, $`\operatorname{shift}(H, n)(Y) \cong H(Y[n])`
({name}`CategoryTheory.Functor.isoShift` for $`H` and $`n`). The truncations of $`X` form Mathlib's
spectral object {name}`CategoryTheory.Triangulated.TStructure.spectralObject` of $`t` at $`X` in
$`C`, and applying $`H` gives the spectral object
{name}`CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctor` of
{name}`CategoryTheory.Triangulated.TStructure.spectralObject` (for $`t` at $`X`) and $`H` in $`A`,
whose value $`H^n(a \le b)` is $`\operatorname{shift}(H, n)(\tau_{\ge a} \tau_{<b} X)`
({forward (full := CategoryTheory.Triangulated.TStructure.mapHomologicalFunctor_spectralObject_H_obj_mk₁)}`mapHomologicalFunctor_spectralObject_H_obj_mk₁`).
Its abutment is $`H^n(\bot \le \top) \cong \operatorname{shift}(H, n)(X)`
({forward (full := CategoryTheory.Triangulated.TStructure.abutmentMapHomologicalFunctorSpectralObjectIso)}`abutmentMapHomologicalFunctorSpectralObjectIso`),
because $`\tau_{\ge\bot} \tau_{<\top}` is the identity, and the objects of the first page of its
$`E_2` spectral sequence are the values
$`\operatorname{shift}(H, p + q)(\tau_{\ge q} \tau_{<q+1} X)` of $`H` on the $`t`-cohomology objects
of $`X`. For the canonical t-structure on a derived category this is the hypercohomology spectral
sequence $`E_2^{p,q} = H^p(H^q(X)) \Rightarrow H^{p+q}(X)` (see
{module -checked}`TauCeti.Algebra.Homology.DerivedCategory.SpectralObject`); applied to the derived
pushforward $`X = Rf_* F` of a sheaf and to the represented functor $`\operatorname{Hom}(Z, -)` with
$`Z` the constant sheaf $`\mathbb{Z}` placed in degree $`0`, which computes global sections, it
gives the Leray spectral sequence.

The spectral object is first quadrant in the sense of Mathlib's
{name}`CategoryTheory.Abelian.SpectralObject.IsFirstQuadrant`
({forward (full := CategoryTheory.Triangulated.TStructure.isFirstQuadrant_mapHomologicalFunctor_spectralObject)}`isFirstQuadrant_mapHomologicalFunctor_spectralObject`)
as soon as $`X` is $`\ge 0` and $`H` vanishes on the objects $`\ge 1`: then $`\tau_{<b} X = 0` for
$`b \le 0`
({forward (full := CategoryTheory.Triangulated.TStructure.isZero_mapHomologicalFunctor_spectralObject_H_obj)}`isZero_mapHomologicalFunctor_spectralObject_H_obj`),
and $`\operatorname{shift}(H, n)(\tau_{\ge a} Y) \cong H((\tau_{\ge a} Y)[n])` vanishes for $`n < a`
({name (full := CategoryTheory.Triangulated.TStructure.isZero_shift_obj_of_isGE)}`isZero_shift_obj_of_isGE`,
which more generally allows $`H` vanishing on the objects $`\ge b` and $`n + b \le a`). The
filtration of its abutment is then finite in each degree, with $`F_q H^n = 0` for $`q \le 0` and
$`F_q H^n = H^n` for $`q > n` (Tau Ceti's
{name}`CategoryTheory.Abelian.SpectralObject.isZero_abutmentFiltration` and
{name}`CategoryTheory.Abelian.SpectralObject.isIso_abutmentFiltrationι`), and the pages stabilize to
its graded pieces ({name}`CategoryTheory.Abelian.SpectralObject.spectralSequencePageXIsoEInfty`).
The vanishing condition holds for the represented functor $`H = \operatorname{Hom}(Z, -)` when $`Z`
is $`\le 0`, since $`\operatorname{Hom}(Z, -)` vanishes on the objects $`\ge q` when $`Z` is
$`\le p` for some $`p < q`
({forward (full := CategoryTheory.Triangulated.TStructure.isZero_preadditiveCoyoneda_obj_of_isLE_of_isGE)}`isZero_preadditiveCoyoneda_obj_of_isLE_of_isGE`),
and the spectral object is then first quadrant by an instance.

## Main results

* {forward}`CategoryTheory.Triangulated.TStructure.isFirstQuadrant_mapHomologicalFunctor_spectralObject`:
  the spectral object of $`X \ge 0` under a homological functor vanishing on the objects $`\ge 1` is
  first quadrant.
* {forward}`CategoryTheory.Triangulated.TStructure.abutmentMapHomologicalFunctorSpectralObjectIso`:
  its abutment is $`\operatorname{shift}(H, n)(X)`, through which the map
  $`H^n(\bot \le b) \longrightarrow H^n(\bot \le \top)` is induced by
  $`\tau_{<b} X \longrightarrow X`
  ({forward (full := CategoryTheory.Triangulated.TStructure.mapHomologicalFunctor_spectralObject_H_map_twoδ₂Toδ₁_comp_abutmentIso_hom)}`mapHomologicalFunctor_spectralObject_H_map_twoδ₂Toδ₁_comp_abutmentIso_hom`).

## References

* J.-L. Verdier, _Des catégories dérivées des catégories abéliennes_, Astérisque 239 (1996), II.4.
* [The Stacks Project, Section 21.14](https://stacks.math.columbia.edu/tag/072X), for the Leray
  spectral sequence.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- The functor $`\operatorname{Hom}(Z, -)` vanishes on the objects $`\ge q` when {lean}`Z` is
$`\le p` for some $`p < q`. -/
lemma isZero_preadditiveCoyoneda_obj_of_isLE_of_isGE (Z Y : C) {p q : ℤ} (hpq : p < q)
    [t.IsLE Z p] [t.IsGE Y q] : IsZero ((preadditiveCoyoneda.obj (Opposite.op Z)).obj Y) :=
  have : Subsingleton (Z ⟶ Y) := ⟨fun f g ↦ (t.zero f p q).trans (t.zero g p q).symm⟩
  @AddCommGrpCat.isZero_of_subsingleton _ this

variable [IsTriangulated C] {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) [H.IsHomological]
  [H.ShiftSequence ℤ]

/-- The value $`H^n(i \le j)` of the spectral object of the truncations of {lean}`X` under {lean}`H`
is $`\operatorname{shift}(H, n)(\tau_{\ge i} \tau_{<j} X)`. -/
lemma mapHomologicalFunctor_spectralObject_H_obj_mk₁ (X : C) (n : ℤ) {i j : EInt} (hij : i ≤ j) :
    (((t.spectralObject X).mapHomologicalFunctor H).H n).obj
        (ComposableArrows.mk₁ (homOfLE hij)) =
      (H.shift n).obj ((t.eTruncGE.obj i).obj ((t.eTruncLT.obj j).obj X)) := by
  simp only [SpectralObject.mapHomologicalFunctor_H, spectralObject_ω₁, Functor.comp_obj,
    evaluation_obj_obj, ω₁_obj, ComposableArrows.mk₁_obj, ComposableArrows.Mk₁.obj]

/-- On a morphism of intervals, the spectral object of the truncations of {lean}`X` under {lean}`H`
is {lean}`H.shift n` applied to the corresponding morphism of truncations evaluated at {lean}`X`. -/
lemma mapHomologicalFunctor_spectralObject_H_map (X : C) (n : ℤ)
    {I J : ComposableArrows EInt 1} (φ : I ⟶ J) :
    (((t.spectralObject X).mapHomologicalFunctor H).H n).map φ =
      (H.shift n).map ((t.ω₁.map φ).app X) := by
  simp only [SpectralObject.mapHomologicalFunctor_H, spectralObject_ω₁, Functor.comp_map,
    evaluation_obj_map]

/-- The component at $`i \le j` of the morphism of spectral objects induced by
$`f : X \longrightarrow X'` under {lean}`H` is the value of {lean}`H.shift n` on the map
$`\tau_{\ge i} \tau_{<j} X \longrightarrow \tau_{\ge i} \tau_{<j} X'` induced by {lean}`f`. -/
lemma mapHomologicalFunctorFunctor_map_spectralObjectFunctor_map_hom_app_mk₁ {X X' : C}
    (f : X ⟶ X') (n : ℤ) {i j : EInt} (hij : i ≤ j) :
    (((SpectralObject.mapHomologicalFunctorFunctor H EInt).map
        (t.spectralObjectFunctor.map f)).hom n).app (ComposableArrows.mk₁ (homOfLE hij)) =
      (H.shift n).map ((t.eTruncGE.obj i).map ((t.eTruncLT.obj j).map f)) := by
  simp only [SpectralObject.mapHomologicalFunctorFunctor_map_hom, spectralObjectFunctor_map_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, evaluation_map_app, ω₁_obj, Functor.comp_map,
    ComposableArrows.mk₁_obj, ComposableArrows.Mk₁.obj]

/-- For integer bounds $`a \le b`, the value $`H^n(a \le b)` of the spectral object of the
truncations of {lean}`X` under {lean}`H` is $`\operatorname{shift}(H, n)(\tau_{\ge a} \tau_{<b} X)`,
for the truncation functors {lean}`t.truncGE a` and {lean}`t.truncLT b`. -/
lemma mapHomologicalFunctor_spectralObject_H_obj_mk₁_coe (X : C) (n : ℤ) {a b : ℤ}
    (hab : (a : EInt) ≤ b) :
    (((t.spectralObject X).mapHomologicalFunctor H).H n).obj
        (ComposableArrows.mk₁ (homOfLE hab)) =
      (H.shift n).obj ((t.truncGE a).obj ((t.truncLT b).obj X)) := by
  rw [mapHomologicalFunctor_spectralObject_H_obj_mk₁, eTruncGE_obj_coe, eTruncLT_obj_coe]

/-- For integer bounds $`a \le b`, the component at $`a \le b` of the morphism of spectral objects
induced by $`f : X \longrightarrow X'` under {lean}`H` is, through the identifications
{name}`mapHomologicalFunctor_spectralObject_H_obj_mk₁_coe` of its source and target, the value of
{lean}`H.shift n` on the map $`\tau_{\ge a} \tau_{<b} X \longrightarrow \tau_{\ge a} \tau_{<b} X'`
induced by {lean}`f`. -/
@[reassoc]
lemma mapHomologicalFunctorFunctor_map_spectralObjectFunctor_map_hom_app_mk₁_comp_eqToHom
    {X X' : C} (f : X ⟶ X') (n : ℤ) {a b : ℤ} (hab : (a : EInt) ≤ b) :
    (((SpectralObject.mapHomologicalFunctorFunctor H EInt).map
        (t.spectralObjectFunctor.map f)).hom n).app (ComposableArrows.mk₁ (homOfLE hab)) ≫
        eqToHom (t.mapHomologicalFunctor_spectralObject_H_obj_mk₁_coe H X' n hab) =
      eqToHom (t.mapHomologicalFunctor_spectralObject_H_obj_mk₁_coe H X n hab) ≫
        (H.shift n).map ((t.truncGE a).map ((t.truncLT b).map f)) := by
  rw [mapHomologicalFunctorFunctor_map_spectralObjectFunctor_map_hom_app_mk₁,
    Functor.congr_hom (t.eTruncGE_obj_coe a), Functor.congr_hom (t.eTruncLT_obj_coe b)]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- For an object $`X \ge a`, the value $`H^n(i \le j)` of the spectral object of the truncations of
{lean}`X` under {lean}`H` vanishes when $`j \le a`, since then $`\tau_{<j} X = 0`. -/
lemma isZero_mapHomologicalFunctor_spectralObject_H_obj (X : C) {a : ℤ} [t.IsGE X a] (n : ℤ)
    {i j : EInt} (hij : i ≤ j) (hj : j ≤ a) :
    IsZero ((((t.spectralObject X).mapHomologicalFunctor H).H n).obj
      (ComposableArrows.mk₁ (homOfLE hij))) := by
  rw [mapHomologicalFunctor_spectralObject_H_obj_mk₁]
  exact (H.shift n).map_isZero ((t.eTruncGE.obj i).map_isZero (t.isZero_eTruncLT_obj_obj X a j hj))

/-- The spectral object of the truncations of an object $`X \ge 0` under a homological functor
vanishing on the objects $`\ge 1` is first quadrant. -/
lemma isFirstQuadrant_mapHomologicalFunctor_spectralObject
    (hH : ∀ Y : C, t.IsGE Y 1 → IsZero (H.obj Y)) (X : C) [t.IsGE X 0] :
    ((t.spectralObject X).mapHomologicalFunctor H).IsFirstQuadrant where
  isZero₁ i j hij hj n := t.isZero_mapHomologicalFunctor_spectralObject_H_obj H X n hij hj
  isZero₂ i j hij n hi := by
    rw [mapHomologicalFunctor_spectralObject_H_obj_mk₁]
    induction i using WithBotTop.rec with
    | bot => simp at hi
    | coe a =>
      have : t.IsGE ((t.eTruncGE.obj a).obj ((t.eTruncLT.obj j).obj X)) a :=
        t.isGE_eTruncGE_obj_obj a a le_rfl _
      exact t.isZero_shift_obj_of_isGE H hH ((t.eTruncGE.obj a).obj ((t.eTruncLT.obj j).obj X))
        (by simp at hi; lia : n + 1 ≤ a)
    | top =>
      rw [eTruncGE_obj_top]
      exact (H.shift n).map_isZero (Functor.zero_obj _)

/-- The spectral object of the truncations of an object $`X \ge 0` under the functor
$`\operatorname{Hom}(Z, -)`, for $`Z \le 0`, is first quadrant. -/
instance (Z X : C) [t.IsLE Z 0] [t.IsGE X 0] :
    ((t.spectralObject X).mapHomologicalFunctor
      (preadditiveCoyoneda.obj (Opposite.op Z))).IsFirstQuadrant :=
  t.isFirstQuadrant_mapHomologicalFunctor_spectralObject _
    (fun Y (_ : t.IsGE Y 1) ↦ t.isZero_preadditiveCoyoneda_obj_of_isLE_of_isGE Z Y zero_lt_one) X

/-- The abutment $`H^n(\bot \le \top)` of the spectral object of the truncations of {lean}`X` under
a homological functor {lean}`H` is {lean}`(H.shift n).obj X`: the truncations $`\tau_{<\top}` and
$`\tau_{\ge\bot}` are the identity ({name}`eTruncLT_obj_top`, {name}`eTruncGE_obj_bot`). -/
noncomputable def abutmentMapHomologicalFunctorSpectralObjectIso (X : C) (n : ℤ) :
    ((t.spectralObject X).mapHomologicalFunctor H).abutment n ≅ (H.shift n).obj X :=
  eqToIso (by
    rw [Abelian.SpectralObject.abutment, mapHomologicalFunctor_spectralObject_H_obj_mk₁,
      eTruncLT_obj_top, eTruncGE_obj_bot, Functor.id_obj, Functor.id_obj])

/-- The abutment identification is natural in {lean}`X`: the component at {lean}`(⊥ : EInt) ≤ ⊤` of
the morphism of spectral objects induced by $`f : X \longrightarrow X'` corresponds to
{lean}`(H.shift n).map f`. -/
@[reassoc]
lemma abutmentMapHomologicalFunctorSpectralObjectIso_hom_naturality {X X' : C}
    (f : X ⟶ X') (n : ℤ) :
    (((SpectralObject.mapHomologicalFunctorFunctor H EInt).map
        (t.spectralObjectFunctor.map f)).hom n).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (t.abutmentMapHomologicalFunctorSpectralObjectIso H X' n).hom =
      (t.abutmentMapHomologicalFunctorSpectralObjectIso H X n).hom ≫ (H.shift n).map f := by
  dsimp only [abutmentMapHomologicalFunctorSpectralObjectIso, eqToIso.hom]
  rw [mapHomologicalFunctorFunctor_map_spectralObjectFunctor_map_hom_app_mk₁,
    Functor.congr_hom t.eTruncGE_obj_bot, Functor.congr_hom t.eTruncLT_obj_top]
  simp only [Functor.id_map, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact Category.comp_id _

/-- Through the identification of the abutment with {lean}`(H.shift n).obj X`, the map
$`H^n(\bot \le b) \longrightarrow H^n(\bot \le \top)` of the spectral object of the truncations of
{lean}`X` is the value of {lean}`H.shift n` on $`\tau_{<b} X \longrightarrow X`. -/
@[reassoc]
lemma mapHomologicalFunctor_spectralObject_H_map_twoδ₂Toδ₁_comp_abutmentIso_hom (X : C)
    (n b : ℤ) :
    (((t.spectralObject X).mapHomologicalFunctor H).H n).map
        (ComposableArrows.twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ b))
          (homOfLE (le_top : (b : EInt) ≤ ⊤)) (homOfLE bot_le) (Subsingleton.elim _ _)) ≫
      (t.abutmentMapHomologicalFunctorSpectralObjectIso H X n).hom =
    (H.shift n).map ((t.truncLTι b).app X) := by
  dsimp only [abutmentMapHomologicalFunctorSpectralObjectIso, eqToIso.hom]
  rw [eqToHom_refl, Category.comp_id]
  rw [mapHomologicalFunctor_spectralObject_H_map]
  congr 1
  simp [ω₁_map]

end CategoryTheory.Triangulated.TStructure
