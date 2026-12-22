/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.SpectralObject
public import TauCeti.Algebra.Homology.SpectralObject.Edge
public import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectral sequence of a homological functor on a right derived functor

Let $`F : C \to D` be an additive functor between abelian categories with K-injective replacements,
and $`H : D(D) \to A` a homological functor with a shift sequence. For an object $`X` of $`C`, apply
$`H` to the truncations of $`RF(X[0])` for the canonical t-structure. The resulting spectral object
is functorial in $`X`. When $`H` vanishes on $`D^{\ge1}` it is first quadrant, since $`RF(X[0])`
lies in $`D^{\ge0}`, and its spectral sequence strongly converges to the filtration of the abutment
defined by the truncations of $`RF(X[0])`. Its page-two terms are
$`E_2^{p,q} = \operatorname{shift}(H, p)(R^qF(X)[0])`, which a given identification of
{name}`DerivedCategory.singleFunctor` $`D` in degree $`0` followed by
{name}`CategoryTheory.Functor.shift` of $`H` at $`p` with $`\Phi` turns into $`\Phi(R^qF(X))`,
naturally in $`X`. Its abutment in degree $`n` is $`\operatorname{shift}(H, n)(RF(X[0]))`, which a
given identification of {name}`DerivedCategory.singleFunctor` $`C` in degree $`0` followed by $`RF`
and by {name}`CategoryTheory.Functor.shift` of $`H` at $`n` with $`\Psi` turns into $`\Psi(X)`,
naturally in $`X`.

The Leray spectral sequence ($`H` hypercohomology, $`F` a direct image of sheaves) and the
spectral sequence of a composite of right derived functors ($`H = H^0 \circ RG`) are instances.

## Main definitions and results

* {forward}`CategoryTheory.Functor.rightDerivedSpectralObject`: the spectral object, functorial in
  $`X` through {forward}`CategoryTheory.Functor.rightDerivedSpectralObjectFunctor`.
* {forward}`CategoryTheory.Functor.isFirstQuadrant_rightDerivedSpectralObject`: it is first quadrant
  when $`H` vanishes on $`D^{\ge1}`.
* {forward}`CategoryTheory.Functor.rightDerivedSpectralSequence`: its spectral sequence, with
  {forward (full := CategoryTheory.Functor.rightDerivedSpectralSequenceStrongConvergence)}`rightDerivedSpectralSequenceStrongConvergence`
  when it is first quadrant.
* {forward}`CategoryTheory.Functor.rightDerivedSpectralSequenceSecondPageXIso`: the page-two terms
  $`\Phi(R^qF(X))`, with their naturality in $`X`.
* {forward}`CategoryTheory.Functor.rightDerivedSpectralObjectAbutmentIso`: the abutment in degree
  $`n` is $`\Psi(X)`, with its naturality in $`X`.
* {forward (full := CategoryTheory.Functor.map_toRightDerivedZero_app_comp_rightDerivedSpectralSequenceSecondPageXIso_inv_comp)}`map_toRightDerivedZero_app_comp_rightDerivedSpectralSequenceSecondPageXIso_inv_comp`:
  the edge morphism
  $`E_2^{n,0} \twoheadrightarrow E_{\infty}^{n,0} \hookrightarrow \operatorname{shift}(H, n)(RF(X[0]))`
  from the bottom row, read through $`\Phi(F(X)) \longrightarrow \Phi(R^0F(X)) \cong E_2^{n,0}`, is
  {name}`CategoryTheory.Functor.shift` of $`H` at $`n` applied to the comparison
  $`F(X)[0] \longrightarrow RF(X[0])`.
* {forward}`CategoryTheory.Functor.isZero_rightDerivedSpectralSequence_page_two_X`: when the
  spectral object is first quadrant, $`E_2^{p,q}` vanishes when $`R^qF(X)` does. So the spectral
  sequence collapses onto its bottom row when the $`R^qF(X)` vanish for $`q > 0`: it degenerates at
  $`E_2` ({forward}`CategoryTheory.Functor.rightDerivedSpectralSequence_degeneratesAt_two`), and in
  total degree $`n` both halves of the edge morphism
  $`E_2^{n,0} \twoheadrightarrow E_{\infty}^{n,0} \hookrightarrow \operatorname{shift}(H, n)(RF(X[0]))`
  are isomorphisms as soon as $`R^qF(X) = 0` for $`0 < q \le n`
  ({forward}`CategoryTheory.Functor.isIso_rightDerivedSpectralObject_spectralSequencePageXToEInfty`,
  which only needs $`0 < q < n`, and
  {forward}`CategoryTheory.Functor.isIso_rightDerivedSpectralObject_EInftyToAbutment`).
-/

public section

open CategoryTheory DerivedCategory Triangulated Abelian.SpectralObject Limits

universe w w' v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  [HasDerivedCategory.{w} C] [TauCeti.HasKInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  {A : Type*} [Category* A] [Abelian A]
  (F : C ⥤ D) [F.Additive] (H : DerivedCategory D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]

/-- The spectral object of the truncations of $`RF(X[0])` under a homological functor {name}`H`, as
a functor of $`X`. -/
noncomputable abbrev rightDerivedSpectralObjectFunctor : C ⥤ Abelian.SpectralObject A EInt :=
  singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ TStructure.t.spectralObjectFunctor ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor H EInt

/-- The spectral object of the truncations of $`RF(X[0])` under a homological functor {name}`H`. -/
noncomputable abbrev rightDerivedSpectralObject (X : C) : Abelian.SpectralObject A EInt :=
  (F.rightDerivedSpectralObjectFunctor H).obj X

/-- The spectral object of the truncations of $`RF(X[0])` under {name}`H` is first quadrant when
{name}`H` vanishes on $`D^{\ge1}`, as $`RF(X[0])` lies in $`D^{\ge0}`. -/
lemma isFirstQuadrant_rightDerivedSpectralObject
    (hH : ∀ Y : DerivedCategory D, TStructure.t.IsGE Y 1 → IsZero (H.obj Y)) (X : C) :
    (F.rightDerivedSpectralObject H X).IsFirstQuadrant := by
  have : TStructure.t.IsGE (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) 0 :=
    F.isGE_rightDerivedFunctor_obj_singleFunctor_obj X
  exact TStructure.t.isFirstQuadrant_mapHomologicalFunctor_spectralObject _ hH _

/-- The cohomological spectral sequence of the truncations of $`RF(X[0])` under {name}`H`. -/
noncomputable abbrev rightDerivedSpectralSequence (X : C) :=
  (F.rightDerivedSpectralObject H X).spectralSequence coreE₂Cohomological

/-- When it is first quadrant, the spectral sequence of the truncations of $`RF(X[0])` under
{name}`H` strongly converges in every total degree to the finite filtration of
$`\operatorname{shift}(H, n)(RF(X[0]))` defined by the truncations of $`RF(X[0])`. -/
noncomputable def rightDerivedSpectralSequenceStrongConvergence (X : C)
    [(F.rightDerivedSpectralObject H X).IsFirstQuadrant] :
    (F.rightDerivedSpectralSequence H X).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      (F.rightDerivedSpectralObject H X).filteredAbutment :=
  (F.rightDerivedSpectralObject H X).strongConvergenceOfHasConvergenceBounds Set.univ
    (fun n _ ↦ ⟨min 0 (n + 1), n + 1,
      (F.rightDerivedSpectralObject H X).hasConvergenceBounds_of_isFirstQuadrant n⟩)

variable {H} {Φ : D ⥤ A}

/-- The degree $`p, q` term on page $`2` of the spectral sequence of the truncations of $`RF(X[0])`
under {name}`H` is $`\Phi(R^qF(X))`, for an identification {lean}`e` of {lean}`H.shift (p : ℤ)` on
objects in degree $`0` with {lean}`Φ`. -/
noncomputable def rightDerivedSpectralSequenceSecondPageXIso (X : C) (p q : ℕ)
    (e : singleFunctor D 0 ⋙ H.shift (p : ℤ) ≅ Φ) :
    ((F.rightDerivedSpectralSequence H X).page 2).X (p, q) ≅ Φ.obj ((F.rightDerived q).obj X) :=
  spectralSequenceFirstPageXIso H _ p q ≪≫
    (H.shift (p : ℤ)).mapIso
      ((singleFunctor D 0).mapIso ((F.rightDerivedFunctorHomologyIso q).app X)) ≪≫
    e.app _

/-- The page-two identification is the page-two term of the truncation spectral object, followed
by the identification of the cohomology of $`RF(X[0])` with the classical right derived functor
and by {lean}`e`. -/
lemma rightDerivedSpectralSequenceSecondPageXIso_hom (X : C) (p q : ℕ)
    (e : singleFunctor D 0 ⋙ H.shift (p : ℤ) ≅ Φ) :
    (F.rightDerivedSpectralSequenceSecondPageXIso X p q e).hom =
      (spectralSequenceFirstPageXIso H (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X))
          p q).hom ≫
        (H.shift (p : ℤ)).map
          ((singleFunctor D 0).map ((F.rightDerivedFunctorHomologyIso q).hom.app X)) ≫
        e.hom.app _ := by
  rfl

/-- The page-two identification commutes with morphisms in {lean}`C`. -/
@[reassoc]
lemma rightDerivedSpectralSequenceSecondPageXIso_hom_naturality {X Y : C} (f : X ⟶ Y)
    (p q : ℕ) (e : singleFunctor D 0 ⋙ H.shift (p : ℤ) ≅ Φ) :
    spectralSequencePageXMap coreE₂Cohomological
        ((F.rightDerivedSpectralObjectFunctor H).map f) 2 le_rfl (p, q) ≫
        (F.rightDerivedSpectralSequenceSecondPageXIso Y p q e).hom =
      (F.rightDerivedSpectralSequenceSecondPageXIso X p q e).hom ≫
        Φ.map ((F.rightDerived q).map f) := by
  have hpage := spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom H
    (F.rightDerivedFunctor.map ((singleFunctor C 0).map f)) (p : ℤ) (q : ℤ)
  have hcoh := congrArg (H.shift (p : ℤ)).map
    (congrArg (singleFunctor D 0).map ((F.rightDerivedFunctorHomologyIso q).hom.naturality f))
  have he := e.hom.naturality ((F.rightDerived q).map f)
  simp only [Functor.comp_map, Functor.map_comp] at hcoh he
  simp only [rightDerivedSpectralSequenceSecondPageXIso_hom, rightDerivedSpectralObjectFunctor,
    Functor.comp_map, Category.assoc]
  rw [reassoc_of% hpage, reassoc_of% hcoh, he]

variable {Ψ : C ⥤ A}

/-- The abutment in degree {lean}`n` of the spectral object of the truncations of $`RF(X[0])` under
{name}`H` is $`\Psi(X)`, for an identification {lean}`e` of
$`X \mapsto \operatorname{shift}(H, n)(RF(X[0]))` with {name}`Ψ`. -/
noncomputable def rightDerivedSpectralObjectAbutmentIso (X : C) (n : ℕ)
    (e : singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ H.shift (n : ℤ) ≅ Ψ) :
    (F.rightDerivedSpectralObject H X).abutment n ≅ Ψ.obj X :=
  TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso H _ n ≪≫ e.app X

omit [HasInjectiveResolutions C] in
/-- The abutment identification is the identification of the abutment of the truncation spectral
object with $`\operatorname{shift}(H, n)(RF(X[0]))`, followed by {lean}`e`. -/
lemma rightDerivedSpectralObjectAbutmentIso_hom (X : C) (n : ℕ)
    (e : singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ H.shift (n : ℤ) ≅ Ψ) :
    (F.rightDerivedSpectralObjectAbutmentIso X n e).hom =
      (TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso H
          (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) n).hom ≫ e.hom.app X := by
  rfl

omit [HasInjectiveResolutions C] in
/-- The abutment identification commutes with morphisms in {lean}`C`. -/
@[reassoc]
lemma rightDerivedSpectralObjectAbutmentIso_hom_naturality {X Y : C} (f : X ⟶ Y) (n : ℕ)
    (e : singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ H.shift (n : ℤ) ≅ Ψ) :
    (((F.rightDerivedSpectralObjectFunctor H).map f).hom (n : ℤ)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (F.rightDerivedSpectralObjectAbutmentIso Y n e).hom =
    (F.rightDerivedSpectralObjectAbutmentIso X n e).hom ≫ Ψ.map f := by
  have h₁ := TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso_hom_naturality H
    (F.rightDerivedFunctor.map ((singleFunctor C 0).map f)) (n : ℤ)
  have h₂ := e.hom.naturality f
  simp only [Functor.comp_map] at h₂
  simp only [rightDerivedSpectralObjectAbutmentIso_hom, rightDerivedSpectralObjectFunctor,
    Functor.comp_map, Category.assoc]
  rw [reassoc_of% h₁, h₂]

section Edge

attribute [local instance] isGE_rightDerivedFunctor_obj_singleFunctor_obj

/-- The map
$`F(X)[0] \longrightarrow R^0F(X)[0] \cong H^0(RF(X[0]))[0] \cong \tau_{\ge 0} \tau_{<1} RF(X[0]) \cong \tau_{<1} RF(X[0])`,
followed by $`\tau_{<1} RF(X[0]) \longrightarrow RF(X[0])`, is the comparison
$`F(X)[0] \longrightarrow RF(X[0])`. -/
private lemma singleFunctor_map_comp_truncLTι (X : C) :
    (singleFunctor D 0).map
        (F.toRightDerivedZero.app X ≫ (F.rightDerivedFunctorHomologyIso 0).inv.app X) ≫
      (truncGETruncLTIsoSingleFunctor
        (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) 0).inv ≫
      CategoryTheory.inv ((TStructure.t.truncGEπ 0).app
        ((TStructure.t.truncLT 1).obj (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)))) ≫
      (TStructure.t.truncLTι 1).app (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) =
    (F.rightDerivedFunctorSingleUnit 0).app X := by
  let u := (F.rightDerivedFunctorSingleUnit 0).app X
  have : TStructure.t.IsLE ((F ⋙ singleFunctor D 0).obj X) 0 :=
    inferInstanceAs (((singleFunctor D 0).obj (F.obj X)).IsLE 0)
  have hE : (singleFunctor D 0).map
      (F.toRightDerivedZero.app X ≫ (F.rightDerivedFunctorHomologyIso 0).inv.app X) =
      TStructure.t.liftTruncLT u 0 1 (by simp) ≫
        (TStructure.t.truncGEπ 0).app
          ((TStructure.t.truncLT 1).obj (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X))) ≫
        (truncGETruncLTIsoSingleFunctor
          (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) 0).hom := by
    -- Both are morphisms from `F(X)[0]`, which is `≤ 0`, to an object placed in degree `0`, so
    -- they are determined by the maps they induce on `H⁰`.
    apply hom_ext_of_isLE
    rw [← cancel_mono ((singleFunctorCompHomologyFunctorIso D 0).hom.app _)]
    have h := (singleFunctorCompHomologyFunctorIso D 0).hom.naturality
      (F.toRightDerivedZero.app X ≫ (F.rightDerivedFunctorHomologyIso 0).inv.app X)
    simp only [Functor.comp_map, Functor.id_map] at h
    rw [h, toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit]
    simp only [Category.assoc, Iso.hom_inv_id_app, Functor.map_comp]
    -- `erw` identifies the cohomology objects `H⁰(RF(X[0]))` written through `(0 : ℕ)` and
    -- `(0 : ℤ)`, and the truncation `τ_{<0+1}` with `τ_{<1}`.
    erw [homologyFunctor_map_truncGETruncLTIsoSingleFunctor_hom,
      homologyFunctor_map_truncGEπ_app_comp_homologyTruncGETruncLTIso_hom, ← Functor.map_comp,
      TStructure.t.liftTruncLT_ι, Iso.hom_inv_id_app_assoc, Category.comp_id]
  rw [hE]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
  exact TStructure.t.liftTruncLT_ι u 0 1 _

/-- *The bottom edge morphism of the spectral sequence of a right derived functor.* In total degree
{lean}`n`, the edge morphism
$`E_2^{n,0} \twoheadrightarrow E_{\infty}^{n,0} \hookrightarrow \operatorname{shift}(H, n)(RF(X[0]))`
from the bottom row, from which all outgoing differentials vanish since $`RF(X[0])` lies in
$`D^{\ge0}`, read through the identification
$`\Phi(F(X)) \longrightarrow \Phi(R^0F(X)) \cong E_2^{n,0}` given by $`F(X) \longrightarrow R^0F(X)`
and by {name}`rightDerivedSpectralSequenceSecondPageXIso`, and through the identification of the
abutment with $`\Psi(X)`, is {name}`CategoryTheory.Functor.shift` of $`H` at $`n` applied to the
comparison $`F(X)[0] \longrightarrow RF(X[0])`. -/
theorem map_toRightDerivedZero_app_comp_rightDerivedSpectralSequenceSecondPageXIso_inv_comp
    (X : C) (n : ℕ) (e : singleFunctor D 0 ⋙ H.shift (n : ℤ) ≅ Φ)
    (eΨ : singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ H.shift (n : ℤ) ≅ Ψ) :
    Φ.map (F.toRightDerivedZero.app X) ≫
      (F.rightDerivedSpectralSequenceSecondPageXIso X n 0 e).inv ≫
      (F.rightDerivedSpectralObject H X).spectralSequencePageXToEInfty 2 le_rfl
        ((n : ℤ), ((0 : ℕ) : ℤ)) n rfl
        (TStructure.t.isZero_mapHomologicalFunctor_spectralObject_H_obj H _ (a := 0) _ _
          (by simp)) ≫
      (F.rightDerivedSpectralObject H X).EInftyToAbutment ((0 : ℕ) : ℤ) n
        (Abelian.SpectralObject.isZero_abutmentFiltration _
          (TStructure.t.isZero_mapHomologicalFunctor_spectralObject_H_obj H _ (a := 0) _ _
            le_rfl)) ≫
      (F.rightDerivedSpectralObjectAbutmentIso X n eΨ).hom =
    e.inv.app (F.obj X) ≫ (H.shift (n : ℤ)).map ((F.rightDerivedFunctorSingleUnit 0).app X) ≫
      eΨ.hom.app X := by
  have he := e.inv.naturality (F.toRightDerivedZero.app X)
  simp only [Functor.comp_map] at he
  rw [rightDerivedSpectralObjectAbutmentIso_hom]
  simp only [rightDerivedSpectralSequenceSecondPageXIso, Iso.trans_inv, Iso.app_inv,
    Functor.mapIso_inv, Category.assoc]
  rw [reassoc_of% he]
  congr 1
  -- The first page is that of the truncation spectral object at `(n, (0 : ℕ))`; `erw` matches
  -- it with the bottom row `(n, (0 : ℤ))` of `DerivedCategory.spectralSequenceFirstPageXIso`.
  erw [DerivedCategory.spectralSequenceFirstPageXIso_inv_comp_EInftyToAbutment_assoc]
  simp only [← Functor.map_comp_assoc]
  rw [F.singleFunctor_map_comp_truncLTι X]

end Edge

section FirstQuadrant

/-! ### Collapse onto the bottom row -/

variable (H) (X : C) [(F.rightDerivedSpectralObject H X).IsFirstQuadrant]

/-- *$`E_2^{p,q}` vanishes with $`R^qF(X)`.* When the spectral object of the truncations of
$`RF(X[0])` under {name}`H` is first quadrant, the term
$`E_2^{p,q} = \operatorname{shift}(H, p)(R^qF(X)[0])` of its spectral sequence vanishes when
$`R^qF(X)` does, for all integers {lean}`p` and {lean}`q`. For $`q < 0` the hypothesis is about
$`R^0F(X)`, through {name}`Int.toNat`, but then $`E_2^{p,q}` vanishes anyway. -/
lemma isZero_rightDerivedSpectralSequence_page_two_X (p q : ℤ)
    (h : IsZero ((F.rightDerived q.toNat).obj X)) :
    IsZero (((F.rightDerivedSpectralSequence H X).page 2).X (p, q)) := by
  by_cases hpq : p < 0 ∨ q < 0
  · exact (F.rightDerivedSpectralObject H X).isZero_spectralSequence_page_X_of_isFirstQuadrant 2
      le_rfl _ hpq
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by lia)
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by lia)
  rw [Int.toNat_natCast] at h
  exact ((singleFunctor D 0 ⋙ H.shift (p : ℤ)).map_isZero h).of_iso
    (F.rightDerivedSpectralSequenceSecondPageXIso X p q (Iso.refl _))

/-- *Degeneration at $`E_2`.* If $`R^qF(X)` vanishes for all $`q > 0`, the spectral sequence of the
truncations of $`RF(X[0])` under {name}`H`, when first quadrant, degenerates at $`E_2`: it is
concentrated on the bottom row, and all its differentials from the page $`2` on vanish. -/
theorem rightDerivedSpectralSequence_degeneratesAt_two
    (hF : ∀ q : ℕ, 0 < q → IsZero ((F.rightDerived q).obj X)) :
    (F.rightDerivedSpectralSequence H X).DegeneratesAt 2 :=
  (F.rightDerivedSpectralObject H X).spectralSequence_degeneratesAt_two_of_isFirstQuadrant
    fun pq hq ↦ F.isZero_rightDerivedSpectralSequence_page_two_X H X pq.1 pq.2 (hF _ (by lia))

/-- *No differential reaches $`E_2^{n,0}`.* If $`R^qF(X)` vanishes for $`0 < q < n`, the epimorphism
$`E_2^{n,0} \twoheadrightarrow E_{\infty}^{n,0}` of the spectral sequence of the truncations of
$`RF(X[0])` under {name}`H`, when first quadrant, is an isomorphism. -/
theorem isIso_rightDerivedSpectralObject_spectralSequencePageXToEInfty (n : ℕ)
    (hF : ∀ q : ℕ, 0 < q → q < n → IsZero ((F.rightDerived q).obj X)) :
    IsIso ((F.rightDerivedSpectralObject H X).spectralSequencePageXToEInfty 2 le_rfl ((n : ℤ), 0)
      n (add_zero _).symm ((F.rightDerivedSpectralObject H X).isZero₁_of_isFirstQuadrant _ _ _
        (by simp) _)) :=
  (F.rightDerivedSpectralObject H X).isIso_spectralSequencePageXToEInfty_of_isFirstQuadrant n
    fun q hq hqn ↦ F.isZero_rightDerivedSpectralSequence_page_two_X H X _ q
      (hF _ (by lia) (by lia))

/-- *$`E_{\infty}^{n,0}` is the whole abutment.* If $`R^qF(X)` vanishes for $`0 < q \le n`, the edge
map $`E_{\infty}^{n,0} \hookrightarrow \operatorname{shift}(H, n)(RF(X[0]))` from the bottom row of
the spectral sequence of the truncations of $`RF(X[0])` under {name}`H`, when first quadrant, into
its abutment is an isomorphism.
-/
theorem isIso_rightDerivedSpectralObject_EInftyToAbutment (n : ℕ)
    (hF : ∀ q : ℕ, 0 < q → q ≤ n → IsZero ((F.rightDerived q).obj X)) :
    IsIso ((F.rightDerivedSpectralObject H X).EInftyToAbutment 0 n
      ((F.rightDerivedSpectralObject H X).isZero_abutmentFiltration
        ((F.rightDerivedSpectralObject H X).isZero₁_of_isFirstQuadrant _ _ _ le_rfl _))) :=
  (F.rightDerivedSpectralObject H X).isIso_EInftyToAbutment_of_isFirstQuadrant n
    fun q hq hqn ↦ F.isZero_rightDerivedSpectralSequence_page_two_X H X _ q
      (hF _ (by lia) (by lia))

end FirstQuadrant

end CategoryTheory.Functor
