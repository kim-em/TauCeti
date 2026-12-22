/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.CategoryTheory.Generator.Preadditive
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Algebra.Homology.Single.Projective
public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms from a projective object placed in one degree

Let $`P` be a projective object of an abelian category $`C`, placed in degree $`n` of the derived
category. For every object $`M` of $`D(C)`, taking $`n`-th cohomology is a bijection
$`\operatorname{Hom}_{D(C)}(P[-n], M) \simeq \operatorname{Hom}_C(P, H^n(M))`
({forward}`DerivedCategory.homologyFunctor_map_bijective_of_projective`). No boundedness of $`M` is
needed: $`P` placed in one degree is K-projective, so every such morphism is a chain map, and a
chain map which vanishes on cohomology is null-homotopic since $`P` is projective
({name}`CochainComplex.nonempty_homotopy_zero_of_homologyMap_eq_zero`).

As a consequence, for a short exact sequence $`0 \to X_1 \to X_2 \to X_3 \to 0` in $`C` with $`X_1`
and $`X_2` projective, every morphism from $`X_3` placed in degree zero to every shift of $`M`
vanishes if and only if precomposition with $`X_1 \to X_2` is a bijection
$`\operatorname{Hom}(X_2, H^n(M)) \to \operatorname{Hom}(X_1, H^n(M))` for every $`n`
({forward}`CategoryTheory.ShortComplex.ShortExact.forall_singleFunctor_hom_eq_zero_iff`). This is
the form in which the projective dimension of $`X_3`, at most one, enters into derived completeness.

## Main results

* {forward}`DerivedCategory.homologyFunctor_map_bijective_of_projective`: for a projective $`P`,
  $`H^n` is a bijection from morphisms $`P[-n] \longrightarrow M` to morphisms
  $`P \longrightarrow H^n(M)`.
* {forward}`TauCeti.homFromProjectiveSingleAddEquiv`: the additive comparison with source $`P`, for
  arbitrary ordinary and derived hom universes.
* {forward}`DerivedCategory.isZero_of_isSeparator_of_forall_shift_projective_hom_eq_zero`:
  shifts of a projective separator detect zero objects.
* {forward}`CategoryTheory.ShortComplex.ShortExact.forall_singleFunctor_hom_eq_zero_iff`: the
  corresponding statement in $`D(C)` for a projective presentation of length one, in terms of the
  cohomology of $`M`.
-/

public section

open CategoryTheory Limits Pretriangulated ZeroObject

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open HomologicalComplex

/-- *Morphisms from a projective object placed in one degree.* For a projective object {lean}`P` of
{lean}`C`, every object {lean}`M` of $`D(C)` and every $`n : \mathbb{Z}`, taking {lean}`n`-th
cohomology is a bijection from morphisms $`P[-n] \longrightarrow M` to morphisms
$`H^n(P[-n]) \longrightarrow H^n(M)`, and $`H^n(P[-n]) \cong P`. -/
theorem homologyFunctor_map_bijective_of_projective (P : C) [Projective P]
    (M : DerivedCategory C) (n : ℤ) :
    Function.Bijective
      ((homologyFunctor C n).map : ((singleFunctor C n).obj P ⟶ M) → _) := by
  let H := homologyFunctor C n
  let K := (CochainComplex.singleFunctor C n).obj P
  have := CochainComplex.isKProjective_of_projective K n
  obtain ⟨L, ⟨e⟩⟩ : ∃ L, Nonempty (Q.obj L ≅ M) := ⟨_, ⟨Q.objObjPreimageIso M⟩⟩
  let η := homologyFunctorFactors C n
  -- The case of `Q.obj L`, by comparison with the cohomology of chain maps.
  have key : Function.Bijective (H.map : (Q.obj K ⟶ Q.obj L) → _) := by
    refine ⟨fun φ₁ φ₂ hφ ↦ ?_, fun ψ ↦ ?_⟩
    · rw [← sub_eq_zero]
      obtain ⟨g, hg⟩ := CochainComplex.IsKProjective.Q_map_surjective K L (φ₁ - φ₂)
      rw [← hg]
      obtain ⟨ho⟩ := CochainComplex.nonempty_homotopy_zero_of_homologyMap_eq_zero g (by
        have h := homologyFunctorFactors_hom_naturality g n
        rw [hg, H.map_sub, hφ, sub_self, zero_comp] at h
        exact (Iso.cancel_iso_hom_left ((homologyFunctorFactors C n).app K) _ _).1
          (h.symm.trans comp_zero.symm))
      exact (Q_map_eq_of_homotopy C ho).trans (Q.map_zero _ _)
    · obtain ⟨g, hg⟩ := CochainComplex.exists_homologyMap_eq_of_projective (L := L) (n := n)
        ((singleObjHomologySelfIso _ n P).inv ≫ η.inv.app K ≫ ψ ≫ η.hom.app L)
      refine ⟨Q.map g, ?_⟩
      have h := homologyFunctorFactors_hom_naturality g n
      rw [hg, Iso.hom_inv_id_assoc] at h
      rw [← cancel_mono (η.hom.app L), h]
      exact (homologyFunctorFactors C n).hom_inv_id_app_assoc _ _
  have h : (H.map : ((singleFunctor C n).obj P ⟶ M) → _) =
      (fun ψ ↦ ψ ≫ (H.mapIso e).hom) ∘ H.map ∘ fun φ ↦ φ ≫ e.symm.hom := by
    funext φ
    simp only [Function.comp_apply, Functor.mapIso_hom, Iso.symm_hom, ← H.map_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  exact ((H.mapIso e).homToEquiv.bijective.comp key).comp e.symm.homToEquiv.bijective

end DerivedCategory

namespace TauCeti

open DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Taking cohomology identifies morphisms from a projective stalk with morphisms from the
original projective object, as additive groups, independently of the two hom universes. -/
noncomputable def homFromProjectiveSingleAddEquiv (P : C) [Projective P]
    (M : DerivedCategory C) (n : ℤ) :
    ((singleFunctor C n).obj P ⟶ M) ≃+ (P ⟶ (homologyFunctor C n).obj M) :=
  AddEquiv.ofBijective
    ((Preadditive.leftComp _ ((singleFunctorCompHomologyFunctorIso C n).inv.app P)).comp
      (homologyFunctor C n).mapAddHom)
    (((singleFunctorCompHomologyFunctorIso C n).app P).homFromEquiv.bijective.comp
      (homologyFunctor_map_bijective_of_projective P M n))

/-- The projective-stalk comparison is the cohomology map preceded by the stalk identification. -/
@[simp]
lemma homFromProjectiveSingleAddEquiv_apply (P : C) [Projective P]
    (M : DerivedCategory C) (n : ℤ) (f : (singleFunctor C n).obj P ⟶ M) :
    homFromProjectiveSingleAddEquiv P M n f =
      (singleFunctorCompHomologyFunctorIso C n).inv.app P ≫ (homologyFunctor C n).map f := by
  simp [homFromProjectiveSingleAddEquiv, Preadditive.leftComp]

end TauCeti

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The shifts of a projective separator placed in degree zero detect zero objects in the
unbounded derived category. -/
lemma isZero_of_isSeparator_of_forall_shift_projective_hom_eq_zero (E : DerivedCategory C)
    (P : C) [Projective P] (hP : IsSeparator P)
    (h : ∀ (k : ℤ) (f : ((singleFunctor C 0).obj P)⟦k⟧ ⟶ E), f = 0) : IsZero E := by
  have hH (n : ℤ) : IsZero ((homologyFunctor C n).obj E) := by
    have hz (f : (singleFunctor C n).obj P ⟶ E) : f = 0 := by
      let s := ((singleFunctors C).shiftIso (-n) n 0 (by omega)).app P
      exact (cancel_epi s.hom).1 (by simpa using h (-n) (s.hom ≫ f))
    have : Subsingleton (P ⟶ (homologyFunctor C n).obj E) :=
      (TauCeti.homFromProjectiveSingleAddEquiv P E n).toEquiv.subsingleton_congr.mp
        (subsingleton_of_forall_eq 0 hz)
    apply (IsZero.iff_id_eq_zero _).2
    exact (Preadditive.isSeparator_iff P).1 hP (𝟙 _) (fun _ ↦ Subsingleton.elim _ _)
  exact (isZero_iff_forall_isZero_homologyFunctor_obj E).2 hH

end DerivedCategory

namespace CategoryTheory.ShortComplex.ShortExact

open DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- For a short exact sequence $`0 \to X_1 \to X_2 \to X_3 \to 0` with {name}`X₁` and {name}`X₂`
projective and an object {lean}`M` of $`D(C)`, every morphism from {name}`X₃` placed in degree zero
to every shift of {lean}`M` vanishes if and only if precomposition with $`X_1 \to X_2` is a
bijection $`\operatorname{Hom}(X_2, H^n(M)) \to \operatorname{Hom}(X_1, H^n(M))` for every $`n`. -/
theorem forall_singleFunctor_hom_eq_zero_iff {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₁] [Projective S.X₂] (M : DerivedCategory C) :
    (∀ (n : ℤ) (φ : (singleFunctor C 0).obj S.X₃ ⟶ M⟦n⟧), φ = 0) ↔
      ∀ n : ℤ, Function.Bijective
        fun g : S.X₂ ⟶ (DerivedCategory.homologyFunctor C n).obj M ↦ S.f ≫ g := by
  refine (forall_hom_shift_eq_zero_iff hS.singleTriangle_distinguished M).trans
    (forall_congr' fun n ↦ ?_)
  let ε := singleFunctorCompHomologyFunctorIso C 0
  -- Under `H⁰`, precomposition with `X₁[0] ⟶ X₂[0]` is precomposition with `X₁ ⟶ X₂`.
  let Φ (X : C) [Projective X] := TauCeti.homFromProjectiveSingleAddEquiv X (M⟦n⟧) 0
  have hΦ (X : C) [Projective X] : Function.Bijective (Φ X) := (Φ X).bijective
  have hcomm : Φ S.X₁ ∘ (fun g ↦ (singleFunctor C 0).map S.f ≫ g) =
      (fun g ↦ S.f ≫ g) ∘ Φ S.X₂ := by
    ext g
    simp only [Function.comp_apply, Φ, TauCeti.homFromProjectiveSingleAddEquiv_apply,
      Functor.map_comp]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact (ε.inv.naturality S.f).symm
  -- `H⁰(M⟦n⟧)` is `Hⁿ(M)`, and postcomposition with this isomorphism commutes with
  -- precomposition with `X₁ ⟶ X₂`.
  let e : (DerivedCategory.homologyFunctor C 0).obj (M⟦n⟧) ≅
      (DerivedCategory.homologyFunctor C n).obj M :=
    ((DerivedCategory.homologyFunctor C 0).isoShiftZero ℤ).symm.app _ ≪≫
      ((DerivedCategory.homologyFunctor C 0).shiftIso n 0 n (add_zero n)).app M
  have he (X : C) : Function.Bijective fun g : X ⟶ _ ↦ g ≫ e.hom :=
    ⟨fun _ _ h ↦ (cancel_mono e.hom).1 h, fun f ↦ ⟨f ≫ e.inv, by simp⟩⟩
  have hcomm' : (fun g : S.X₁ ⟶ _ ↦ g ≫ e.hom) ∘ (fun g : S.X₂ ⟶ _ ↦ S.f ≫ g) =
      (fun g ↦ S.f ≫ g) ∘ fun g : S.X₂ ⟶ _ ↦ g ≫ e.hom := by
    ext g
    simp
  dsimp only [singleTriangle_obj₂, singleTriangle_mor₁]
  rw [← Function.Bijective.of_comp_iff' (hΦ S.X₁), hcomm,
    Function.Bijective.of_comp_iff _ (hΦ S.X₂), ← Function.Bijective.of_comp_iff' (he S.X₁),
    hcomm', Function.Bijective.of_comp_iff _ (he S.X₂)]

end CategoryTheory.ShortComplex.ShortExact
