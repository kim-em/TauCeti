/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Plus.SingleTriangle
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Homology
public import TauCeti.CategoryTheory.Abelian.RightDerived
import scripts.DocRoles

set_option doc.verso true

/-!
# The long exact sequence of right derived functors

Let $`F \colon C \to D` be an additive functor between abelian categories, where $`C` has enough
injectives. Mathlib's classical right derived functors $`R^nF`
({name}`CategoryTheory.Functor.rightDerived`) are defined by applying $`F` to chosen injective
resolutions, and they come with no connecting morphisms. This file constructs, for a short exact
sequence $`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` in $`C`,
the connecting morphisms $`R^nF(X_3) \longrightarrow R^{n+1}F(X_1)`
({forward}`CategoryTheory.Functor.rightDerivedδ`), and shows that they make

$`0 \longrightarrow R^0F(X_1) \longrightarrow \cdots \longrightarrow R^nF(X_1) \longrightarrow R^nF(X_2) \longrightarrow R^nF(X_3) \longrightarrow R^{n+1}F(X_1) \longrightarrow R^{n+1}F(X_2) \longrightarrow \cdots`

a long exact sequence ({forward}`CategoryTheory.Functor.rightDerived_exact₁`,
{forward}`CategoryTheory.Functor.rightDerived_exact₂` and
{forward}`CategoryTheory.Functor.rightDerived_exact₃`), natural in morphisms of short exact
sequences ({forward}`CategoryTheory.Functor.rightDerivedδ_naturality`). At its left end, $`R^0F`
preserves monomorphisms
({forward}`CategoryTheory.Functor.preservesMonomorphisms_rightDerived_zero`), even when $`F` does
not: in the bounded below derived category, $`RF^+(X[0])` has no cohomology in negative degrees
({name}`CategoryTheory.Functor.isGE_rightDerivedFunctorPlus_obj_singleFunctor_obj`). As a
consequence of the long exact sequence, a left exact functor sends a short exact sequence with
$`R^1F(X_1) = 0` to a short exact sequence
({forward}`CategoryTheory.Functor.shortExact_map_of_isZero_rightDerived_one`).

The construction goes through Mathlib's bounded below right derived functor
$`RF^+ : D^+(C) \to D^+(D)` ({name}`CategoryTheory.Functor.rightDerivedFunctorPlus`), between
bounded below derived categories ({name}`DerivedCategory.Plus`),
which needs only enough injectives, and whose cohomology on an object placed in degree $`0` is the
classical right derived functor ({name}`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso`).
A short exact sequence gives a distinguished triangle of single complexes in $`D^+(C)`
({name}`CategoryTheory.ShortComplex.ShortExact.plusSingleTriangle`), the triangulated functor
$`RF^+` preserves it, and the connecting morphism is that of the long exact cohomology sequence of
the image triangle
({forward}`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso_hom_app_comp_rightDerivedδ`).
The connecting morphisms are defined with Mathlib's standard construction of derived categories
({name}`HasDerivedCategory.standard`); apart from that comparison lemma, the statements involve no
derived category.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge University Press, 1994,
  Section 2.5 (right derived functors form a cohomological δ-functor) and Section 10.5 (total
  derived functors on derived categories).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Functor Pretriangulated

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

namespace CategoryTheory.Functor

section

/- The connecting morphisms are defined with Mathlib's standard construction of derived
categories. Only the comparison lemma
`rightDerivedFunctorPlusHomologyIso_hom_app_comp_rightDerivedδ` mentions derived categories; the
other statements are about the classical right derived functors alone. -/
attribute [local instance] HasDerivedCategory.standard

variable {S : ShortComplex C} (hS : S.ShortExact)

private lemma mapTriangle_obj_plusSingleTriangle_distinguished :
    F.rightDerivedFunctorPlus.mapTriangle.obj hS.plusSingleTriangle ∈ distTriang _ :=
  F.rightDerivedFunctorPlus.map_distinguished _ hS.plusSingleTriangle_distinguished

/-- The connecting morphism of the long exact cohomology sequence of the image under $`RF^+` of the
triangle of single complexes of a short exact sequence, with source and target written as values
of {lean}`fun n => Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n`.

This typechecks because Mathlib's shift sequence on {lean}`Plus.homologyFunctor D 0` is that of
{lean}`Plus.ι ⋙ DerivedCategory.homologyFunctor D 0`, whose $`n`th shift is by definition
{lean}`fun n => Plus.ι ⋙ DerivedCategory.homologyFunctor D n`, that is
{lean}`fun n => Plus.homologyFunctor D n`. The lemmas below use this definitional equality to read
the exactness and naturality statements of {name}`Functor.homologySequenceδ` in terms of
{lean}`fun n => Plus.homologyFunctor D n`. -/
private def plusHomologyδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n₀).obj S.X₃ ⟶
      (Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n₁).obj
        S.X₁ :=
  (Plus.homologyFunctor D 0).homologySequenceδ
    (F.rightDerivedFunctorPlus.mapTriangle.obj hS.plusSingleTriangle) n₀ n₁ (by lia)

/-- The connecting morphism $`R^nF(X_3) \longrightarrow R^{n+1}F(X_1)` of the long exact sequence of
right derived functors attached to a short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0`. It is defined
with Mathlib's standard construction of derived categories ({name}`HasDerivedCategory.standard`). -/
def rightDerivedδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁ := by lia) :
    (F.rightDerived n₀).obj S.X₃ ⟶ (F.rightDerived n₁).obj S.X₁ :=
  (F.rightDerivedFunctorPlusHomologyIso n₀).inv.app S.X₃ ≫ F.plusHomologyδ hS n₀ n₁ h ≫
    (F.rightDerivedFunctorPlusHomologyIso n₁).hom.app S.X₁

/-- Through the identifications $`H^n(RF^+(X[0])) \cong R^nF(X)` for Mathlib's standard derived
categories, the connecting morphism of the long exact sequence of right derived functors is the
connecting morphism of the long exact cohomology sequence of the distinguished triangle obtained by
applying $`RF^+` to the triangle of single complexes of the short exact sequence. -/
@[reassoc]
lemma rightDerivedFunctorPlusHomologyIso_hom_app_comp_rightDerivedδ (n₀ n₁ : ℕ)
    (h : n₀ + 1 = n₁) :
    (F.rightDerivedFunctorPlusHomologyIso n₀).hom.app S.X₃ ≫ F.rightDerivedδ hS n₀ n₁ h =
      (Plus.homologyFunctor D 0).homologySequenceδ
        (F.rightDerivedFunctorPlus.mapTriangle.obj hS.plusSingleTriangle) n₀ n₁ (by lia) ≫
      (F.rightDerivedFunctorPlusHomologyIso n₁).hom.app S.X₁ := by
  rw [rightDerivedδ, Iso.hom_inv_id_app_assoc]
  -- `plusHomologyδ` is `homologySequenceδ` with its source and target written as values of
  -- `Plus.homologyFunctor D n`, which is by definition the `n`th shift of
  -- `Plus.homologyFunctor D 0`.
  rfl

/-- The composite $`R^nF(X_3) \longrightarrow R^{n+1}F(X_1) \longrightarrow R^{n+1}F(X_2)` vanishes.
-/
@[reassoc (attr := simp)]
lemma rightDerivedδ_comp (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    F.rightDerivedδ hS n₀ n₁ h ≫ (F.rightDerived n₁).map S.f = 0 := by
  have key : F.plusHomologyδ hS n₀ n₁ h ≫ (Plus.homologyFunctor D n₁).map
      (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map S.f)) = 0 :=
    (Plus.homologyFunctor D 0).homologySequenceδ_comp _
      (F.mapTriangle_obj_plusSingleTriangle_distinguished hS) _ _ _
  simp [rightDerivedδ, ← NatTrans.naturality, reassoc_of% key]

/-- The composite $`R^nF(X_2) \longrightarrow R^nF(X_3) \longrightarrow R^{n+1}F(X_1)` vanishes. -/
@[reassoc (attr := simp)]
lemma comp_rightDerivedδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (F.rightDerived n₀).map S.g ≫ F.rightDerivedδ hS n₀ n₁ h = 0 := by
  have key : (Plus.homologyFunctor D n₀).map
      (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map S.g)) ≫
        F.plusHomologyδ hS n₀ n₁ h = 0 :=
    (Plus.homologyFunctor D 0).comp_homologySequenceδ _
      (F.mapTriangle_obj_plusSingleTriangle_distinguished hS) _ _ _
  rw [← cancel_epi ((F.rightDerivedFunctorPlusHomologyIso n₀).hom.app S.X₂)]
  simp [rightDerivedδ, ← NatTrans.naturality_assoc, reassoc_of% key]

/-- Exactness of $`R^nF(X_2) \longrightarrow R^nF(X_3) \longrightarrow R^{n+1}F(X_1)`. -/
lemma rightDerived_exact₃ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (ShortComplex.mk _ _ (F.comp_rightDerivedδ hS n₀ n₁ h)).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk ((F.rightDerivedFunctorPlusHomologyIso n₀).app S.X₂)
      ((F.rightDerivedFunctorPlusHomologyIso n₀).app S.X₃)
      ((F.rightDerivedFunctorPlusHomologyIso n₁).app S.X₁)
      ((F.rightDerivedFunctorPlusHomologyIso n₀).hom.naturality S.g).symm
      (F.rightDerivedFunctorPlusHomologyIso_hom_app_comp_rightDerivedδ hS n₀ n₁ h))
    ((Plus.homologyFunctor D 0).homologySequence_exact₃ _
      (F.mapTriangle_obj_plusSingleTriangle_distinguished hS) n₀ n₁ (by lia))

/-- Exactness of $`R^nF(X_3) \longrightarrow R^{n+1}F(X_1) \longrightarrow R^{n+1}F(X_2)`. -/
lemma rightDerived_exact₁ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (ShortComplex.mk _ _ (F.rightDerivedδ_comp hS n₀ n₁ h)).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk ((F.rightDerivedFunctorPlusHomologyIso n₀).app S.X₃)
      ((F.rightDerivedFunctorPlusHomologyIso n₁).app S.X₁)
      ((F.rightDerivedFunctorPlusHomologyIso n₁).app S.X₂)
      (F.rightDerivedFunctorPlusHomologyIso_hom_app_comp_rightDerivedδ hS n₀ n₁ h)
      ((F.rightDerivedFunctorPlusHomologyIso n₁).hom.naturality S.f).symm)
    ((Plus.homologyFunctor D 0).homologySequence_exact₁ _
      (F.mapTriangle_obj_plusSingleTriangle_distinguished hS) n₀ n₁ (by lia))

/-- The connecting morphisms of the long exact sequence of right derived functors are natural in
morphisms of short exact sequences. -/
@[reassoc]
lemma rightDerivedδ_naturality {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (h₁ : S₁.ShortExact)
    (h₂ : S₂.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (F.rightDerived n₀).map φ.τ₃ ≫ F.rightDerivedδ h₂ n₀ n₁ h =
      F.rightDerivedδ h₁ n₀ n₁ h ≫ (F.rightDerived n₁).map φ.τ₁ := by
  have key : (Plus.homologyFunctor D n₀).map
      (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map φ.τ₃)) ≫
        F.plusHomologyδ h₂ n₀ n₁ h =
      F.plusHomologyδ h₁ n₀ n₁ h ≫ (Plus.homologyFunctor D n₁).map
        (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map φ.τ₁)) :=
    (Plus.homologyFunctor D 0).homologySequenceδ_naturality
      (F.rightDerivedFunctorPlus.mapTriangle.map
        (ShortComplex.ShortExact.liftSingleTriangle.map _ _ h₁ h₂ φ)) _ _ _
  rw [← cancel_epi ((F.rightDerivedFunctorPlusHomologyIso n₀).hom.app S₁.X₃)]
  simp [rightDerivedδ, ← NatTrans.naturality_assoc, ← NatTrans.naturality, reassoc_of% key]

include hS in
/-- Exactness of $`R^nF(X_1) \longrightarrow R^nF(X_2) \longrightarrow R^nF(X_3)`. -/
lemma rightDerived_exact₂ (n : ℕ) :
    (ShortComplex.mk ((F.rightDerived n).map S.f) ((F.rightDerived n).map S.g)
      (by rw [← Functor.map_comp, S.zero, Functor.map_zero])).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk ((F.rightDerivedFunctorPlusHomologyIso n).app S.X₁)
      ((F.rightDerivedFunctorPlusHomologyIso n).app S.X₂)
      ((F.rightDerivedFunctorPlusHomologyIso n).app S.X₃)
      ((F.rightDerivedFunctorPlusHomologyIso n).hom.naturality S.f).symm
      ((F.rightDerivedFunctorPlusHomologyIso n).hom.naturality S.g).symm)
    ((Plus.homologyFunctor D 0).homologySequence_exact₂ _
      (F.mapTriangle_obj_plusSingleTriangle_distinguished hS) n)

include hS in
/-- A left exact functor sends a short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` with
$`R^1F(X_1) = 0` to a short exact sequence: by the long exact sequence,
$`R^0F(X_2) \longrightarrow R^0F(X_3)` is an epimorphism, and $`R^0F` is {lean}`F`. -/
lemma shortExact_map_of_isZero_rightDerived_one [Limits.PreservesFiniteLimits F]
    (h : Limits.IsZero ((F.rightDerived 1).obj S.X₁)) : (S.map F).ShortExact := by
  have := hS.mono_f
  have : Epi ((F.rightDerived 0).map S.g) :=
    (F.rightDerived_exact₃ hS 0 1 rfl).epi_f (h.eq_of_tgt _ _)
  -- `F ⟶ R⁰F` is an isomorphism for left exact `F`, and natural in `S.g`
  have : Epi (F.map S.g ≫ F.toRightDerivedZero.app S.X₃) := by
    rw [F.toRightDerivedZero.naturality]
    infer_instance
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
      mono_f := inferInstanceAs (Mono (F.map S.f))
      epi_g := (epi_comp_iff_of_isIso _ (F.toRightDerivedZero.app S.X₃)).1 this }

include hS in
/-- The map $`R^0F(X_1) \longrightarrow R^0F(X_2)` of a short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` is a
monomorphism: the long exact sequence starts with $`0 \longrightarrow R^0F(X_1)`. -/
private lemma mono_rightDerived_zero_map_f : Mono ((F.rightDerived 0).map S.f) := by
  -- In the long exact cohomology sequence of the image triangle, the term `H⁻¹(RF⁺(X₃[0]))`
  -- before `H⁰(RF⁺(X₁[0]))` vanishes.
  have hmono := ((Plus.homologyFunctor D 0).homologySequence_exact₁ _
    (F.mapTriangle_obj_plusSingleTriangle_distinguished hS) (-1) 0 (by lia)).mono_g
    ((DerivedCategory.isZero_of_isGE
      (Plus.ι.obj (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj S.X₃))) 0 (-1)
      (by lia)).eq_of_src _ _)
  -- The second map of that sequence is `H⁰(RF⁺(S.f))`, which is `R⁰F(S.f)` up to isomorphism.
  -- It is restated here through the `ℕ`-indexed `Plus.homologyFunctor D (0 : ℕ)`, which is
  -- definitionally the shift-by-`0` form of `Plus.homologyFunctor D 0` appearing in
  -- `homologySequence_exact₁`, as for `plusHomologyδ`.
  have : Mono ((Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      Plus.homologyFunctor D (0 : ℕ)).map S.f) := hmono
  rw [← Iso.inv_hom_id_app_assoc (F.rightDerivedFunctorPlusHomologyIso 0) S.X₁
    ((F.rightDerived 0).map S.f), ← NatTrans.naturality]
  infer_instance

/-- *$`R^0F` preserves monomorphisms.* The zeroth right derived functor of an additive functor
preserves monomorphisms, even when {lean}`F` itself does not: the long exact sequence of right
derived functors starts with $`0 \longrightarrow R^0F(X_1) \longrightarrow R^0F(X_2)`. -/
instance preservesMonomorphisms_rightDerived_zero : (F.rightDerived 0).PreservesMonomorphisms where
  preserves f hf :=
    have : Mono (ShortComplex.cokernelSequence f).f := hf
    F.mono_rightDerived_zero_map_f ⟨ShortComplex.cokernelSequence_exact f⟩

end

end CategoryTheory.Functor
