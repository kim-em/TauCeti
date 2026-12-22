/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Total
public import TauCeti.CategoryTheory.ObjectProperty.Extensions

import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.DirectSum.Exact
import TauCeti.GroupTheory.Index.Exact
import TauCeti.Logic.Function.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite Leray–Hirsch property for total $`\operatorname{Ext}` groups

Given an exact functor $`\Phi : C \to D` between abelian categories, objects $`L : C` and $`F : D`,
and a family of classes $`\theta : I \to \operatorname{TotalExt}(\Phi(L), F)`, the _Leray–Hirsch
map_ {forward_lean (ns := CategoryTheory.Abelian)}`TotalExt.lerayHirsch Φ θ N`, of type
{forward_lean (ns := CategoryTheory.Abelian)}`(⨁ _ : I, TotalExt N L) →+ TotalExt (Φ.obj N) F`,
sends $`of_i w` to
{forward_lean (ns := CategoryTheory.Abelian)}`TotalExt.comp (TotalExt.map Φ w) (θ i)`. An object
$`N : C` satisfies $`\operatorname{IsFiniteLerayHirsch}(\Phi, \theta, N)` if
$`\operatorname{lerayHirsch}(\Phi, \theta, N)` is bijective and $`\operatorname{TotalExt}(N, L)` is
finite.

Using the exact triangle on {name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt`
({name (full := CategoryTheory.Abelian.TotalExt.exact_triangle)}`TotalExt.exact_triangle`), we
establish two-out-of-three closure on short exact sequences (hence
{name (full := CategoryTheory.ObjectProperty.IsClosedClass)}`ObjectProperty.IsClosedClass`),
invariance under {name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt`-equivalences, and
stability under retracts compatible with
{forward (full := CategoryTheory.Abelian.TotalExt.lerayHirsch)}`lerayHirsch`.

## Main results

* {forward}`CategoryTheory.Abelian.TotalExt.lerayHirsch`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lerayHirsch_of)}`lerayHirsch_of`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lerayHirsch_comp)}`lerayHirsch_comp`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lerayHirsch_comp_mk₀)}`lerayHirsch_comp_mk₀`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lerayHirsch_comp_extClass)}`lerayHirsch_comp_extClass`:
  the Leray–Hirsch map and its naturality under
  {name (full := CategoryTheory.Abelian.TotalExt.comp)}`TotalExt.comp`, degree-$`0` morphisms, and
  connecting extension classes.
* {forward}`CategoryTheory.Abelian.TotalExt.IsFiniteLerayHirsch`,
  {forward (full := CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_iff)}`isFiniteLerayHirsch_iff`:
  bijectivity of {forward (full := CategoryTheory.Abelian.TotalExt.lerayHirsch)}`lerayHirsch`
  together with finiteness of $`\operatorname{TotalExt}(N, L)`.
* {forward}`CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_shortExact_left`,
  {forward (full := CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_shortExact_mid)}`isFiniteLerayHirsch_of_shortExact_mid`,
  {forward (full := CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_shortExact_right)}`isFiniteLerayHirsch_of_shortExact_right`,
  and
  {forward (full := CategoryTheory.Abelian.TotalExt.isClosedClass_isFiniteLerayHirsch)}`isClosedClass_isFiniteLerayHirsch`:
  two-out-of-three and closed-class stability on short exact sequences.
* {forward}`CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_iff_of_bijective`: invariance under
  morphisms inducing bijections on {name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt`.
* {forward}`CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_sum_retract`,
  {forward}`CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_retract`: stability under
  finite-sum and single-term retracts compatible with
  {forward (full := CategoryTheory.Abelian.TotalExt.lerayHirsch)}`lerayHirsch`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/PadicComparison/Duality/LineIntegration.lean][LineIntegration]
(the source's finiteness predicate,
the source's closed-class instance,
the source's short-exact-sequence lemma,
the source's invariance lemma under cohomological equivalences,
the source's retract lemma).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[LineIntegration]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Duality/LineIntegration.lean
-/

public section

open CategoryTheory Limits DirectSum

universe w w' v u v' u' uI uJ

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

section LerayHirsch

variable {I : Type uI} {L : C} {F : D} (θ : I → TotalExt.{w'} (Φ.obj L) F)

/-- The Leray–Hirsch map {lean}`⨁ _ : I, TotalExt N L →+ TotalExt (Φ.obj N) F` sending $`of_i w` to
{forward_lean}`comp (map Φ w) (θ i)`. -/
noncomputable def lerayHirsch (N : C) :
    (⨁ _ : I, TotalExt.{w} N L) →+ TotalExt.{w'} (Φ.obj N) F :=
  letI := Classical.decEq I
  DirectSum.toAddMonoid fun i ↦ (TotalExt.comp.flip (θ i)).comp (TotalExt.map Φ)

/-- Evaluation of {lean}`lerayHirsch Φ θ N` on a summand generator
{lean}`DirectSum.of (fun _ : I ↦ TotalExt N L) i x`. -/
@[simp]
theorem lerayHirsch_of [DecidableEq I] (N : C) (i : I) (x : TotalExt.{w} N L) :
    lerayHirsch Φ θ N (DirectSum.of _ i x) = TotalExt.comp (TotalExt.map Φ x) (θ i) := by
  have hdec : ‹DecidableEq I› = Classical.decEq I := Subsingleton.elim _ _
  subst hdec
  simp [lerayHirsch]

/-- Naturality of {name}`lerayHirsch` under precomposition with {lean}`u : TotalExt N' N`. -/
theorem lerayHirsch_comp {N N' : C} (u : TotalExt.{w} N' N) (w : ⨁ _ : I, TotalExt.{w} N L) :
    lerayHirsch Φ θ N' (DirectSum.map (fun _ ↦ TotalExt.comp u) w) =
      TotalExt.comp (TotalExt.map Φ u) (lerayHirsch Φ θ N w) := by
  classical
  induction w using DirectSum.induction_on with
  | zero => simp
  | of i x => simp [TotalExt.map_comp, TotalExt.comp_assoc]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

/-- Naturality of {name}`lerayHirsch` under precomposition with a degree-$`0` morphism
$`f : N' \longrightarrow N`. -/
theorem lerayHirsch_comp_mk₀ {N N' : C} (f : N' ⟶ N) :
    (lerayHirsch Φ θ N').comp (DirectSum.map fun _ ↦ TotalExt.comp (TotalExt.mk₀ f)) =
      (TotalExt.comp (TotalExt.mk₀ (Φ.map f))).comp (lerayHirsch Φ θ N) :=
  AddMonoidHom.ext fun w ↦ by rw [← TotalExt.map_mk₀]; exact lerayHirsch_comp Φ θ _ w

/-- Naturality of {name}`lerayHirsch` under precomposition with the extension class of a short exact
sequence {lean}`hS`. -/
theorem lerayHirsch_comp_extClass {S : ShortComplex C} (hS : S.ShortExact) :
    (lerayHirsch Φ θ S.X₃).comp
        (DirectSum.map fun _ ↦ TotalExt.comp (DirectSum.of _ 1 hS.extClass)) =
      (TotalExt.comp (DirectSum.of _ 1 (hS.map_of_exact Φ).extClass)).comp
        (lerayHirsch Φ θ S.X₁) :=
  AddMonoidHom.ext fun w ↦ by rw [← map_of_extClass Φ hS]; exact lerayHirsch_comp Φ θ _ w

/-- {lean}`N` satisfies the finite Leray–Hirsch property for $`(\Phi, \theta)` when
{lean}`lerayHirsch Φ θ N` is bijective and {lean}`TotalExt N L` is finite. -/
def IsFiniteLerayHirsch (N : C) : Prop :=
  Function.Bijective (lerayHirsch Φ θ N) ∧ Finite (TotalExt.{w} N L)

/-- Unfolding characterization of {name}`IsFiniteLerayHirsch`. -/
theorem isFiniteLerayHirsch_iff (N : C) :
    IsFiniteLerayHirsch Φ θ N ↔
      Function.Bijective (lerayHirsch Φ θ N) ∧ Finite (TotalExt.{w} N L) :=
  Iff.rfl

/-- Two-out-of-three on a short exact sequence: if {name}`IsFiniteLerayHirsch` holds for $`X_2` and
$`X_3`, it holds for $`X_1`. -/
theorem isFiniteLerayHirsch_of_shortExact_left {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : IsFiniteLerayHirsch Φ θ S.X₂) (h₃ : IsFiniteLerayHirsch Φ θ S.X₃) :
    IsFiniteLerayHirsch Φ θ S.X₁ := by
  obtain ⟨h₂bij, h₂fin⟩ := (isFiniteLerayHirsch_iff Φ θ S.X₂).mp h₂
  obtain ⟨h₃bij, h₃fin⟩ := (isFiniteLerayHirsch_iff Φ θ S.X₃).mp h₃
  obtain ⟨e₁, e₂, e₃⟩ := TotalExt.exact_triangle hS L
  obtain ⟨e₁', e₂', e₃'⟩ := TotalExt.exact_triangle (hS.map_of_exact Φ) F
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
    ShortComplex.map_f, ShortComplex.map_g] at e₁' e₂' e₃'
  refine (isFiniteLerayHirsch_iff Φ θ S.X₁).mpr ⟨?_, ?_⟩
  · exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (f₁ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.g))
      (f₂ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.f))
      (f₃ := DirectSum.map fun _ : I ↦ TotalExt.comp (DirectSum.of _ 1 hS.extClass))
      (f₄ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.g))
      (g₁ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.g)))
      (g₂ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.f)))
      (g₃ := TotalExt.comp (DirectSum.of (Ext (S.map Φ).X₃ (S.map Φ).X₁) 1
        (hS.map_of_exact Φ).extClass))
      (g₄ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.g)))
      (i₁ := lerayHirsch Φ θ S.X₃) (i₂ := lerayHirsch Φ θ S.X₂) (i₃ := lerayHirsch Φ θ S.X₁)
      (i₄ := lerayHirsch Φ θ S.X₃) (i₅ := lerayHirsch Φ θ S.X₂)
      (hc₁ := (lerayHirsch_comp_mk₀ Φ θ S.g).symm) (hc₂ := (lerayHirsch_comp_mk₀ Φ θ S.f).symm)
      (hc₃ := (lerayHirsch_comp_extClass Φ θ hS).symm)
      (hc₄ := (lerayHirsch_comp_mk₀ Φ θ S.g).symm)
      (hf₁ := DirectSum.exact_map_iff.mpr fun _ ↦ e₁)
      (hf₂ := DirectSum.exact_map_iff.mpr fun _ ↦ e₂)
      (hf₃ := DirectSum.exact_map_iff.mpr fun _ ↦ e₃) (hg₁ := e₁') (hg₂ := e₂') (hg₃ := e₃')
      h₃bij.2 h₂bij h₃bij h₂bij.1
  · exact e₂.finite

/-- Two-out-of-three on a short exact sequence: if {name}`IsFiniteLerayHirsch` holds for $`X_1` and
$`X_3`, it holds for $`X_2`. -/
theorem isFiniteLerayHirsch_of_shortExact_mid {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : IsFiniteLerayHirsch Φ θ S.X₁) (h₃ : IsFiniteLerayHirsch Φ θ S.X₃) :
    IsFiniteLerayHirsch Φ θ S.X₂ := by
  obtain ⟨h₁bij, h₁fin⟩ := (isFiniteLerayHirsch_iff Φ θ S.X₁).mp h₁
  obtain ⟨h₃bij, h₃fin⟩ := (isFiniteLerayHirsch_iff Φ θ S.X₃).mp h₃
  obtain ⟨e₁, e₂, e₃⟩ := TotalExt.exact_triangle hS L
  obtain ⟨e₁', e₂', e₃'⟩ := TotalExt.exact_triangle (hS.map_of_exact Φ) F
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
    ShortComplex.map_f, ShortComplex.map_g] at e₁' e₂' e₃'
  refine (isFiniteLerayHirsch_iff Φ θ S.X₂).mpr ⟨?_, ?_⟩
  · exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (f₁ := DirectSum.map fun _ : I ↦ TotalExt.comp (DirectSum.of _ 1 hS.extClass))
      (f₂ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.g))
      (f₃ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.f))
      (f₄ := DirectSum.map fun _ : I ↦ TotalExt.comp (DirectSum.of _ 1 hS.extClass))
      (g₁ := TotalExt.comp (DirectSum.of (Ext (S.map Φ).X₃ (S.map Φ).X₁) 1
        (hS.map_of_exact Φ).extClass))
      (g₂ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.g)))
      (g₃ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.f)))
      (g₄ := TotalExt.comp (DirectSum.of (Ext (S.map Φ).X₃ (S.map Φ).X₁) 1
        (hS.map_of_exact Φ).extClass))
      (i₁ := lerayHirsch Φ θ S.X₁) (i₂ := lerayHirsch Φ θ S.X₃) (i₃ := lerayHirsch Φ θ S.X₂)
      (i₄ := lerayHirsch Φ θ S.X₁) (i₅ := lerayHirsch Φ θ S.X₃)
      (hc₁ := (lerayHirsch_comp_extClass Φ θ hS).symm)
      (hc₂ := (lerayHirsch_comp_mk₀ Φ θ S.g).symm)
      (hc₃ := (lerayHirsch_comp_mk₀ Φ θ S.f).symm)
      (hc₄ := (lerayHirsch_comp_extClass Φ θ hS).symm)
      (hf₁ := DirectSum.exact_map_iff.mpr fun _ ↦ e₃)
      (hf₂ := DirectSum.exact_map_iff.mpr fun _ ↦ e₁)
      (hf₃ := DirectSum.exact_map_iff.mpr fun _ ↦ e₂) (hg₁ := e₃') (hg₂ := e₁') (hg₃ := e₂')
      h₁bij.2 h₃bij h₁bij h₃bij.1
  · exact e₁.finite

/-- Two-out-of-three on a short exact sequence: if {name}`IsFiniteLerayHirsch` holds for $`X_1` and
$`X_2`, it holds for $`X_3`. -/
theorem isFiniteLerayHirsch_of_shortExact_right {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : IsFiniteLerayHirsch Φ θ S.X₁) (h₂ : IsFiniteLerayHirsch Φ θ S.X₂) :
    IsFiniteLerayHirsch Φ θ S.X₃ := by
  obtain ⟨h₁bij, h₁fin⟩ := (isFiniteLerayHirsch_iff Φ θ S.X₁).mp h₁
  obtain ⟨h₂bij, h₂fin⟩ := (isFiniteLerayHirsch_iff Φ θ S.X₂).mp h₂
  obtain ⟨e₁, e₂, e₃⟩ := TotalExt.exact_triangle hS L
  obtain ⟨e₁', e₂', e₃'⟩ := TotalExt.exact_triangle (hS.map_of_exact Φ) F
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
    ShortComplex.map_f, ShortComplex.map_g] at e₁' e₂' e₃'
  refine (isFiniteLerayHirsch_iff Φ θ S.X₃).mpr ⟨?_, ?_⟩
  · exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (f₁ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.f))
      (f₂ := DirectSum.map fun _ : I ↦ TotalExt.comp (DirectSum.of _ 1 hS.extClass))
      (f₃ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.g))
      (f₄ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.f))
      (g₁ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.f)))
      (g₂ := TotalExt.comp (DirectSum.of (Ext (S.map Φ).X₃ (S.map Φ).X₁) 1
        (hS.map_of_exact Φ).extClass))
      (g₃ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.g)))
      (g₄ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.f)))
      (i₁ := lerayHirsch Φ θ S.X₂) (i₂ := lerayHirsch Φ θ S.X₁) (i₃ := lerayHirsch Φ θ S.X₃)
      (i₄ := lerayHirsch Φ θ S.X₂) (i₅ := lerayHirsch Φ θ S.X₁)
      (hc₁ := (lerayHirsch_comp_mk₀ Φ θ S.f).symm)
      (hc₂ := (lerayHirsch_comp_extClass Φ θ hS).symm)
      (hc₃ := (lerayHirsch_comp_mk₀ Φ θ S.g).symm) (hc₄ := (lerayHirsch_comp_mk₀ Φ θ S.f).symm)
      (hf₁ := DirectSum.exact_map_iff.mpr fun _ ↦ e₂)
      (hf₂ := DirectSum.exact_map_iff.mpr fun _ ↦ e₃)
      (hf₃ := DirectSum.exact_map_iff.mpr fun _ ↦ e₁) (hg₁ := e₂') (hg₂ := e₃') (hg₃ := e₁')
      h₂bij.2 h₁bij h₂bij h₁bij.1
  · exact e₃.finite

/-- The objects satisfying {lean}`IsFiniteLerayHirsch Φ θ` form a closed class. -/
instance isClosedClass_isFiniteLerayHirsch :
    ObjectProperty.IsClosedClass (IsFiniteLerayHirsch Φ θ) where
  prop_of_isZero {X} hX := by
    have := TotalExt.subsingleton_of_isZero_left (Y := L) hX
    have := TotalExt.subsingleton_of_isZero_left (Y := F) (Φ.map_isZero hX)
    exact (isFiniteLerayHirsch_iff Φ θ X).mpr
      ⟨⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩, inferInstance⟩
  prop_X₂_iff_prop_X₃ hS h₁ :=
    ⟨isFiniteLerayHirsch_of_shortExact_right Φ θ hS h₁,
      isFiniteLerayHirsch_of_shortExact_mid Φ θ hS h₁⟩

/-- Invariance of {name}`IsFiniteLerayHirsch` under a class {lean}`u : TotalExt N' N` inducing
bijections on $`\operatorname{TotalExt}(-, L)` and $`\operatorname{TotalExt}(\Phi(-), F)`. -/
theorem isFiniteLerayHirsch_iff_of_bijective {N N' : C} (u : TotalExt.{w} N' N)
    (huL : Function.Bijective (TotalExt.comp (Z := L) u))
    (huF : Function.Bijective (TotalExt.comp (Z := F) (TotalExt.map Φ u))) :
    IsFiniteLerayHirsch Φ θ N ↔ IsFiniteLerayHirsch Φ θ N' := by
  have hcomm : lerayHirsch Φ θ N' ∘ (DirectSum.map fun _ : I ↦ TotalExt.comp u) =
      TotalExt.comp (TotalExt.map Φ u) ∘ lerayHirsch Φ θ N :=
    funext (lerayHirsch_comp Φ θ u)
  have hmap : Function.Bijective (DirectSum.map fun _ : I ↦ TotalExt.comp (Z := L) u) :=
    ⟨(DirectSum.map_injective _).mpr fun _ ↦ huL.1, (DirectSum.map_surjective _).mpr fun _ ↦ huL.2⟩
  rw [isFiniteLerayHirsch_iff, isFiniteLerayHirsch_iff]
  constructor
  · rintro ⟨hbij, hfin⟩
    exact ⟨(Function.Bijective.of_comp_iff _ hmap).mp (hcomm.symm ▸ huF.comp hbij),
      Finite.of_equiv _ (Equiv.ofBijective _ huL)⟩
  · rintro ⟨hbij, hfin⟩
    exact ⟨(huF.of_comp_iff' _).mp (hcomm ▸ hbij.comp hmap),
      Finite.of_equiv _ (Equiv.ofBijective _ huL).symm⟩

/-- Stability of {name}`IsFiniteLerayHirsch` under finite-sum retractions on {name}`TotalExt`: if
the identity on {lean}`TotalExt N L` and {lean}`TotalExt (Φ.obj N) F` factors as finite sums
{lean}`∑ j ∈ t, r j ∘ s j` and {lean}`∑ j ∈ t, r' j ∘ s' j` through {lean}`N'` compatible with
{name}`lerayHirsch`, then {lean}`IsFiniteLerayHirsch Φ θ N'` implies
{lean}`IsFiniteLerayHirsch Φ θ N`. -/
theorem isFiniteLerayHirsch_of_sum_retract {J : Type uJ} (t : Finset J) {N N' : C}
    (r : J → TotalExt.{w} N' L →+ TotalExt.{w} N L)
    (s : J → TotalExt.{w} N L →+ TotalExt.{w} N' L)
    (r' : J → TotalExt.{w'} (Φ.obj N') F →+ TotalExt.{w'} (Φ.obj N) F)
    (s' : J → TotalExt.{w'} (Φ.obj N) F →+ TotalExt.{w'} (Φ.obj N') F)
    (hrs : ∀ x, ∑ j ∈ t, r j (s j x) = x) (hrs' : ∀ y, ∑ j ∈ t, r' j (s' j y) = y)
    (hr : ∀ j ∈ t, ∀ w, r' j (lerayHirsch Φ θ N' w) =
      lerayHirsch Φ θ N (DirectSum.map (fun _ ↦ r j) w))
    (hs : ∀ j ∈ t, ∀ w, s' j (lerayHirsch Φ θ N w) =
      lerayHirsch Φ θ N' (DirectSum.map (fun _ ↦ s j) w))
    (hN' : IsFiniteLerayHirsch Φ θ N') : IsFiniteLerayHirsch Φ θ N := by
  obtain ⟨hN'bij, hN'fin⟩ := (isFiniteLerayHirsch_iff Φ θ N').mp hN'
  let a : (⨁ _ : I, TotalExt.{w} N L) → (t → ⨁ _ : I, TotalExt.{w} N' L) :=
    fun w j ↦ DirectSum.map (fun _ ↦ s j.val) w
  let c : (t → ⨁ _ : I, TotalExt.{w} N' L) → (⨁ _ : I, TotalExt.{w} N L) :=
    fun f ↦ ∑ j : t, DirectSum.map (fun _ ↦ r j.val) (f j)
  let b : TotalExt.{w'} (Φ.obj N) F → (t → TotalExt.{w'} (Φ.obj N') F) :=
    fun y j ↦ s' j.val y
  let d : (t → TotalExt.{w'} (Φ.obj N') F) → TotalExt.{w'} (Φ.obj N) F :=
    fun g ↦ ∑ j : t, r' j.val (g j)
  refine (isFiniteLerayHirsch_iff Φ θ N).mpr ⟨Function.bijective_of_retract
    (a := a) (b := b) (c := c) (d := d) (Φ' := fun f j ↦ lerayHirsch Φ θ N' (f j))
    (Function.Bijective.piMap fun _ ↦ hN'bij)
    (fun w ↦ funext fun j ↦ (hs j.val j.property w).symm)
    (fun f ↦ by simp [c, d, map_sum, Finset.sum_congr rfl fun j _ ↦ hr j.val j.property (f j)])
    (fun w ↦ by
      classical
      induction w using DirectSum.induction_on with
      | zero => simp [a, c]
      | of i x =>
        simp only [a, c, DirectSum.map_of, ← map_sum]
        rw [Finset.sum_coe_sort t (fun j ↦ r j (s j x)), hrs]
      | add w₁ w₂ h₁ h₂ =>
        simpa [a, c, map_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) h₁ h₂)
    (fun y ↦ by
      simp only [b, d]
      rw [Finset.sum_coe_sort t (fun j ↦ r' j (s' j y)), hrs']), ?_⟩
  exact Finite.of_injective (fun x (j : t) ↦ s j.val x) fun x₁ x₂ hx ↦ by
    have h := congrArg (fun f : t → TotalExt.{w} N' L ↦ ∑ j : t, r j.val (f j)) hx
    rw [Finset.sum_coe_sort t (fun j ↦ r j (s j x₁)),
      Finset.sum_coe_sort t (fun j ↦ r j (s j x₂)), hrs, hrs] at h
    exact h

/-- Stability of {name}`IsFiniteLerayHirsch` under retracts on {name}`TotalExt` compatible with
{name}`lerayHirsch`. -/
theorem isFiniteLerayHirsch_of_retract {N N' : C}
    (r : TotalExt.{w} N' L →+ TotalExt.{w} N L) (s : TotalExt.{w} N L →+ TotalExt.{w} N' L)
    (r' : TotalExt.{w'} (Φ.obj N') F →+ TotalExt.{w'} (Φ.obj N) F)
    (s' : TotalExt.{w'} (Φ.obj N) F →+ TotalExt.{w'} (Φ.obj N') F)
    (hrs : ∀ x, r (s x) = x) (hrs' : ∀ y, r' (s' y) = y)
    (hr : ∀ w, r' (lerayHirsch Φ θ N' w) = lerayHirsch Φ θ N (DirectSum.map (fun _ ↦ r) w))
    (hs : ∀ w, s' (lerayHirsch Φ θ N w) = lerayHirsch Φ θ N' (DirectSum.map (fun _ ↦ s) w))
    (hN' : IsFiniteLerayHirsch Φ θ N') : IsFiniteLerayHirsch Φ θ N :=
  isFiniteLerayHirsch_of_sum_retract Φ θ {()} (fun _ ↦ r) (fun _ ↦ s) (fun _ ↦ r') (fun _ ↦ s')
    (by simpa using hrs) (by simpa using hrs') (fun _ _ ↦ hr) (fun _ _ ↦ hs) hN'

end LerayHirsch

end CategoryTheory.Abelian.TotalExt
