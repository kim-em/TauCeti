/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth dependence of the period frame

Let $`P : Y \to \operatorname{Hom}_{\mathbb{Z}}(\Lambda, E)` be a family of full lattices in a
finite-dimensional real normed space $`E`, as in
{module}`TauCeti.Algebra.Module.ZLattice.Family.Basic`, now parametrized by a real manifold $`Y`,
and let $`b` be a $`\mathbb{Z}`-basis of $`\Lambda` indexed by $`\iota`. If every period
$`y \mapsto P y l` is $`C^n`, then so are the period frame $`F_y : \mathbb{R}^{\iota} \to E`,
$`x \mapsto \sum_i x(i) \cdot P(y)(b(i))`, and its inverse, the coordinate map
$`F_y^{-1} : E \to \mathbb{R}^{\iota}` of the period basis {name}`TauCeti.periodBasis` applied to
$`P`, $`b`, the injectivity hypothesis hinj and $`y`, both in the operator norm. Consequently the
maps $`(y, v) \mapsto (y, F_y^{-1} v)` and $`(y, x) \mapsto (y, F_y x)`, which descend to the global
trivialization
{name (scope := "TauCeti.Algebra.Module.ZLattice.Family.HomeomorphProd")}`TauCeti.torusFamilyHomeomorphProd`
of the family of tori and to its inverse, are $`C^n` on $`Y \times E` and
$`Y \times \mathbb{R}^{\iota}`.

The frame is real-linear, so its smoothness is a statement about the real manifold $`Y`. A complex
manifold modelled on $`\mathcal{I}(\mathbb{C}, F)` with holomorphic periods is covered through
{name (scope := "TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars")}`ContMDiff.restrictScalars`,
which makes the periods $`C^n` for the real model $`\mathcal{I}(\mathbb{R}, F)`. The inverse frame
is in general not holomorphic in $`y`, even when the periods are: for $`E = \mathbb{C}` and periods
$`1, \tau(y)` its coordinates involve $`\operatorname{Im} \tau(y)`.

## Main results

* {forward}`TauCeti.contMDiff_periodBasis_equivFunL_symm`,
  {forward}`TauCeti.contMDiff_periodBasis_equivFunL`: the period frame $`F_y` and its inverse depend
  $`C^n` on $`y`.
* {forward}`TauCeti.contMDiff_uncurry_periodBasis_equivFun`,
  {forward}`TauCeti.contMDiff_uncurry_periodBasis_equivFun_symm`: the period coordinates
  $`(y, v) \mapsto F_y^{-1} v` and their inverse $`(y, x) \mapsto F_y x` are $`C^n`.

## References

* Christina Birkenhake and Herbert Lange, _Complex Abelian Varieties_, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 8 (families of
  complex tori given by period matrices).
-/

public section

open Module Function
open scoped Manifold ContDiff

namespace TauCeti

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ EY H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {Λ : Type*} [AddCommGroup Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  [∀ y, IsZLattice ℝ (LinearMap.range (P y))]
  {ι : Type*} [Fintype ι] (b : Basis ι ℤ Λ) (hinj : ∀ y, Injective (P y)) {n : WithTop ℕ∞}

/-- *Smoothness of the period frame.* If every period depends $`C^n` on the parameter, then so does
the real linear isomorphism $`F_y : \mathbb{R}^{\iota} \to E`,
$`x \mapsto \sum_i x(i) \cdot P(y)(b(i))`, in the operator norm. -/
theorem contMDiff_periodBasis_equivFunL_symm
    (hP : ∀ l, ContMDiff I 𝓘(ℝ, E) n fun y ↦ P y l) :
    ContMDiff I 𝓘(ℝ, (ι → ℝ) →L[ℝ] E) n
      fun y ↦ ((periodBasis P b hinj y).equivFunL.symm : (ι → ℝ) →L[ℝ] E) :=
  Basis.contMDiff_equivFunL_symm_of_contMDiff fun i ↦ by simpa using hP (b i)

/-- *Smoothness of the inverse period frame.* If every period depends $`C^n` on the parameter, then
so does the coordinate map $`F_y^{-1} : E \to \mathbb{R}^{\iota}` of the period basis, in the
operator norm. -/
theorem contMDiff_periodBasis_equivFunL
    (hP : ∀ l, ContMDiff I 𝓘(ℝ, E) n fun y ↦ P y l) :
    ContMDiff I 𝓘(ℝ, E →L[ℝ] ι → ℝ) n
      fun y ↦ ((periodBasis P b hinj y).equivFunL : E →L[ℝ] ι → ℝ) :=
  Basis.contMDiff_equivFunL_of_contMDiff fun i ↦ by simpa using hP (b i)

/-- *Smoothness of the period coordinates.* If every period depends $`C^n` on the parameter, then
the coordinates $`(y, v) \mapsto F_y^{-1} v` of $`v` in the period basis at $`y` are $`C^n` on
$`Y \times E`. They induce the global trivialization
{name (scope := "TauCeti.Algebra.Module.ZLattice.Family.HomeomorphProd")}`TauCeti.torusFamilyHomeomorphProd`
on orbit spaces. -/
theorem contMDiff_uncurry_periodBasis_equivFun
    (hP : ∀ l, ContMDiff I 𝓘(ℝ, E) n fun y ↦ P y l) :
    ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ι → ℝ) n
      (uncurry fun y v ↦ (periodBasis P b hinj y).equivFun v) := by
  have h : (uncurry fun y v ↦ (periodBasis P b hinj y).equivFun v) =
      fun p : Y × E ↦ ((periodBasis P b hinj p.1).equivFunL : E →L[ℝ] ι → ℝ) p.2 := by
    ext ⟨y, v⟩ i
    simp
  rw [h]
  exact ((contMDiff_periodBasis_equivFunL P b hinj hP).comp contMDiff_fst).clm_apply contMDiff_snd

/-- *Smoothness of the inverse period coordinates.* If every period depends $`C^n` on the parameter,
then $`(y, x) \mapsto F_y x = \sum_i x(i) \cdot P(y)(b(i))` is $`C^n` on
$`Y \times \mathbb{R}^{\iota}`. It induces the inverse of the global trivialization
{name (scope := "TauCeti.Algebra.Module.ZLattice.Family.HomeomorphProd")}`TauCeti.torusFamilyHomeomorphProd`
on orbit spaces. -/
theorem contMDiff_uncurry_periodBasis_equivFun_symm
    (hP : ∀ l, ContMDiff I 𝓘(ℝ, E) n fun y ↦ P y l) :
    ContMDiff (I.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, E) n
      (uncurry fun y x ↦ (periodBasis P b hinj y).equivFun.symm x) := by
  have h : (uncurry fun y x ↦ (periodBasis P b hinj y).equivFun.symm x) =
      fun p : Y × (ι → ℝ) ↦ ((periodBasis P b hinj p.1).equivFunL.symm : (ι → ℝ) →L[ℝ] E) p.2 := by
    funext ⟨y, x⟩
    simp
  rw [h]
  exact ((contMDiff_periodBasis_equivFunL_symm P b hinj hP).comp contMDiff_fst).clm_apply
    contMDiff_snd

end TauCeti
