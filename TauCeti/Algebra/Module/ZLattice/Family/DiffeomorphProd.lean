/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.ContMDiff
public import TauCeti.Algebra.Module.ZLattice.Family.HomeomorphProd
public import TauCeti.Algebra.Module.ZLattice.Family.Isotrivial
import scripts.DocRoles

set_option doc.verso true

/-!
# The smooth global trivialization of a family of tori

Let $`P` from $`Y` to the $`\mathbb{Z}`-linear maps from $`\Lambda` to $`E` be a $`C^n` family of
full lattices in a finite-dimensional real normed space $`E`, parametrized by a real manifold $`Y`,
and let $`b` be a $`\mathbb{Z}`-basis of $`\Lambda` indexed by $`\iota`. The orbit space
$`(Y \times E)/\Lambda` of the period translation action is a $`C^n` manifold
({name}`TauCeti.isManifold_torusFamily`), and so is the standard torus
$`T = \mathbb{R}^{\iota}/\mathbb{Z}^{\iota}`, the orbit space
$`(\iota \to \mathbb{R})/\mathbb{Z}^{\iota}` of translation by the standard lattice
$`\mathbb{Z}^{\iota}`, the {name}`Submodule.span` over $`\mathbb{Z}` of the range of
{name}`Pi.basisFun` (the standard basis of $`\iota \to \mathbb{R}`)
({name}`Submodule.instLieAddGroupOrbitRelQuotient`).

This file proves that the global trivialization $`[y, v] \mapsto (y, [F_y^{-1} v])` of
{name}`TauCeti.torusFamilyHomeomorphProd`, with $`F_y^{-1}` the coordinate map of the period basis
at $`y`, is a $`C^n` diffeomorphism $`(Y \times E)/\Lambda \simeq Y \times T` over $`Y`
({forward}`TauCeti.torusFamilyDiffeomorphProd`). This is the specialization of
{name}`TauCeti.torusFamilyLinearDiffeomorphProd` to the coordinate maps of the period bases, which
depend $`C^n` on $`y` ({name}`TauCeti.contMDiff_periodBasis_equivFunL`).

The diffeomorphism is real-linear on fibres and depends on the basis $`b`. Only a real $`C^n`
trivialization is constructed: no complex structure is supplied on $`T`, and no holomorphic
triviality of a complex family is claimed.

## Main definitions

* {forward}`TauCeti.torusFamilyDiffeomorphProd`: the $`C^n` diffeomorphism
  $`(Y \times E)/\Lambda \simeq Y \times \mathbb{R}^{\iota}/\mathbb{Z}^{\iota}` over $`Y`.

## Main results

* {forward}`TauCeti.torusFamilyDiffeomorphProd_mk`,
  {forward}`TauCeti.torusFamilyDiffeomorphProd_symm_mk`: the diffeomorphism and its inverse on
  representatives.
* {forward}`TauCeti.fst_torusFamilyDiffeomorphProd`: the diffeomorphism lies over $`Y`.
* {forward}`TauCeti.orbitRelQuotientAddEquiv_snd_torusFamilyDiffeomorphProd`: it is the
  homeomorphism {name}`TauCeti.torusFamilyHomeomorphProd`, read on the orbit-space model of the
  standard torus.

## References

* Christina Birkenhake and Herbert Lange, _Complex Abelian Varieties_, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 8 (families of
  complex tori given by period matrices).
-/

public section

open Module Set Function Submodule
open scoped Manifold ContDiff

namespace TauCeti

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ EY H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y]
  [LocallyCompactSpace Y] {Λ : Type*} [AddCommGroup Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  [∀ y, IsZLattice ℝ (LinearMap.range (P y))]
  {ι : Type*} [Fintype ι] (b : Basis ι ℤ Λ) (hinj : ∀ y, Injective (P y)) {n : WithTop ℕ∞}
  [IsManifold I n Y] (hP : ∀ l, ContMDiff I 𝓘(ℝ, E) n fun y ↦ P y l)

/-- *The smooth global trivialization* of a $`C^n` family of full lattices. For a
$`\mathbb{Z}`-basis {lean}`b` of {lean}`Λ` indexed by {lean}`ι`, the map
$`[y, v] \mapsto (y, [F_y^{-1} v])`, with $`F_y^{-1}` the coordinate map of the period basis at
$`y`, is a $`C^n` diffeomorphism from the orbit space $`(Y \times E)/\Lambda` of the period
translation action to the product of {lean}`Y` with the standard torus
$`\mathbb{R}^{\iota}/\mathbb{Z}^{\iota}`, the orbit space of translation by
{lean}`span ℤ (range (Pi.basisFun ℝ ι))`. It lies over {lean}`Y`
({forward}`TauCeti.fst_torusFamilyDiffeomorphProd`), and as a map it is the homeomorphism
{name}`TauCeti.torusFamilyHomeomorphProd`
({forward}`TauCeti.orbitRelQuotientAddEquiv_snd_torusFamilyDiffeomorphProd`). -/
noncomputable def torusFamilyDiffeomorphProd :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
    Diffeomorph (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, ι → ℝ)) (AddAction.orbitRel.Quotient Λ (Y × E))
      (Y × AddAction.orbitRel.Quotient (span ℤ (range (Pi.basisFun ℝ ι))) (ι → ℝ)) n := by
  exact torusFamilyLinearDiffeomorphProd P (span ℤ (range (Pi.basisFun ℝ ι)))
    (fun y ↦ (periodBasis P b hinj y).equivFunL)
    (by simpa only [Basis.equivFunL_toLinearEquiv] using
      map_range_periodBasis_equivFun P b hinj) hinj hP
    (contMDiff_periodBasis_equivFunL P b hinj hP)

/-- The smooth trivialization sends the class of $`(y, v)` to $`y` and the class of the period
coordinates of $`v` at $`y`. -/
@[simp] theorem torusFamilyDiffeomorphProd_mk (p : Y × E) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
    torusFamilyDiffeomorphProd P b hinj hP (Quotient.mk _ p) =
      (p.1, Quotient.mk _ ((periodBasis P b hinj p.1).equivFun p.2)) := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
  rcases p with ⟨y, v⟩
  simp only [torusFamilyDiffeomorphProd, torusFamilyLinearDiffeomorphProd_mk,
    ← ContinuousLinearEquiv.coe_toLinearEquiv, Basis.equivFunL_toLinearEquiv]

/-- The inverse of the smooth trivialization sends {lean}`y` and the class of {lean}`x` to the class
of {lean}`(y, ∑ i, x i • P y (b i))`. -/
@[simp] theorem torusFamilyDiffeomorphProd_symm_mk (y : Y) (x : ι → ℝ) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
    (torusFamilyDiffeomorphProd P b hinj hP).symm (y, Quotient.mk _ x) =
      Quotient.mk _ (y, (periodBasis P b hinj y).equivFun.symm x) := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
  simp [torusFamilyDiffeomorphProd]

/-- The smooth trivialization lies over the parameter space. -/
@[simp] theorem fst_torusFamilyDiffeomorphProd
    (z : letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E)) :
    letI := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
    (torusFamilyDiffeomorphProd P b hinj hP z).1 = torusFamilyProjection P z := by
  let _ := periodAddAction P
  induction z using Quotient.inductionOn
  simp

/-- The smooth trivialization is the homeomorphism {name}`TauCeti.torusFamilyHomeomorphProd`, whose
fibre is the quotient module $`\mathbb{R}^{\iota} / \mathbb{Z}^{\iota}`, read on the orbit space of
translation by $`\mathbb{Z}^{\iota}` through {name}`Submodule.orbitRelQuotientAddEquiv`. -/
theorem orbitRelQuotientAddEquiv_snd_torusFamilyDiffeomorphProd
    (z : letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E)) :
    letI := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
    (span ℤ (range (Pi.basisFun ℝ ι))).orbitRelQuotientAddEquiv
        (torusFamilyDiffeomorphProd P b hinj hP z).2 =
      (torusFamilyHomeomorphProd P b hinj (fun l ↦ (hP l).continuous) z).2 := by
  let _ := periodAddAction P
  induction z using Quotient.inductionOn
  simp

end TauCeti
