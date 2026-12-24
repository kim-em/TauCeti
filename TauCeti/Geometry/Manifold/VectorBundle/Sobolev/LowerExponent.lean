/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.LowerExponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Lowering the exponent of the spaces $`H^{s,p}` of a square chart partition

Let $`A` be a square chart partition of a smooth real vector bundle $`V \to M`
({name}`TauCeti.SquareChartPartition`), which exists on every compact boundaryless manifold
({name}`TauCeti.exists_squareChartPartition`), with its Bessel-potential spaces $`H^{s,p}` of real
functionals on the bundle tests of $`V` ({name}`TauCeti.SquareChartPartition.besselPotentialSpace`).

On $`\mathbb{R}^n` the spaces $`H^{s,p}` for different exponents are not nested, because a function
may decay too slowly at infinity to lie in $`L^q` for $`q < p`. The spaces of $`A` see only the
localizations $`\chi_i T_{ij}` of a functional, which are supported in the finitely many compact
sets $`\operatorname{chartSupport}_A(i)`, so this obstruction disappears. This file proves that for
$`1 < q \le p < \infty`, *$`H^{s,p} \subseteq H^{s,q}`*, for every real order $`s`:

* a functional which is $`H^{s,p}` with respect to $`A` is $`H^{s,q}` with respect to $`A`
  ({forward}`TauCeti.SquareChartPartition.MemBesselPotential.mono_exponent`);
* the inclusion is a bounded operator
  {forward}`TauCeti.SquareChartPartition.besselPotentialExponentInclusion` between the
  Bessel-potential spaces, which represents the same functional on bundle tests
  ({forward}`TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialExponentInclusion`);
* the inclusion has dense range
  ({forward}`TauCeti.SquareChartPartition.denseRange_besselPotentialExponentInclusion`), since the
  functionals reconstructed from tuples of Schwartz functions lie in every $`H^{s,p}` and are dense
  in $`H^{s,q}`.

A Schwartz function $`\varphi` equal to $`1` on every chart support exists
({name}`TauCeti.SquareChartPartition.exists_schwartzMap_eqOn_one_chartSupport`), and multiplication
by $`\varphi` fixes every localization
({name}`TauCeti.SquareChartPartition.smulLeftCLM_localization_of_eqOn_one`). In each component the
inclusion is therefore multiplication by $`\varphi`, which maps $`H^{s,p}(E, \mathbb{C})` boundedly
into $`H^{s,q}(E, \mathbb{C})` ({name}`BesselPotentialSpace.smulLeftCLMOfLE`).

Composed with the Rellich theorem at the exponent $`q`, this inclusion gives the compactness of
$`H^{s,p} \to H^{r,q}` for $`r < s` and $`q \le p`
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.Lp")}`SquareChartPartition.isCompactOperator_besselPotentialInclusion_comp_besselPotentialExponentInclusion`).

## Main declarations

* {forward}`TauCeti.SquareChartPartition.MemBesselPotential.mono_exponent`: $`H^{s,p}` regularity
  with respect to $`A` implies $`H^{s,q}` regularity for $`1 < q \le p < \infty`.
* {forward}`TauCeti.SquareChartPartition.besselPotentialExponentInclusion`: the bounded inclusion
  $`H^{s,p} \to H^{s,q}`, with
  {forward}`TauCeti.SquareChartPartition.toDistr_besselPotentialExponentInclusion_apply` (it does
  not change the components as tempered distributions) and its compatibility with the order
  inclusions {name}`TauCeti.SquareChartPartition.besselPotentialInclusion`.
* {forward}`TauCeti.SquareChartPartition.denseRange_besselPotentialExponentInclusion`: the inclusion
  has dense range.

## References

* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, §2.8.2 (pointwise multipliers) and
  §3.3.2 (spaces of distributions with compact support on $`\mathbb{R}^n`).
* H. Triebel, _Theory of Function Spaces II_, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal SchwartzMap BesselPotentialSpace CompactConvergenceCLM

namespace TauCeti

namespace SquareChartPartition

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (Bundle.TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

variable (A : SquareChartPartition ι I F V)

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable {A} in
/-- *$`H^{s,p} \subseteq H^{s,q}` for $`q \le p`.* For $`1 < q \le p < \infty`, a functional on
bundle tests which is $`H^{s,p}` with respect to {lean}`A` is $`H^{s,q}` with respect to {lean}`A`,
for every real order {lean}`s`. -/
theorem MemBesselPotential.mono_exponent (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p)
    {T : BundleTest I F V →L_c[ℝ] ℝ} (hT : A.MemBesselPotential s p T) :
    A.MemBesselPotential s q T := by
  obtain ⟨φ, hφ⟩ := A.exists_schwartzMap_eqOn_one_chartSupport
  exact memBesselPotential_iff.2 fun i j ↦
    (hT.localization i j).of_smulLeftCLM_schwartzMap_eq hp_top hq hqp
    (A.smulLeftCLM_localization_of_eqOn_one φ.hasTemperateGrowth (hφ i) j T)

/-- Multiplication by a Schwartz function equal to $`1` on the chart supports, in a component of an
element of the Bessel-potential space $`H^{s,p}` of {lean}`A`, lowers the exponent from {lean}`p` to
{lean}`q` without changing the underlying tempered distribution. -/
private theorem toDistr_smulLeftCLMOfLE_apply_of_eqOn_one (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hqp : q ≤ p) {φ : 𝓢(E, ℂ)} (hφ : ∀ i, EqOn φ 1 (A.chartSupport i))
    (u : A.besselPotentialSpace s p) (k : ι × Fin (Module.finrank ℝ F)) :
    (BesselPotentialSpace.smulLeftCLMOfLE hq hp_top hqp φ (u.val k)).toDistr =
      (u.val k).toDistr := by
  rw [BesselPotentialSpace.toDistr_smulLeftCLMOfLE,
    ← A.localization_besselPotentialToDistribution u k]
  exact A.smulLeftCLM_localization_of_eqOn_one φ.hasTemperateGrowth (hφ k.1) k.2 _

variable (s) in
/-- *The inclusion $`H^{s,p} \subseteq H^{s,q}`* of the Bessel-potential spaces of {lean}`A`, for
$`1 < q \le p < \infty`. In every component it is multiplication by a Schwartz function equal to
$`1` on the chart supports, from $`H^{s,p}(E, \mathbb{C})` to $`H^{s,q}(E, \mathbb{C})`
({name}`BesselPotentialSpace.smulLeftCLMOfLE`), which does not change the component as a tempered
distribution
({forward}`TauCeti.SquareChartPartition.toDistr_besselPotentialExponentInclusion_apply`). It
represents the same functional on bundle tests
({forward}`TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialExponentInclusion`).
-/
def besselPotentialExponentInclusion (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) :
    A.besselPotentialSpace s p →L[ℝ] A.besselPotentialSpace s q :=
  A.besselPotentialMapOfToDistrEq
    (BesselPotentialSpace.smulLeftCLMOfLE hq hp_top hqp
      A.exists_schwartzMap_eqOn_one_chartSupport.choose)
    (A.toDistr_smulLeftCLMOfLE_apply_of_eqOn_one hq hp_top hqp
      A.exists_schwartzMap_eqOn_one_chartSupport.choose_spec)

/-- The inclusion $`H^{s,p} \subseteq H^{s,q}` does not change the components of an element as
tempered distributions. -/
@[simp]
theorem toDistr_besselPotentialExponentInclusion_apply (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hqp : q ≤ p) (u : A.besselPotentialSpace s p) (k : ι × Fin (Module.finrank ℝ F)) :
    ((A.besselPotentialExponentInclusion s hq hp_top hqp u).val k).toDistr = (u.val k).toDistr := by
  rw [besselPotentialExponentInclusion, besselPotentialMapOfToDistrEq_apply]
  exact A.toDistr_smulLeftCLMOfLE_apply_of_eqOn_one hq hp_top hqp
    A.exists_schwartzMap_eqOn_one_chartSupport.choose_spec u k

/-- The inclusion $`H^{s,p} \subseteq H^{s,q}` does not change the represented functional on bundle
tests. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialExponentInclusion (hq : 1 < q)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (u : A.besselPotentialSpace s p) :
    A.besselPotentialToDistribution s q (A.besselPotentialExponentInclusion s hq hp_top hqp u) =
      A.besselPotentialToDistribution s p u :=
  A.besselPotentialToDistribution_besselPotentialMapOfToDistrEq _ _ u

@[simp]
theorem besselPotentialExponentInclusion_ofMemBesselPotential (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hqp : q ≤ p) {T : BundleTest I F V →L_c[ℝ] ℝ} (hT : A.MemBesselPotential s p T) :
    A.besselPotentialExponentInclusion s hq hp_top hqp (A.ofMemBesselPotential hT) =
      A.ofMemBesselPotential (hT.mono_exponent hq hp_top hqp) :=
  A.besselPotentialToDistribution_injective (by simp)

theorem besselPotentialExponentInclusion_injective (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hqp : q ≤ p) :
    Function.Injective (A.besselPotentialExponentInclusion s hq hp_top hqp) :=
  A.besselPotentialMapOfToDistrEq_injective _ _

@[simp]
theorem besselPotentialExponentInclusion_self (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (u : A.besselPotentialSpace s p) :
    A.besselPotentialExponentInclusion s hp hp_top le_rfl u = u :=
  A.besselPotentialToDistribution_injective (by simp)

@[simp]
theorem besselPotentialExponentInclusion_besselPotentialExponentInclusion {t : ℝ≥0∞}
    [Fact (1 ≤ t)] (hq : 1 < q) (ht : 1 < t) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p)
    (htq : t ≤ q)
    (u : A.besselPotentialSpace s p) :
    A.besselPotentialExponentInclusion s ht (ne_top_of_le_ne_top hp_top hqp) htq
        (A.besselPotentialExponentInclusion s hq hp_top hqp u) =
      A.besselPotentialExponentInclusion s ht hp_top (htq.trans hqp) u :=
  A.besselPotentialToDistribution_injective (by simp)

/-- The inclusions $`H^{s,p} \subseteq H^{s,q}` lowering the exponent commute with the inclusions
$`H^{s,p} \subseteq H^{r,p}` lowering the order. -/
theorem besselPotentialInclusion_besselPotentialExponentInclusion {r : ℝ} (h : r ≤ s)
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (u : A.besselPotentialSpace s p) :
    A.besselPotentialInclusion h (A.besselPotentialExponentInclusion s hq hp_top hqp u) =
      A.besselPotentialExponentInclusion r hq hp_top hqp (A.besselPotentialInclusion h u) :=
  A.besselPotentialToDistribution_injective (by simp)

/-- *Density of the higher exponents.* For $`1 < q \le p < \infty`, the inclusion
$`H^{s,p} \subseteq H^{s,q}` of the Bessel-potential spaces of {lean}`A` has dense range: the
reconstructions of Schwartz tuples, which are dense in $`H^{s,q}`, lie in its range. -/
theorem denseRange_besselPotentialExponentInclusion (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hqp : q ≤ p) : DenseRange (A.besselPotentialExponentInclusion s hq hp_top hqp) :=
  (A.denseRange_besselPotentialReconstruction_toBesselPotentialSpaceCLM s hq
    (ne_top_of_le_ne_top hp_top hqp)).mono <| by
    rintro _ ⟨f, rfl⟩
    refine ⟨A.besselPotentialReconstruction s (hq.trans_le hqp) hp_top
      (fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM s p (f k)), ?_⟩
    simp only [besselPotentialReconstruction_toBesselPotentialSpaceCLM,
      besselPotentialExponentInclusion_ofMemBesselPotential]

end SquareChartPartition

end TauCeti
