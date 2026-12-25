/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Gluing
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gromov–Wasserstein distance of measured kernels

A _measured kernel_ is a triple $`(X, \mu, \omega)`: a measurable space $`X`, a measure $`\mu` on
it, and a kernel $`\omega : X \times X \to Z` with values in an extended metric space $`Z`. A
metric-measure space is the special case $`Z = \mathbb{R}` and
$`\omega (x, x') = \operatorname{dist} x x'`. Two measured kernels living on different spaces cannot
be compared pointwise; the Gromov–Wasserstein distance compares them through a coupling $`\pi` of
$`\mu` and $`\nu`, measuring how badly $`\pi` distorts the two kernels. For an exponent
$`p : \mathbb{R}\ge0\infty` the *distortion* of $`\pi` is the $`L^p (\pi \otimes \pi)` seminorm

$`\operatorname{dis}_p(\pi) = \lVert (x, y), (x', y') \mapsto \operatorname{edist}(\omega_X(x, x'), \omega_Y(y, y')) \rVert_{L^p (\pi \otimes \pi)}`,

and the *$`p`-Gromov–Wasserstein distance* is its infimum over the couplings of $`\mu` and $`\nu`.
This file defines both, with no factor $`1 / 2`, and proves the axioms of an extended
pseudodistance under finiteness and measurability hypotheses: the distance vanishes from an
almost-everywhere strongly measurable kernel on an s-finite measure to itself, it is symmetric
for a sigma-finite measure on one side, and for $`1 \le p` and a finite middle measure it satisfies
the triangle inequality whenever the two couplings glue along the middle carrier, in particular
when the third carrier is standard Borel.

As for
{name (scope := "TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic")}`TauCeti.wassersteinEDist`,
the objective is an {name}`MeasureTheory.eLpNorm`, so the exponent $`p = \infty` is a case of the
definition: there the distortion is the $`\pi \otimes \pi`-essential supremum of the kernel
discrepancy. For $`0 < p < \infty` the $`p`-th power of the distance is the infimum of the integrals
$`\int\int \operatorname{edist}(\omega_X(x, x'), \omega_Y(y, y'))^p \, d(\pi \otimes \pi)`.

The kernels are only assumed almost-everywhere strongly measurable,
{name}`MeasureTheory.AEStronglyMeasurable` for ωX and {name}`MeasureTheory.Measure.prod` μ μ: this
gives the kernel an essentially separable range, so no separability, completeness or measurable
structure is required of the target $`Z`, and no topology is required of $`X`. The measures are raw
{name}`MeasureTheory.Measure`s, as for the Wasserstein distance; the theorems take the finiteness
instances they use.

## Main definitions

* {forward}`TauCeti.gromovWassersteinDistortion` of p, ωX, ωY and π — the $`L^p (\pi \otimes \pi)`
  seminorm of $`\operatorname{edist}(\omega_X(x, x'), \omega_Y(y, y'))`.
* {forward}`TauCeti.gromovWassersteinEDist` of p, μ, ωX, ν and ωY — the infimum of the distortion
  over the couplings $`\pi` of $`\mu` and $`\nu`.

## Main statements

* {forward}`TauCeti.gromovWassersteinEDist_le`, {forward}`TauCeti.le_gromovWassersteinEDist` and
  {forward}`TauCeti.gromovWassersteinEDist_lt_iff` — the universal property of the infimum;
* {forward}`TauCeti.gromovWassersteinDistortion_map_prodMk_of_aemeasurable` and
  {forward}`TauCeti.gromovWassersteinDistortion_map_prodMk` — the distortion of the plan
  $`(f, g)_\# \gamma` induced by two parametrizations $`f`, $`g` of the marginals, read on
  $`\gamma \otimes \gamma`, with
  {forward}`TauCeti.gromovWassersteinEDist_le_eLpNorm_of_aemeasurable`,
  {forward}`TauCeti.gromovWassersteinEDist_le_eLpNorm` and
  {forward}`TauCeti.tendsto_gromovWassersteinEDist_zero_of_tendsto_eLpNorm` the resulting distance
  bound and convergence criterion;
* {forward}`TauCeti.gromovWassersteinEDist_rpow` and {forward}`TauCeti.gromovWassersteinEDist_top` —
  the integral-of-a-power formula for $`0 < p < \infty` and the essential-supremum formula for
  $`p = \infty`;
* {forward}`TauCeti.gromovWassersteinDistortion_congr_ae` and
  {forward}`TauCeti.gromovWassersteinEDist_congr_ae` — invariance under almost-everywhere
  modification of the kernels;
* {forward}`TauCeti.gromovWassersteinDistortion_eq_zero_iff` — for a weak extended metric target and
  a nonzero exponent, zero distortion is exactly almost-everywhere equality of the pulled-back
  kernels;
* {forward}`TauCeti.gromovWassersteinEDist_comp_prodMap_eq_zero` — a measured kernel and its
  pullback along a measure-preserving map are at distance $`0`;
* {forward}`TauCeti.gromovWassersteinEDist_eq_zero_of_ae_eq_comp_prodMap` — the same conclusion when
  the source kernel agrees almost everywhere with the pullback;
* {forward}`TauCeti.gromovWassersteinEDist_self`, {forward}`TauCeti.gromovWassersteinEDist_comm` and
  {forward}`TauCeti.gromovWassersteinEDist_triangle` — the axioms of an extended pseudodistance, the
  triangle inequality for a standard Borel third carrier, from the general form
  {forward}`TauCeti.gromovWassersteinEDist_triangle_of_exists_glue` for any carriers along which the
  two couplings glue;
* {forward}`TauCeti.gromovWassersteinEDist_dirac_left` and
  {forward}`TauCeti.gromovWassersteinEDist_dirac_right` — the distance to a one-point measured
  kernel $`(\{y\}, \delta_y, \omega)` is the $`L^p (\mu \otimes \mu)` size
  $`\lVert \operatorname{edist}(\omega_X(\cdot), \omega(y, y)) \rVert_{L^p (\mu \otimes \mu)}` of
  $`\omega_X` about the point $`\omega (y, y)`.

## Implementation notes

The distance is an iterated {name}`iInf` over plans and over proofs of {name}`TauCeti.IsCoupling`,
matching
{name (scope := "TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic")}`TauCeti.wassersteinEDist`:
two measures with no coupling, for instance finite measures of different total mass, are at distance
$`\infty`.

The distance is not a metric on measured kernels: a kernel and its pullback along a
measure-preserving map are at distance $`0`
({forward}`TauCeti.gromovWassersteinEDist_comp_prodMap_eq_zero`), and so are two kernels agreeing
almost everywhere. Under the hypotheses above (finite measures, almost-everywhere strongly
measurable kernels, $`1 \le p` and gluing carriers) it behaves as an extended pseudometric.

Some sources, among them Bauer, Mémoli, Needham and Nishino, put a factor $`1 / 2` in front of the
infimum; the distance here is twice theirs.

## References

* F. Mémoli, _Gromov–Wasserstein distances and the metric approach to object matching_, Found.
  Comput. Math. 11 (2011), where the distance is defined on metric-measure spaces as an infimum
  of distortions over couplings and the triangle inequality is proved by gluing.
* K.-T. Sturm, *The space of spaces: curvature bounds and gradient flows on the space of metric
  measure spaces*, Mem. Amer. Math. Soc. 290 (2023).
* M. Bauer, F. Mémoli, T. Needham and M. Nishino, _The Z-Gromov–Wasserstein distance_, J. Mach.
  Learn. Res. 26 (2025), for kernels with values in a general metric space $`Z`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X Y W Ω Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
  [MeasurableSpace Ω] {p : ℝ≥0∞} {a : ℝ≥0∞}

section EDist

variable [EDist Z] {μ : Measure X} {ν : Measure Y} {ωX ωX' : X × X → Z} {ωY ωY' : Y × Y → Z}
  {π : Measure (X × Y)}

/-- The *{lean}`p`-distortion* of a plan {lean}`π` on $`X \times Y` between the kernels {lean}`ωX`
and {lean}`ωY`: the $`L^p (\pi \otimes \pi)` seminorm of the kernel discrepancy
{lean}`fun ((x, y), (x', y')) => edist (ωX (x, x')) (ωY (y, y'))`. -/
def gromovWassersteinDistortion (p : ℝ≥0∞) (ωX : X × X → Z) (ωY : Y × Y → Z)
    (π : Measure (X × Y)) : ℝ≥0∞ :=
  eLpNorm (fun q : (X × Y) × (X × Y) ↦ edist (ωX (q.1.1, q.2.1)) (ωY (q.1.2, q.2.2))) p
    (π.prod π)

theorem gromovWassersteinDistortion_def (p : ℝ≥0∞) (ωX : X × X → Z) (ωY : Y × Y → Z)
    (π : Measure (X × Y)) :
    gromovWassersteinDistortion p ωX ωY π =
      eLpNorm (fun q : (X × Y) × (X × Y) ↦ edist (ωX (q.1.1, q.2.1)) (ωY (q.1.2, q.2.2))) p
        (π.prod π) :=
  (rfl)

/-- The *{lean}`p`-Gromov–Wasserstein distance* of the measured kernels {lean}`(X, μ, ωX)` and
{lean}`(Y, ν, ωY)`: the infimum, over the couplings $`\pi` of {lean}`μ` and {lean}`ν`, of the
distortion {forward}`TauCeti.gromovWassersteinDistortion` of p, ωX, ωY and π.

It is $`\infty` when {lean}`μ` and {lean}`ν` have no coupling at all. No factor $`1 / 2` is
included. -/
def gromovWassersteinEDist (p : ℝ≥0∞) (μ : Measure X) (ωX : X × X → Z) (ν : Measure Y)
    (ωY : Y × Y → Z) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × Y)) (_ : IsCoupling π μ ν), gromovWassersteinDistortion p ωX ωY π

theorem gromovWassersteinEDist_def (p : ℝ≥0∞) (μ : Measure X) (ωX : X × X → Z) (ν : Measure Y)
    (ωY : Y × Y → Z) :
    gromovWassersteinEDist p μ ωX ν ωY =
      ⨅ (π : Measure (X × Y)) (_ : IsCoupling π μ ν), gromovWassersteinDistortion p ωX ωY π :=
  (rfl)

/-- Every coupling bounds the Gromov–Wasserstein distance from above by its distortion. -/
theorem gromovWassersteinEDist_le (hπ : IsCoupling π μ ν) (p : ℝ≥0∞) (ωX : X × X → Z)
    (ωY : Y × Y → Z) :
    gromovWassersteinEDist p μ ωX ν ωY ≤ gromovWassersteinDistortion p ωX ωY π :=
  iInf₂_le π hπ

/-- A bound valid on the distortion of every coupling bounds the Gromov–Wasserstein distance
from below. -/
theorem le_gromovWassersteinEDist
    (h : ∀ π, IsCoupling π μ ν → a ≤ gromovWassersteinDistortion p ωX ωY π) :
    a ≤ gromovWassersteinEDist p μ ωX ν ωY :=
  le_iInf₂ h

/-- The Gromov–Wasserstein distance is below a threshold exactly when the distortion of some
coupling is. -/
theorem gromovWassersteinEDist_lt_iff :
    gromovWassersteinEDist p μ ωX ν ωY < a ↔
      ∃ π, IsCoupling π μ ν ∧ gromovWassersteinDistortion p ωX ωY π < a := by
  simp only [gromovWassersteinEDist_def, iInf_lt_iff, exists_prop]

/-- The distortion of a coupling does not see a modification of either kernel on a null set. -/
theorem gromovWassersteinDistortion_congr_ae [SFinite π] (hπ : IsCoupling π μ ν)
    (hX : ωX =ᵐ[μ.prod μ] ωX') (hY : ωY =ᵐ[ν.prod ν] ωY') (p : ℝ≥0∞) :
    gromovWassersteinDistortion p ωX ωY π = gromovWassersteinDistortion p ωX' ωY' π := by
  have hX' := (hπ.measurePreserving_fst.prod hπ.measurePreserving_fst).quasiMeasurePreserving
    |>.ae_eq_comp hX
  have hY' := (hπ.measurePreserving_snd.prod hπ.measurePreserving_snd).quasiMeasurePreserving
    |>.ae_eq_comp hY
  rw [gromovWassersteinDistortion_def, gromovWassersteinDistortion_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hX', hY'] with q hqX hqY
  simp only [Function.comp_apply, Prod.map_def] at hqX hqY
  rw [hqX, hqY]

/-- The Gromov–Wasserstein distance does not see a modification of either kernel on a null set. -/
theorem gromovWassersteinEDist_congr_ae [SigmaFinite μ] (hX : ωX =ᵐ[μ.prod μ] ωX')
    (hY : ωY =ᵐ[ν.prod ν] ωY') (p : ℝ≥0∞) :
    gromovWassersteinEDist p μ ωX ν ωY = gromovWassersteinEDist p μ ωX' ν ωY' := by
  rw [gromovWassersteinEDist_def, gromovWassersteinEDist_def]
  refine iInf_congr fun π ↦ iInf_congr fun hπ ↦ ?_
  have : SigmaFinite π := SigmaFinite.of_map π measurable_fst.aemeasurable
    (by rw [← Measure.fst, hπ.fst_eq]; infer_instance)
  exact gromovWassersteinDistortion_congr_ae hπ hX hY p

/-- Exchanging the two arguments of both kernels does not change the distortion of a plan. -/
theorem gromovWassersteinDistortion_comp_swap [SFinite π] (p : ℝ≥0∞) :
    gromovWassersteinDistortion p (ωX ∘ Prod.swap) (ωY ∘ Prod.swap) π =
      gromovWassersteinDistortion p ωX ωY π := by
  have he := (MeasurableEquiv.prodComm : (X × Y) × (X × Y) ≃ᵐ _).measurableEmbedding
  have hswap : (π.prod π).map MeasurableEquiv.prodComm = π.prod π := Measure.prod_swap
  rw [gromovWassersteinDistortion_def, gromovWassersteinDistortion_def]
  conv_rhs => rw [← hswap, he.eLpNorm_map_measure]
  -- Both integrands evaluate the kernels at the exchanged pair; they agree by unfolding `∘`.
  rfl

/-- Exchanging the two arguments of both kernels does not change their Gromov–Wasserstein
distance. The outgoing and incoming views of a measured kernel are therefore compared by the same
distance. -/
theorem gromovWassersteinEDist_comp_swap (p : ℝ≥0∞) (μ : Measure X) [SigmaFinite μ]
    (ωX : X × X → Z) (ν : Measure Y) (ωY : Y × Y → Z) :
    gromovWassersteinEDist p μ (ωX ∘ Prod.swap) ν (ωY ∘ Prod.swap) =
      gromovWassersteinEDist p μ ωX ν ωY := by
  simp only [gromovWassersteinEDist_def]
  refine iInf_congr fun π ↦ iInf_congr fun hπ ↦ ?_
  have : SigmaFinite π := SigmaFinite.of_map π measurable_fst.aemeasurable
    (by rw [← Measure.fst, hπ.fst_eq]; infer_instance)
  exact gromovWassersteinDistortion_comp_swap p

end EDist

section TopologicalSpace

variable [TopologicalSpace Z] {μ : Measure X} {ν : Measure Y} {ωX : X × X → Z} {ωY : Y × Y → Z}
  {π : Measure (X × Y)}

/-- The pair of kernel values {lean}`fun ((x, y), (x', y')) => (ωX (x, x'), ωY (y, y'))` is
almost-everywhere strongly measurable for the square of a coupling. -/
theorem IsCoupling.aestronglyMeasurable_kernel_prodMk [SFinite π] (hπ : IsCoupling π μ ν)
    (hωX : AEStronglyMeasurable ωX (μ.prod μ)) (hωY : AEStronglyMeasurable ωY (ν.prod ν)) :
    AEStronglyMeasurable (fun q : (X × Y) × (X × Y) ↦ (ωX (q.1.1, q.2.1), ωY (q.1.2, q.2.2)))
      (π.prod π) :=
  (hωX.comp_quasiMeasurePreserving
    (hπ.measurePreserving_fst.prod hπ.measurePreserving_fst).quasiMeasurePreserving).prodMk
    (hωY.comp_quasiMeasurePreserving
      (hπ.measurePreserving_snd.prod hπ.measurePreserving_snd).quasiMeasurePreserving)

section WeakPseudoEMetricSpace

variable [WeakPseudoEMetricSpace Z]

/-- Exchanging the two coordinates of a plan exchanges the roles of the two kernels and does not
change the distortion. -/
theorem gromovWassersteinDistortion_map_swap [SFinite π] (p : ℝ≥0∞) :
    gromovWassersteinDistortion p ωY ωX (π.map Prod.swap) =
      gromovWassersteinDistortion p ωX ωY π := by
  have he : MeasurableEmbedding (Prod.map (Prod.swap : X × Y → Y × X) Prod.swap) :=
    (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X).measurableEmbedding.prodMap
      (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X).measurableEmbedding
  rw [gromovWassersteinDistortion_def, gromovWassersteinDistortion_def,
    Measure.map_prod_map π π measurable_swap measurable_swap, he.eLpNorm_map_measure]
  exact eLpNorm_congr_ae (.of_forall fun q ↦ edist_comm _ _)

/-- *Symmetry.* Exchanging the two measured kernels does not change their Gromov–Wasserstein
distance. -/
theorem gromovWassersteinEDist_comm (p : ℝ≥0∞) (μ : Measure X) [SigmaFinite μ]
    (ωX : X × X → Z) (ν : Measure Y) (ωY : Y × Y → Z) :
    gromovWassersteinEDist p μ ωX ν ωY = gromovWassersteinEDist p ν ωY μ ωX := by
  refine le_antisymm (le_gromovWassersteinEDist fun σ hσ ↦ ?_)
    (le_gromovWassersteinEDist fun π hπ ↦ ?_)
  · have : SigmaFinite σ := SigmaFinite.of_map σ measurable_snd.aemeasurable
      (by rw [← Measure.snd, hσ.snd_eq]; infer_instance)
    exact (gromovWassersteinEDist_le hσ.swap p ωX ωY).trans_eq
      (gromovWassersteinDistortion_map_swap p)
  · have : SigmaFinite π := SigmaFinite.of_map π measurable_fst.aemeasurable
      (by rw [← Measure.fst, hπ.fst_eq]; infer_instance)
    exact (gromovWassersteinEDist_le hπ.swap p ωY ωX).trans_eq
      (gromovWassersteinDistortion_map_swap p)

end WeakPseudoEMetricSpace

section WeakEMetricSpace

variable [WeakEMetricSpace Z]

/-- At a nonzero exponent, zero distortion means that the two pulled-back kernels agree
almost everywhere. No integrability or finiteness hypothesis is needed. -/
theorem gromovWassersteinDistortion_eq_zero_iff (hp : p ≠ 0) :
    gromovWassersteinDistortion p ωX ωY π = 0 ↔
      (fun q : (X × Y) × (X × Y) ↦ ωX (q.1.1, q.2.1)) =ᵐ[π.prod π]
        (fun q ↦ ωY (q.1.2, q.2.2)) := by
  rw [gromovWassersteinDistortion_def, eLpNorm_eq_zero_iff hp]
  simp only [Filter.EventuallyEq, Pi.zero_apply, edist_eq_zero]

end WeakEMetricSpace

end TopologicalSpace

section PseudoEMetricSpace

variable [PseudoEMetricSpace Z] {μ : Measure X} {ν : Measure Y} {ρ : Measure W}
  {ωX : X × X → Z} {ωY : Y × Y → Z} {ωW : W × W → Z} {π : Measure (X × Y)}

/-- Kernels reparametrized by two almost-everywhere measurable maps out of a common space
$`(\Omega, \gamma)` pushing {lean}`γ` to {lean}`μ` and {lean}`ν` give an almost-everywhere strongly
measurable discrepancy on $`\gamma \otimes \gamma`. -/
theorem aestronglyMeasurable_edist_comp_of_aemeasurable {γ : Measure Ω} [SFinite γ] {f : Ω → X}
    {g : Ω → Y} (hf : AEMeasurable f γ) (hg : AEMeasurable g γ)
    (hfμ : γ.map f = μ) (hgν : γ.map g = ν)
    (hωX : AEStronglyMeasurable ωX (μ.prod μ)) (hωY : AEStronglyMeasurable ωY (ν.prod ν)) :
    AEStronglyMeasurable (fun q : Ω × Ω ↦ edist (ωX (f q.1, f q.2)) (ωY (g q.1, g q.2)))
      (γ.prod γ) := by
  have hX : AEStronglyMeasurable (ωX ∘ Prod.map f f) (γ.prod γ) := by
    rw [← hfμ, Measure.map_prod_map_of_aemeasurable γ γ hf hf] at hωX
    exact hωX.comp_aemeasurable (hf.prodMap hf)
  have hY : AEStronglyMeasurable (ωY ∘ Prod.map g g) (γ.prod γ) := by
    rw [← hgν, Measure.map_prod_map_of_aemeasurable γ γ hg hg] at hωY
    exact hωY.comp_aemeasurable (hg.prodMap hg)
  exact continuous_edist.comp_aestronglyMeasurable₂ hX hY

/-- Kernels reparametrized by two measure-preserving maps out of a common space $`(\Omega, \gamma)`
give an almost-everywhere strongly measurable discrepancy on $`\gamma \otimes \gamma`. -/
theorem aestronglyMeasurable_edist_comp {γ : Measure Ω} [SFinite γ] {f : Ω → X}
    {g : Ω → Y} (hf : MeasurePreserving f γ μ) (hg : MeasurePreserving g γ ν)
    (hωX : AEStronglyMeasurable ωX (μ.prod μ)) (hωY : AEStronglyMeasurable ωY (ν.prod ν)) :
    AEStronglyMeasurable (fun q : Ω × Ω ↦ edist (ωX (f q.1, f q.2)) (ωY (g q.1, g q.2)))
      (γ.prod γ) :=
  aestronglyMeasurable_edist_comp_of_aemeasurable hf.aemeasurable hg.aemeasurable
    hf.map_eq hg.map_eq hωX hωY

/-- The kernel discrepancy integrated in the distortion of a coupling is almost-everywhere
strongly measurable for the square of the coupling. -/
theorem IsCoupling.aestronglyMeasurable_edist [SFinite π] (hπ : IsCoupling π μ ν)
    (hωX : AEStronglyMeasurable ωX (μ.prod μ)) (hωY : AEStronglyMeasurable ωY (ν.prod ν)) :
    AEStronglyMeasurable
      (fun q : (X × Y) × (X × Y) ↦ edist (ωX (q.1.1, q.2.1)) (ωY (q.1.2, q.2.2))) (π.prod π) :=
  aestronglyMeasurable_edist_comp hπ.measurePreserving_fst hπ.measurePreserving_snd
    hωX hωY

/-- For a coupling, the $`\infty`-distortion is at most {lean}`c` exactly when the indicator of the
set where the kernel discrepancy exceeds {lean}`c` has zero integral against the square of the
coupling. -/
theorem gromovWassersteinDistortion_top_le_iff [SFinite π]
    (hωX : AEStronglyMeasurable ωX (μ.prod μ)) (hωY : AEStronglyMeasurable ωY (ν.prod ν))
    (hπ : IsCoupling π μ ν) (c : ℝ≥0∞) :
    gromovWassersteinDistortion ∞ ωX ωY π ≤ c ↔
      ∫⁻ q, (Ioi c).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (edist (ωX (q.1.1, q.2.1)) (ωY (q.1.2, q.2.2))) ∂(π.prod π) = 0 := by
  have hmeas := hπ.aestronglyMeasurable_edist hωX hωY
  have hind : AEMeasurable (fun q : (X × Y) × (X × Y) ↦ (Ioi c).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) (edist (ωX (q.1.1, q.2.1)) (ωY (q.1.2, q.2.2)))) (π.prod π) :=
    (measurable_const.indicator measurableSet_Ioi).comp_aemeasurable hmeas.aemeasurable
  rw [gromovWassersteinDistortion_def, eLpNorm_exponent_top hmeas, lintegral_eq_zero_iff' hind]
  refine ⟨fun h ↦ ?_, fun h ↦ eLpNormEssSup_le_of_ae_eNorm_bound ?_⟩
  · filter_upwards [ae_le_eLpNormEssSup (f := fun q : (X × Y) × (X × Y) ↦
      edist (ωX (q.1.1, q.2.1)) (ωY (q.1.2, q.2.2)))] with q hq
    simpa using (hq.trans h).not_gt
  · filter_upwards [h] with q hq
    simpa using hq

/-- *Distortion of an a.e.-measurable parametrized plan.* If almost-everywhere measurable maps
{lean}`f` and {lean}`g` push an s-finite measure {lean}`γ` on {lean}`Ω` forward to {lean}`μ` and
{lean}`ν`, the plan $`(f, g)_\# \gamma` couples them, and its distortion is the
$`L^p (\gamma \otimes \gamma)` seminorm of the discrepancy of the two pulled-back kernels. -/
theorem gromovWassersteinDistortion_map_prodMk_of_aemeasurable {γ : Measure Ω} [SFinite γ]
    {f : Ω → X} {g : Ω → Y} (hf : AEMeasurable f γ) (hg : AEMeasurable g γ)
    (hfμ : γ.map f = μ) (hgν : γ.map g = ν)
    (hωX : AEStronglyMeasurable ωX (μ.prod μ)) (hωY : AEStronglyMeasurable ωY (ν.prod ν))
    (p : ℝ≥0∞) :
    gromovWassersteinDistortion p ωX ωY (γ.map fun w ↦ (f w, g w)) =
      eLpNorm (fun q : Ω × Ω ↦ edist (ωX (f q.1, f q.2)) (ωY (g q.1, g q.2))) p (γ.prod γ) := by
  have hfg : AEMeasurable (fun w ↦ (f w, g w)) γ := hf.prodMk hg
  have hmeas :=
    (isCoupling_map_prodMk_of_aemeasurable hf hg hfμ hgν).aestronglyMeasurable_edist hωX hωY
  rw [Measure.map_prod_map_of_aemeasurable γ γ hfg hfg] at hmeas
  rw [gromovWassersteinDistortion_def, Measure.map_prod_map_of_aemeasurable γ γ hfg hfg,
    eLpNorm_map_measure hmeas (hfg.prodMap hfg)]
  rfl

/-- *Distortion of a parametrized plan.* If {lean}`f` and {lean}`g` push a measure {lean}`γ` on
{lean}`Ω` forward to {lean}`μ` and {lean}`ν`, the plan $`(f, g)_\# \gamma` couples them, and its
distortion is the $`L^p (\gamma \otimes \gamma)` seminorm of the discrepancy of the two pulled-back
kernels. -/
theorem gromovWassersteinDistortion_map_prodMk {γ : Measure Ω} [SFinite γ] {f : Ω → X}
    {g : Ω → Y} (hf : MeasurePreserving f γ μ) (hg : MeasurePreserving g γ ν)
    (hωX : AEStronglyMeasurable ωX (μ.prod μ)) (hωY : AEStronglyMeasurable ωY (ν.prod ν))
    (p : ℝ≥0∞) :
    gromovWassersteinDistortion p ωX ωY (γ.map fun w ↦ (f w, g w)) =
      eLpNorm (fun q : Ω × Ω ↦ edist (ωX (f q.1, f q.2)) (ωY (g q.1, g q.2))) p (γ.prod γ) :=
  gromovWassersteinDistortion_map_prodMk_of_aemeasurable hf.aemeasurable hg.aemeasurable
    hf.map_eq hg.map_eq hωX hωY p

/-- *The common-parametrization bound* for almost-everywhere measurable parametrizations: if
{lean}`f` and {lean}`g` push an s-finite measure {lean}`γ` on {lean}`Ω` forward to {lean}`μ` and
{lean}`ν`, the Gromov–Wasserstein distance of {lean}`(X, μ, ωX)` and {lean}`(Y, ν, ωY)` is at most
the $`L^p (\gamma \otimes \gamma)` seminorm of the discrepancy of the pulled-back kernels. -/
theorem gromovWassersteinEDist_le_eLpNorm_of_aemeasurable {γ : Measure Ω} [SFinite γ] {f : Ω → X}
    {g : Ω → Y} (hf : AEMeasurable f γ) (hg : AEMeasurable g γ)
    (hfμ : γ.map f = μ) (hgν : γ.map g = ν)
    (hωX : AEStronglyMeasurable ωX (μ.prod μ)) (hωY : AEStronglyMeasurable ωY (ν.prod ν))
    (p : ℝ≥0∞) :
    gromovWassersteinEDist p μ ωX ν ωY ≤
      eLpNorm (fun q : Ω × Ω ↦ edist (ωX (f q.1, f q.2)) (ωY (g q.1, g q.2))) p (γ.prod γ) := by
  rw [← gromovWassersteinDistortion_map_prodMk_of_aemeasurable hf hg hfμ hgν hωX hωY]
  exact gromovWassersteinEDist_le (isCoupling_map_prodMk_of_aemeasurable hf hg hfμ hgν) p ωX ωY

/-- *The common-parametrization bound.* If {lean}`f` and {lean}`g` push a measure {lean}`γ` on
{lean}`Ω` forward to {lean}`μ` and {lean}`ν`, the Gromov–Wasserstein distance of {lean}`(X, μ, ωX)`
and {lean}`(Y, ν, ωY)` is at most the $`L^p (\gamma \otimes \gamma)` seminorm of the discrepancy of
the pulled-back kernels. -/
theorem gromovWassersteinEDist_le_eLpNorm {γ : Measure Ω} [SFinite γ] {f : Ω → X} {g : Ω → Y}
    (hf : MeasurePreserving f γ μ) (hg : MeasurePreserving g γ ν)
    (hωX : AEStronglyMeasurable ωX (μ.prod μ)) (hωY : AEStronglyMeasurable ωY (ν.prod ν))
    (p : ℝ≥0∞) :
    gromovWassersteinEDist p μ ωX ν ωY ≤
      eLpNorm (fun q : Ω × Ω ↦ edist (ωX (f q.1, f q.2)) (ωY (g q.1, g q.2))) p (γ.prod γ) :=
  gromovWassersteinEDist_le_eLpNorm_of_aemeasurable hf.aemeasurable hg.aemeasurable
    hf.map_eq hg.map_eq hωX hωY p

/-- *Gromov–Wasserstein convergence from a common a.e.-measurable parametrization.* Along any filter
{lean}`l`, if $`f i : \Omega \to X' i` and $`g : \Omega \to Y` push one s-finite measure {lean}`γ`
forward to $`\mu' i` (eventually along {lean}`l`) and {lean}`ν`, and the
$`L^p (\gamma \otimes \gamma)` discrepancy between the pulled-back kernels tends to zero, then
{lean}`fun i => gromovWassersteinEDist p (μ' i) (ω' i) ν ωY` tends to zero. -/
theorem tendsto_gromovWassersteinEDist_zero_of_tendsto_eLpNorm_of_aemeasurable {ι : Type*}
    {l : Filter ι} {X' : ι → Type*} [∀ i, MeasurableSpace (X' i)]
    {μ' : (i : ι) → Measure (X' i)} {ω' : (i : ι) → X' i × X' i → Z}
    {γ : Measure Ω} [SFinite γ] {f : (i : ι) → Ω → X' i} {g : Ω → Y}
    (hf : ∀ᶠ i in l, AEMeasurable (f i) γ) (hg : AEMeasurable g γ)
    (hfμ : ∀ᶠ i in l, γ.map (f i) = μ' i) (hgν : γ.map g = ν)
    (hω' : ∀ᶠ i in l, AEStronglyMeasurable (ω' i) ((μ' i).prod (μ' i)))
    (hωY : AEStronglyMeasurable ωY (ν.prod ν))
    (hlim : Tendsto
      (fun i ↦ eLpNorm (fun q : Ω × Ω ↦ edist (ω' i (f i q.1, f i q.2)) (ωY (g q.1, g q.2)))
        p (γ.prod γ)) l (𝓝 0)) :
    Tendsto (fun i ↦ gromovWassersteinEDist p (μ' i) (ω' i) ν ωY) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hf, hfμ, hω'] with i hfi hfμi hω'i
  exact gromovWassersteinEDist_le_eLpNorm_of_aemeasurable hfi hg hfμi hgν hω'i hωY p

/-- *Gromov–Wasserstein convergence from a common parametrization.* Along any filter {lean}`l`, if
measure-preserving maps $`f i : \Omega \to X' i` (eventually along {lean}`l`) and
$`g : \Omega \to Y` push one s-finite measure {lean}`γ` forward to $`\mu' i` and {lean}`ν`, and the
$`L^p (\gamma \otimes \gamma)` discrepancy between the pulled-back kernels tends to zero, then
{lean}`fun i => gromovWassersteinEDist p (μ' i) (ω' i) ν ωY` tends to zero. -/
theorem tendsto_gromovWassersteinEDist_zero_of_tendsto_eLpNorm {ι : Type*}
    {l : Filter ι} {X' : ι → Type*} [∀ i, MeasurableSpace (X' i)]
    {μ' : (i : ι) → Measure (X' i)} {ω' : (i : ι) → X' i × X' i → Z}
    {γ : Measure Ω} [SFinite γ] {f : (i : ι) → Ω → X' i} {g : Ω → Y}
    (hf : ∀ᶠ i in l, MeasurePreserving (f i) γ (μ' i)) (hg : MeasurePreserving g γ ν)
    (hω' : ∀ᶠ i in l, AEStronglyMeasurable (ω' i) ((μ' i).prod (μ' i)))
    (hωY : AEStronglyMeasurable ωY (ν.prod ν))
    (hlim : Tendsto
      (fun i ↦ eLpNorm (fun q : Ω × Ω ↦ edist (ω' i (f i q.1, f i q.2)) (ωY (g q.1, g q.2)))
        p (γ.prod γ)) l (𝓝 0)) :
    Tendsto (fun i ↦ gromovWassersteinEDist p (μ' i) (ω' i) ν ωY) l (𝓝 0) :=
  tendsto_gromovWassersteinEDist_zero_of_tendsto_eLpNorm_of_aemeasurable
    (hf.mono fun _ h ↦ h.aemeasurable) hg.aemeasurable (hf.mono fun _ h ↦ h.map_eq) hg.map_eq
    hω' hωY hlim

/-- For $`0 < p < \infty`, the {lean}`p`-th power of the Gromov–Wasserstein distance is the infimum
over couplings $`\pi` of
$`\int\int \operatorname{edist}(\omega_X(x, x'), \omega_Y(y, y'))^p \, d(\pi \otimes \pi)`. -/
theorem gromovWassersteinEDist_rpow (hp0 : p ≠ 0) (hp : p ≠ ∞) [SigmaFinite μ]
    (hωX : AEStronglyMeasurable ωX (μ.prod μ)) (hωY : AEStronglyMeasurable ωY (ν.prod ν)) :
    gromovWassersteinEDist p μ ωX ν ωY ^ p.toReal =
      ⨅ (π : Measure (X × Y)) (_ : IsCoupling π μ ν),
        ∫⁻ q, edist (ωX (q.1.1, q.2.1)) (ωY (q.1.2, q.2.2)) ^ p.toReal ∂(π.prod π) := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [gromovWassersteinEDist_def, ← ENNReal.orderIsoRpow_apply p.toReal hr,
    OrderIso.map_iInf]
  refine iInf_congr fun π ↦ ?_
  rw [OrderIso.map_iInf]
  refine iInf_congr fun hπ ↦ ?_
  have : SigmaFinite π := SigmaFinite.of_map π measurable_fst.aemeasurable
    (by rw [← Measure.fst, hπ.fst_eq]; infer_instance)
  rw [ENNReal.orderIsoRpow_apply, gromovWassersteinDistortion_def,
    eLpNorm_rpow_eq_lintegral hp0 hp (hπ.aestronglyMeasurable_edist hωX hωY).aemeasurable]

/-- At exponent $`\infty`, the Gromov–Wasserstein distance is the infimum over couplings $`\pi` of
the $`\pi \otimes \pi`-essential supremum of the kernel discrepancy. -/
theorem gromovWassersteinEDist_top [SigmaFinite μ] (hωX : AEStronglyMeasurable ωX (μ.prod μ))
    (hωY : AEStronglyMeasurable ωY (ν.prod ν)) :
    gromovWassersteinEDist ∞ μ ωX ν ωY =
      ⨅ (π : Measure (X × Y)) (_ : IsCoupling π μ ν),
        eLpNormEssSup (fun q : (X × Y) × (X × Y) ↦ edist (ωX (q.1.1, q.2.1)) (ωY (q.1.2, q.2.2)))
          (π.prod π) := by
  rw [gromovWassersteinEDist_def]
  refine iInf_congr fun π ↦ iInf_congr fun hπ ↦ ?_
  have : SigmaFinite π := SigmaFinite.of_map π measurable_fst.aemeasurable
    (by rw [← Measure.fst, hπ.fst_eq]; infer_instance)
  rw [gromovWassersteinDistortion_def,
    eLpNorm_exponent_top (hπ.aestronglyMeasurable_edist hωX hωY)]

/-- A measured kernel {lean}`(Y, ν, ωY)` and its pullback $`(X, \mu, \omega_Y \circ (f \times f))`
along a measure-preserving map {lean}`f` are at Gromov–Wasserstein distance $`0`. In particular the
Gromov–Wasserstein distance is only an extended pseudodistance on measured kernels. -/
@[simp]
theorem gromovWassersteinEDist_comp_prodMap_eq_zero [SFinite μ] {f : X → Y}
    (hf : MeasurePreserving f μ ν) (hωY : AEStronglyMeasurable ωY (ν.prod ν)) (p : ℝ≥0∞) :
    gromovWassersteinEDist p μ (ωY ∘ Prod.map f f) ν ωY = 0 := by
  refine nonpos_iff_eq_zero.mp ((gromovWassersteinEDist_le_eLpNorm (MeasurePreserving.id μ) hf
    (hωY.comp_quasiMeasurePreserving (hf.prod hf).quasiMeasurePreserving) hωY p).trans_eq ?_)
  simp [Prod.map_def]

/-- A kernel agreeing almost everywhere with a pullback along a measure-preserving map is at
Gromov–Wasserstein distance $`0` from the original measured kernel. -/
theorem gromovWassersteinEDist_eq_zero_of_ae_eq_comp_prodMap [SFinite μ] {f : X → Y}
    {ω : X × X → Z} (hf : MeasurePreserving f μ ν)
    (hωY : AEStronglyMeasurable ωY (ν.prod ν))
    (hω : ω =ᵐ[μ.prod μ] ωY ∘ Prod.map f f) (p : ℝ≥0∞) :
    gromovWassersteinEDist p μ ω ν ωY = 0 := by
  have hωm : AEStronglyMeasurable ω (μ.prod μ) :=
    (hωY.comp_quasiMeasurePreserving (hf.prod hf).quasiMeasurePreserving).congr hω.symm
  have hzero : (fun q : X × X ↦ edist (ω q) (ωY (f q.1, f q.2))) =ᵐ[μ.prod μ]
      (fun _ ↦ (0 : ℝ≥0∞)) := by
    filter_upwards [hω] with q hq
    simp only [Function.comp_apply, Prod.map_def] at hq
    simp [hq]
  refine nonpos_iff_eq_zero.mp ((gromovWassersteinEDist_le_eLpNorm
    (MeasurePreserving.id μ) hf hωm hωY p).trans_eq ?_)
  simpa only [id_eq, Prod.mk.eta, eLpNorm_fun_zero] using eLpNorm_congr_ae (p := p) hzero

/-- A kernel on a coupling that agrees almost everywhere with the pullback along the first
projection is at Gromov–Wasserstein distance $`0` from the first measured kernel. -/
theorem gromovWassersteinEDist_eq_zero_of_ae_eq_comp_prodMap_fst [SFinite π]
    (hπ : IsCoupling π μ ν) (hωX : AEStronglyMeasurable ωX (μ.prod μ))
    {ω : (X × Y) × (X × Y) → Z} (hω : ω =ᵐ[π.prod π] ωX ∘ Prod.map Prod.fst Prod.fst)
    (p : ℝ≥0∞) :
    gromovWassersteinEDist p π ω μ ωX = 0 := by
  exact gromovWassersteinEDist_eq_zero_of_ae_eq_comp_prodMap
    hπ.measurePreserving_fst hωX hω p

/-- A kernel on a coupling that agrees almost everywhere with the pullback along the second
projection is at Gromov–Wasserstein distance $`0` from the second measured kernel. -/
theorem gromovWassersteinEDist_eq_zero_of_ae_eq_comp_prodMap_snd [SFinite π]
    (hπ : IsCoupling π μ ν) (hωY : AEStronglyMeasurable ωY (ν.prod ν))
    {ω : (X × Y) × (X × Y) → Z} (hω : ω =ᵐ[π.prod π] ωY ∘ Prod.map Prod.snd Prod.snd)
    (p : ℝ≥0∞) :
    gromovWassersteinEDist p π ω ν ωY = 0 := by
  exact gromovWassersteinEDist_eq_zero_of_ae_eq_comp_prodMap
    hπ.measurePreserving_snd hωY hω p

/-- A measured kernel is at Gromov–Wasserstein distance $`0` from itself. -/
@[simp]
theorem gromovWassersteinEDist_self [SFinite μ] (hωX : AEStronglyMeasurable ωX (μ.prod μ))
    (p : ℝ≥0∞) : gromovWassersteinEDist p μ ωX μ ωX = 0 := by
  simpa using gromovWassersteinEDist_comp_prodMap_eq_zero (MeasurePreserving.id μ) hωX p

/-- *The triangle inequality*, for carriers along which couplings glue. If every coupling of
{lean}`μ` and {lean}`ν` and every coupling of {lean}`ν` and {lean}`ρ` are the two consecutive
two-coordinate marginals of a single measure on $`X \times Y \times W`, then for $`1 \le p` the
Gromov–Wasserstein distance satisfies the triangle inequality through {lean}`(Y, ν, ωY)`. -/
theorem gromovWassersteinEDist_triangle_of_exists_glue (hp : 1 ≤ p) [IsFiniteMeasure ν]
    (hωX : AEStronglyMeasurable ωX (μ.prod μ)) (hωY : AEStronglyMeasurable ωY (ν.prod ν))
    (hωW : AEStronglyMeasurable ωW (ρ.prod ρ))
    (hglue : ∀ π σ, IsCoupling π μ ν → IsCoupling σ ν ρ →
      ∃ γ : Measure (X × Y × W), γ.map (Prod.map id Prod.fst) = π ∧ γ.snd = σ) :
    gromovWassersteinEDist p μ ωX ρ ωW ≤
      gromovWassersteinEDist p μ ωX ν ωY + gromovWassersteinEDist p ν ωY ρ ωW := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun π hπ σ hσ ↦ ?_
  have : IsFiniteMeasure π := hπ.isFiniteMeasure_of_right
  obtain ⟨γ, hγπ, hγσ⟩ := hglue π σ hπ hσ
  have he : Measurable (Prod.map (id : X → X) (Prod.fst : Y × W → Y)) :=
    measurable_id.prodMap measurable_fst
  have : IsFiniteMeasure γ := ⟨by
    rw [← preimage_univ (f := Prod.map (id : X → X) (Prod.fst : Y × W → Y)),
      ← Measure.map_apply he .univ, hγπ]
    exact measure_lt_top π univ⟩
  -- The three coordinates of the glued measure are measure-preserving parametrizations of the
  -- three marginals; every distortion in the statement is read on `γ ⊗ γ` through them.
  have hX : MeasurePreserving (fun w : X × Y × W ↦ w.1) γ μ := by
    refine ⟨measurable_fst, ?_⟩
    rw [← hπ.fst_eq, ← hγπ, Measure.fst, Measure.map_map measurable_fst he]
    rfl
  have hY : MeasurePreserving (fun w : X × Y × W ↦ w.2.1) γ ν := by
    refine ⟨measurable_fst.comp measurable_snd, ?_⟩
    rw [← hσ.fst_eq, ← hγσ, Measure.fst, Measure.snd, Measure.map_map measurable_fst
      measurable_snd]
    rfl
  have hW : MeasurePreserving (fun w : X × Y × W ↦ w.2.2) γ ρ := by
    refine ⟨measurable_snd.comp measurable_snd, ?_⟩
    rw [← hσ.snd_eq, ← hγσ, Measure.snd, Measure.snd, Measure.map_map measurable_snd
      measurable_snd]
    rfl
  have hπγ : π = γ.map fun w ↦ (w.1, w.2.1) := by
    rw [← hγπ, Prod.map_def]
    rfl
  have hσγ : σ = γ.map fun w ↦ (w.2.1, w.2.2) := by
    rw [← hγσ, Measure.snd]
  rw [hπγ, hσγ, gromovWassersteinDistortion_map_prodMk hX hY hωX hωY,
    gromovWassersteinDistortion_map_prodMk hY hW hωY hωW]
  calc gromovWassersteinEDist p μ ωX ρ ωW
      ≤ eLpNorm (fun q : (X × Y × W) × (X × Y × W) ↦
          edist (ωX (q.1.1, q.2.1)) (ωW (q.1.2.2, q.2.2.2))) p (γ.prod γ) :=
        gromovWassersteinEDist_le_eLpNorm hX hW hωX hωW p
    _ ≤ eLpNorm ((fun q : (X × Y × W) × (X × Y × W) ↦
            edist (ωX (q.1.1, q.2.1)) (ωY (q.1.2.1, q.2.2.1))) +
          fun q ↦ edist (ωY (q.1.2.1, q.2.2.1)) (ωW (q.1.2.2, q.2.2.2))) p (γ.prod γ) :=
        eLpNorm_mono_eNorm (aestronglyMeasurable_edist_comp hX hW hωX hωW) fun q ↦ by
          simpa only [Pi.add_apply, eNorm_eq_self] using edist_triangle _ _ _
    _ ≤ _ := eLpNorm_add_le hp

/-- *The triangle inequality.* For $`1 \le p` and a standard Borel third carrier, the
Gromov–Wasserstein distance satisfies the triangle inequality: the two couplings are glued along
the middle space by disintegrating the second one. -/
theorem gromovWassersteinEDist_triangle [StandardBorelSpace W] (hp : 1 ≤ p) [IsFiniteMeasure ν]
    (hωX : AEStronglyMeasurable ωX (μ.prod μ)) (hωY : AEStronglyMeasurable ωY (ν.prod ν))
    (hωW : AEStronglyMeasurable ωW (ρ.prod ρ)) :
    gromovWassersteinEDist p μ ωX ρ ωW ≤
      gromovWassersteinEDist p μ ωX ν ωY + gromovWassersteinEDist p ν ωY ρ ωW :=
  gromovWassersteinEDist_triangle_of_exists_glue hp hωX hωY hωW fun π σ hπ hσ ↦
    have : IsFiniteMeasure σ := hσ.isFiniteMeasure
    Measure.exists_glue_of_standardBorel_right π σ (hπ.snd_eq.trans hσ.fst_eq.symm)

section Dirac

variable [MeasurableSingletonClass Y]

/-- *Distance to a one-point measured kernel.* A probability measure {lean}`μ` has exactly one
coupling with the Dirac measure $`\delta_y`, so the Gromov–Wasserstein distance from
$`(\{y\}, \delta_y, \omega_Y)` to {lean}`(X, μ, ωX)` is the $`L^p (\mu \otimes \mu)` size of
{lean}`ωX` about the point {lean}`ωY (y, y)`. -/
theorem gromovWassersteinEDist_dirac_left (y : Y) (ωY : Y × Y → Z) [IsProbabilityMeasure μ]
    (p : ℝ≥0∞) :
    gromovWassersteinEDist p (Measure.dirac y) ωY μ ωX =
      eLpNorm (fun q : X × X ↦ edist (ωY (y, y)) (ωX q)) p (μ.prod μ) := by
  have key : gromovWassersteinDistortion p ωY ωX (μ.map (Prod.mk y)) =
      eLpNorm (fun q : X × X ↦ edist (ωY (y, y)) (ωX q)) p (μ.prod μ) := by
    rw [gromovWassersteinDistortion_def,
      Measure.map_prod_map μ μ measurable_prodMk_left measurable_prodMk_left,
      ((measurableEmbedding_prodMk_left y).prodMap
        (measurableEmbedding_prodMk_left y)).eLpNorm_map_measure]
    rfl
  refine le_antisymm ((gromovWassersteinEDist_le (isCoupling_map_prodMk y μ) p ωY ωX).trans_eq
    key) (le_gromovWassersteinEDist fun π hπ ↦ ?_)
  rw [hπ.eq_map_prodMk, key]

/-- *Distance to a one-point measured kernel*, with the point on the right: the Gromov–Wasserstein
distance from {lean}`(X, μ, ωX)` to $`(\{y\}, \delta_y, \omega_Y)` is the $`L^p (\mu \otimes \mu)`
size of {lean}`ωX` about the point {lean}`ωY (y, y)`. -/
theorem gromovWassersteinEDist_dirac_right (y : Y) (ωY : Y × Y → Z) [IsProbabilityMeasure μ]
    (p : ℝ≥0∞) :
    gromovWassersteinEDist p μ ωX (Measure.dirac y) ωY =
      eLpNorm (fun q : X × X ↦ edist (ωX q) (ωY (y, y))) p (μ.prod μ) := by
  rw [gromovWassersteinEDist_comm, gromovWassersteinEDist_dirac_left y ωY]
  exact eLpNorm_congr_ae (.of_forall fun q ↦ edist_comm _ _)

end Dirac

end PseudoEMetricSpace

end TauCeti
