/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Measure.FiberMeasure
import TauCeti.MeasureTheory.Integral.Lebesgue.CompactlySupported
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Measures below the fiber measure of a continuous disintegration

Let $`\pi : X \to B` be a map, $`\mu` a measure on $`X`, $`\nu` a measure on $`B` and $`b \in B`.
The relation {forward}`TauCeti.IsLeFiberMeasure` applied to $`\mu`, $`\nu`, $`\pi`, $`b` and $`l` (μ
ν π b l) says that $`l` is at most the fiber measure $`d\mu / d\nu` over $`b` without constructing
fiber measures. Throughout, $`X` is a locally compact, $`\sigma`-compact, pseudometrizable space
whose open sets are measurable. Suppose that fiber measures $`\mathfrak{m} t` exist near $`b`: for
every compactly supported continuous $`f : X \to \mathbb{R}\ge0`,
$`\int_{\pi^{-1}(S)} f(x)\,d\mu(x) = \int_{S} \int f(x)\,d(\mathfrak{m} t)(x)\,d\nu(t)` for all open
sets $`S` contained in some neighborhood of $`b`, and $`t \mapsto \int f(x)\,d(\mathfrak{m} t)(x)`
is continuous at $`b`. If moreover $`\mathfrak{m} b` is outer regular, the open sets of $`B` are
measurable, and $`\nu` is positive on nonempty open sets and finite on some neighborhood of $`b`,
then a measure $`l` is below the fiber measure over $`b` exactly when $`l \le \mathfrak{m} b`. The
two directions use one inequality of the disintegration identity and one half of the continuity
each:

* $`\le` with upper semicontinuity at $`b` makes $`l` at most $`\mathfrak{m} b` on compactly
  supported continuous tests, and these determine the comparison when $`\mathfrak{m} b` is outer
  regular, whatever $`l` is ({name}`TauCeti.measure_le_of_lintegral_le_on_compactlySupported`);
* $`\ge` with lower semicontinuity at $`b` bounds the tests below a lower semicontinuous integrand
  through {name}`LowerSemicontinuousAt.le_of_setLIntegral_le`, which needs $`\nu` positive on
  nonempty open sets and finite near $`b`.

This is the pointwise comparison companion of
{name (scope := "TauCeti.MeasureTheory.Measure.Disintegration.Continuous")}`TauCeti.eq_of_continuous_lintegral_of_disintegration`.
For a measurable $`\pi`, the integration formula over $`B \times X` assumed there gives the identity
used here over measurable, in particular open, subsets of the base
({name (scope := "TauCeti.MeasureTheory.Measure.Disintegration.Basic")}`TauCeti.setLIntegral_preimage_eq_of_disintegration`).
For finite-dimensional real vector spaces with Lebesgue measures and fiber measures finite on
compact sets, every class assumption below holds by instances.

## Main results

* {forward}`TauCeti.IsLeFiberMeasure.le_of_disintegration`: a measure below the fiber measure is at
  most the fiber measure $`\mathfrak{m} b` of a disintegration upper semicontinuous at $`b`.
* {forward}`TauCeti.isLeFiberMeasure_of_le_of_disintegration`: conversely, every
  $`l \le \mathfrak{m} b` is below the fiber measure of a disintegration lower semicontinuous at
  $`b`.
* {forward}`TauCeti.isLeFiberMeasure_iff_le_of_disintegration`: the resulting characterization.

## References

* A. Weil, _Sur la formule de Siegel dans la théorie des groupes classiques_, Acta Math. 113
  (1965), 1–87, no. 6 (fiber measures).
* The folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, whose
  relation New.LeFibreMeasure is the one compared with fiber measures here.
-/

public section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal CompactlySupported

namespace TauCeti

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B] {μ l : Measure X}
  {ν : Measure B} {π : X → B} {b : B} {𝔪 : B → Measure X}
  [TopologicalSpace X] [TopologicalSpace B] [PseudoMetrizableSpace X]
  [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] [OpensMeasurableSpace X]

/-- Let {lean}`X` be locally compact, $`\sigma`-compact and pseudometrizable with measurable open
sets. Let $`t \mapsto \int f(x)\,d(\mathfrak{m} t)(x)` be upper semicontinuous at {lean}`b` for
every compactly supported continuous $`f : X \to \mathbb{R}\ge0`, with
$`\int_{\pi^{-1}(S)} f(x)\,d\mu(x) \le \int_{S} \int f(x)\,d(\mathfrak{m} t)(x)\,d\nu(t)` for all
open sets $`S` contained in some neighborhood of {lean}`b`. If {lean}`𝔪 b` is outer regular and
{lean}`l` is below the fiber measure $`d\mu / d\nu` of {lean}`π` over {lean}`b`, then
{lean}`l ≤ 𝔪 b`. No assumption on {lean}`ν` or on {lean}`l` is needed. -/
theorem IsLeFiberMeasure.le_of_disintegration [(𝔪 b).OuterRegular]
    (hl : IsLeFiberMeasure μ ν π b l)
    (h_usc : ∀ f : C_c(X, ℝ≥0), UpperSemicontinuousAt (fun t ↦ ∫⁻ x, f x ∂𝔪 t) b)
    (h_dis : ∀ f : C_c(X, ℝ≥0), ∀ᶠ S : Set B in (𝓝 b).smallSets, IsOpen S →
      ∫⁻ x in π ⁻¹' S, f x ∂μ ≤ ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν) :
    l ≤ 𝔪 b := by
  refine measure_le_of_lintegral_le_on_compactlySupported fun f ↦
    le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have hf : LowerSemicontinuous fun x ↦ (f x : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp f.continuous).lowerSemicontinuous
  refine hl.lintegral_le hf ?_
  filter_upwards [h_dis f, eventually_smallSets_subset.2 (h_usc f c hc)]
    with S hS hS_lt hS_open
  calc
    ∫⁻ x in π ⁻¹' S, f x ∂μ ≤ ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν := hS hS_open
    _ ≤ ∫⁻ _ in S, c ∂ν := setLIntegral_mono measurable_const fun t ht ↦ (hS_lt ht).le
    _ = c * ν S := setLIntegral_const S c

/-- Let {lean}`X` be locally compact, $`\sigma`-compact and pseudometrizable with measurable open
sets, let the open sets of {lean}`B` be measurable, and let {lean}`ν` be positive on nonempty open
sets and finite on some neighborhood of {lean}`b`. Let $`t \mapsto \int f(x)\,d(\mathfrak{m} t)(x)`
be lower semicontinuous at {lean}`b` for every compactly supported continuous
$`f : X \to \mathbb{R}\ge0`, with
$`\int_{S} \int f(x)\,d(\mathfrak{m} t)(x)\,d\nu(t) \le \int_{\pi^{-1}(S)} f(x)\,d\mu(x)` for all
open sets $`S` contained in some neighborhood of {lean}`b`. Then every measure {lean}`l ≤ 𝔪 b` is
below the fiber measure $`d\mu / d\nu` of {lean}`π` over {lean}`b`. -/
theorem isLeFiberMeasure_of_le_of_disintegration [OpensMeasurableSpace B] [ν.IsOpenPosMeasure]
    (hν : ν.FiniteAtFilter (𝓝 b))
    (h_lsc : ∀ f : C_c(X, ℝ≥0), LowerSemicontinuousAt (fun t ↦ ∫⁻ x, f x ∂𝔪 t) b)
    (h_dis : ∀ f : C_c(X, ℝ≥0), ∀ᶠ S : Set B in (𝓝 b).smallSets, IsOpen S →
      ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν ≤ ∫⁻ x in π ⁻¹' S, f x ∂μ)
    (hl : l ≤ 𝔪 b) :
    IsLeFiberMeasure μ ν π b l := by
  refine isLeFiberMeasure_iff.2 fun K hK C hC ↦ ?_
  rw [hK.lintegral_eq_iSup_lintegral_compactlySupported]
  refine iSup₂_le fun f hf ↦ (lintegral_mono' hl le_rfl).trans ?_
  refine (h_lsc f).le_of_setLIntegral_le hν ?_
  filter_upwards [h_dis f, hC] with S hS hS_C hS_open
  exact (hS hS_open).trans ((lintegral_mono fun x ↦ hf x).trans (hS_C hS_open))

/-- Fiber measures that disintegrate {lean}`μ` against {lean}`ν` near {lean}`b` and depend
continuously on the point at {lean}`b` characterize the relation {name}`IsLeFiberMeasure`. Let
{lean}`X` be locally compact, $`\sigma`-compact and pseudometrizable with measurable open sets, let
the open sets of {lean}`B` be measurable, let {lean}`ν` be positive on nonempty open sets and finite
on some neighborhood of {lean}`b`, and let {lean}`𝔪 b` be outer regular. Then a measure {lean}`l` is
below the fiber measure $`d\mu / d\nu` of {lean}`π` over {lean}`b` if and only if {lean}`l ≤ 𝔪 b`.
-/
theorem isLeFiberMeasure_iff_le_of_disintegration [OpensMeasurableSpace B] [ν.IsOpenPosMeasure]
    [(𝔪 b).OuterRegular] (hν : ν.FiniteAtFilter (𝓝 b))
    (h_cont : ∀ f : C_c(X, ℝ≥0), ContinuousAt (fun t ↦ ∫⁻ x, f x ∂𝔪 t) b)
    (h_dis : ∀ f : C_c(X, ℝ≥0), ∀ᶠ S : Set B in (𝓝 b).smallSets, IsOpen S →
      ∫⁻ x in π ⁻¹' S, f x ∂μ = ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν) :
    IsLeFiberMeasure μ ν π b l ↔ l ≤ 𝔪 b :=
  ⟨fun hl ↦ hl.le_of_disintegration (fun f ↦ (h_cont f).upperSemicontinuousAt)
      fun f ↦ (h_dis f).mono fun _ hS h ↦ (hS h).le,
    isLeFiberMeasure_of_le_of_disintegration hν (fun f ↦ (h_cont f).lowerSemicontinuousAt)
      fun f ↦ (h_dis f).mono fun _ hS h ↦ (hS h).ge⟩

end TauCeti
