/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps of the line whose increments are dominated by a density

A map $`g` defined on a set $`s \subseteq \mathbb{R}` is said here to have its *increments
dominated* by a density $`\varphi : \mathbb{R} \to \mathbb{R}\ge0\infty` when

> $`\operatorname{edist}(g(x), g(y)) \le \int^{-}_{t \in \operatorname{Ioc}(x, y)} \varphi(t)` for
all $`x \le y` in $`s`.

This is the conclusion the fundamental theorem of calculus delivers for a $`C^1` map, with
$`\varphi = \|\operatorname{deriv} g\|_e`; it is also the conclusion the chord bound of the
length–area method delivers for a holomorphic map restricted to a circular arc, with $`\varphi` the
angular length density
({name (scope := "TauCeti.Analysis.Complex.Conformal.LengthArea")}`TauCeti.ofReal_dist_le_mul_lintegral_Ioc`
in {module -checked}`TauCeti.Analysis.Complex.Conformal.LengthArea`). This file records three
consequences of the domination on an order-connected $`s`:

* With no finiteness assumption, $`\operatorname{ediam}(g(s)) \le \int^{-}_{t \in s} \varphi(t)`.
* If the total integral is finite and the target is a pseudo-metric space, $`g '' s` is bounded.
* If the total integral is finite, $`g` is uniformly continuous on $`s`, even for a pseudo-emetric
  target.

Uniform continuity does not follow from bounded variation: domination by a _finite_ integral is an
absolute-continuity statement. The set $`s` need only be order-connected, so a half-line and the
whole line are covered along with {forward_lean}`Set.Ioo (a : ℝ) b`, and $`\varphi` need not be
measurable, the integrals being lower integrals throughout.

Uniform continuity is what a boundary-limit argument spends: on a complete target it turns the
Cauchy criterion at an endpoint of $`s` into an honest limit there, so a map dominated by a density
of finite integral over {forward_lean}`Set.Ioo (a : ℝ) b`, where $`a < b`, extends continuously to
{forward_lean}`Set.Icc (a : ℝ) b`. The results are therefore stated in the packaged
{name}`UniformContinuousOn` / {name}`Metric.ediam` vocabulary rather than in
$`\varepsilon`–$`\delta` form; {name}`EMetric.uniformContinuousOn_iff_le` (or
{name}`Metric.uniformContinuousOn_iff_le`) unpacks the first for a consumer that wants an explicit
modulus, and {name}`Metric.isBounded_iff_ediam_ne_top` the second.

The diameter and boundedness bounds are stated for any measure on a linear order. The diameter
bound allows a weak pseudo-emetric target, and boundedness a pseudo-metric target. Uniform
continuity uses Lebesgue measure on $`\mathbb{R}` and a pseudo-emetric target.

## Main results

* {forward}`Set.OrdConnected.ediam_image_le_of_edist_le_setLIntegral`: the image of an
  order-connected $`s` under a map whose increments are dominated by $`\varphi` has diameter at most
  $`\int^{-}_{t \in s} \varphi(t)`.
* {forward}`Set.OrdConnected.uniformContinuousOn_of_edist_le_setLIntegral`: such a map is uniformly
  continuous on $`s` as soon as the total integral is finite.
* {forward}`Set.OrdConnected.isBounded_image_of_edist_le_setLIntegral`: for a pseudo-metric target,
  the image is bounded as soon as the total integral is finite.
-/

public section

namespace Set.OrdConnected

open MeasureTheory Set
open scoped ENNReal

section WeakEMetric

variable {α X : Type*} [LinearOrder α] [MeasurableSpace α] {μ : Measure α}
  [TopologicalSpace X] [WeakPseudoEMetricSpace X] {g : α → X} {φ : α → ℝ≥0∞} {s : Set α}

/-- A map whose increments are dominated by {lean}`φ` on an order-connected set has image diameter
at most the total integral of {lean}`φ`. This holds for any measure on a linear order and a weak
pseudo-emetric target; neither measurability of {lean}`φ` nor finiteness of the integral is
required. -/
theorem ediam_image_le_of_edist_le_setLIntegral (hs : s.OrdConnected)
    (hdom : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (g x) (g y) ≤ ∫⁻ t in Ioc x y, φ t ∂μ) :
    Metric.ediam (g '' s) ≤ ∫⁻ t in s, φ t ∂μ := by
  refine Metric.ediam_image_le_iff.2 fun x hx y hy => ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm]
    exact this y hy x hx (le_of_not_ge hxy)
  exact (hdom x hx y hy hxy).trans (lintegral_mono_set (Ioc_subset_Icc_self.trans (hs.out hx hy)))

end WeakEMetric

section EMetric

variable {X : Type*} [PseudoEMetricSpace X] {g : ℝ → X} {φ : ℝ → ℝ≥0∞} {s : Set ℝ}

/-- *A map whose increments are dominated by a density of finite integral is uniformly continuous.*
For an order-connected $`s \subseteq \mathbb{R}` and a map {lean}`g` with
$`\operatorname{edist}(g(x), g(y)) \le \int^{-}_{t \in \operatorname{Ioc}(x, y)} \varphi(t)` for
every increasing pair in {lean}`s`, finiteness of {lean}`∫⁻ t in s, φ t` makes {lean}`g` uniformly
continuous on {lean}`s`.

The modulus is uniform over {lean}`s`; in particular it does not degrade as an endpoint of {lean}`s`
is approached. Finiteness of the total integral cannot be weakened to local integrability, which
gives continuity but no uniform modulus, nor to bounded variation, which gives neither: a monotone
jump function has bounded variation and is not uniformly continuous. -/
theorem uniformContinuousOn_of_edist_le_setLIntegral (hs : s.OrdConnected)
    (hdom : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (g x) (g y) ≤ ∫⁻ t in Ioc x y, φ t)
    (hfin : (∫⁻ t in s, φ t) ≠ ⊤) :
    UniformContinuousOn g s := by
  rw [EMetric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδlt⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (μ := volume.restrict s) (f := φ) hfin hε.ne'
  refine ⟨δ, hδ, fun {x} hx {y} hy hgap => ?_⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm] at hgap ⊢
    exact this hy hx hgap (le_of_not_ge hxy)
  have hmeas : (volume.restrict s) (Ioc x y) < δ := by
    refine (Measure.restrict_apply_le _ _).trans_lt ?_
    simpa [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxy)] using hgap
  have hlt := hδlt (Ioc x y) hmeas
  rw [Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans (hs.out hx hy))] at hlt
  exact (hdom x hx y hy hxy).trans_lt hlt

end EMetric

section Metric

variable {α X : Type*} [LinearOrder α] [MeasurableSpace α] {μ : Measure α}
  [PseudoMetricSpace X] {g : α → X} {φ : α → ℝ≥0∞} {s : Set α}

/-- *A map whose increments are dominated by a density of finite integral has bounded image.*
The finiteness form of {name}`Set.OrdConnected.ediam_image_le_of_edist_le_setLIntegral`, for a
pseudo-metric target. -/
theorem isBounded_image_of_edist_le_setLIntegral (hs : s.OrdConnected)
    (hdom : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (g x) (g y) ≤ ∫⁻ t in Ioc x y, φ t ∂μ)
    (hfin : (∫⁻ t in s, φ t ∂μ) ≠ ⊤) :
    Bornology.IsBounded (g '' s) :=
  Metric.isBounded_iff_ediam_ne_top.2
    (ne_top_of_le_ne_top hfin (ediam_image_le_of_edist_le_setLIntegral hs hdom))

end Metric

end Set.OrdConnected
