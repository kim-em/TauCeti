/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.RandomMeasure.Intensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Probability.Distributions.Poisson.SizeBias
import scripts.DocRoles

set_option doc.verso true

/-!
# The intensity measure of a Poisson random measure

The parameter $`\Lambda` of a Poisson random measure $`N` is its intensity measure: the mean count
$`\mathbb{E} N(B)` of every measurable set $`B` is $`\Lambda(B)`. No finiteness assumption on
$`\Lambda` is needed: on a set of finite intensity the count is Poisson with mean $`\Lambda(B)`, and
on a set of infinite intensity the count is almost surely infinite. For $`f` integrable against
$`\Lambda`, the integral $`\omega \mapsto \int f \, d(N(\omega))` is integrable with mean
$`\int f \, d\Lambda`.

## Main results

* {forward}`TauCeti.Probability.IsPoissonRandomMeasure.lintegral_apply`:
  $`\int^{-} N(\omega)(B) \, dP(\omega) = \Lambda(B)` for measurable $`B`.
* {forward}`TauCeti.Probability.IsPoissonRandomMeasure.intensity_eq`:
  $`\operatorname{intensity}(P, N) = \Lambda`.
* {forward}`TauCeti.Probability.IsPoissonRandomMeasure.integrable_integral`:
  $`\omega \mapsto \int f \, d(N(\omega))` is integrable for $`f` integrable against $`\Lambda`.
* {forward}`TauCeti.Probability.IsPoissonRandomMeasure.integral_integral`: Campbell's formula
  $`\mathbb{E} \int f \, dN = \int f \, d\Lambda` for $`f` integrable against $`\Lambda`.

## References

* G. Last and M. Penrose, _Lectures on the Poisson Process_, Cambridge University Press, 2018,
  Chapter 3 and Proposition 2.7.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, manuscript, 2024, Definition 2.1.1, p. 29.
* The real-valued case of
  {forward (full := TauCeti.Probability.IsPoissonRandomMeasure.integrable_integral)}`IsPoissonRandomMeasure.integrable_integral`
  and
  {forward (full := TauCeti.Probability.IsPoissonRandomMeasure.integral_integral)}`IsPoissonRandomMeasure.integral_integral`,
  with a measurability hypothesis, is formalized as
  {forward (full := TauCeti.Probability.IsPoissonRandomMeasure.integrable_integral)}`integrable_integral`
  and the source's corresponding mean-identity lemma in PaperLib, file
  [PaperLib/Probability/StochasticGeometry/CampbellMecke/Basic.lean](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/StochasticGeometry/CampbellMecke/Basic.lean)
  of [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) at commit
  73c76b4ba5589d4214cc55baeacc7d3984d29c86, released under the Apache 2.0 license.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- The mean count of a Poisson random measure on a measurable set is the intensity of the set, as
an identity in $`\mathbb{R}\ge0\infty`: both sides are infinite on a set of infinite intensity. -/
theorem IsPoissonRandomMeasure.lintegral_apply (h : IsPoissonRandomMeasure P N Λ) {B : Set X}
    (hB : MeasurableSet B) : ∫⁻ ω, N ω B ∂P = Λ B := by
  rcases eq_top_or_lt_top (Λ B) with hΛ | hΛ
  · have := h.isProbabilityMeasure
    rw [lintegral_congr_ae (h.ae_eq_top hB hΛ), lintegral_const, measure_univ, mul_one, hΛ]
  · have hlaw := h.hasLaw hB hΛ
    calc ∫⁻ ω, N ω B ∂P
        = ∫⁻ y, y ∂(P.map fun ω ↦ N ω B) := (lintegral_map' aemeasurable_id hlaw.aemeasurable).symm
      _ = ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure (Λ B).toNNReal := by
        rw [hlaw.map_eq]
        exact lintegral_map measurable_id (by fun_prop)
      _ = Λ B := by rw [lintegral_natCast_poissonMeasure, ENNReal.coe_toNNReal hΛ.ne]

/-- The intensity measure of a Poisson random measure is its parameter. -/
theorem IsPoissonRandomMeasure.intensity_eq (h : IsPoissonRandomMeasure P N Λ) :
    Measure.intensity P N = Λ :=
  Measure.ext fun _ hB ↦
    (Measure.intensity_apply h.measurable.aemeasurable hB).trans (h.lintegral_apply hB)

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For {lean}`f` integrable against the intensity {lean}`Λ` of a Poisson random measure {lean}`N`,
the integral $`\omega \mapsto \int f \, d(N(\omega))` is integrable. No σ-finiteness of {lean}`Λ` is
needed. -/
theorem IsPoissonRandomMeasure.integrable_integral (h : IsPoissonRandomMeasure P N Λ)
    {f : X → E} (hf : Integrable f Λ) : Integrable (fun ω ↦ ∫ x, f x ∂N ω) P := by
  rw [← h.intensity_eq] at hf
  exact Measure.integrable_integral_intensity h.measurable.aemeasurable hf

/-- *Campbell's formula* for the mean: for {lean}`f` integrable against the intensity {lean}`Λ` of a
Poisson random measure {lean}`N`, $`\mathbb{E} \int f \, dN = \int f \, d\Lambda`. No σ-finiteness
of {lean}`Λ` is needed. -/
theorem IsPoissonRandomMeasure.integral_integral (h : IsPoissonRandomMeasure P N Λ)
    {f : X → E} (hf : Integrable f Λ) : ∫ ω, ∫ x, f x ∂N ω ∂P = ∫ x, f x ∂Λ := by
  rw [← h.intensity_eq] at hf ⊢
  exact (Measure.integral_intensity h.measurable.aemeasurable hf).symm

end Integral

end TauCeti.Probability
