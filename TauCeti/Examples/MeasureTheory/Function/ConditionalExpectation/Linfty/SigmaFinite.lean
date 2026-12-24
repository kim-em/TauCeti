/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Trim
import scripts.DocRoles

set_option doc.verso true

/-!
# The conditional expectation on $`L^\infty` needs σ-finiteness on the sub-σ-algebra

The conditional expectation on $`L^\infty` of a bounded function $`\varphi` for a sub-σ-algebra
$`\mathcal{A}` is characterized by $`\int E[\varphi \mid \mathcal{A}]\, g = \int \varphi\, g` for
the integrable $`\mathcal{A}`-measurable $`g`. For Lebesgue measure on $`\mathbb{R}` and the trivial
σ-algebra $`\mathcal{A} = \{\emptyset, \mathbb{R}\}`, on which the measure is not σ-finite
({forward}`TauCeti.Examples.not_sigmaFinite_volume_trim_bot`), the $`\mathcal{A}`-measurable
functions are the constants and the only integrable one is $`0`
({forward}`TauCeti.Examples.eq_zero_of_integrable_bot`), so every constant satisfies the
characterizing identity for $`\varphi = 1`
({forward}`TauCeti.Examples.integral_const_mul_eq_of_bot`) and nothing is determined.
-/

public section

open MeasureTheory

namespace TauCeti.Examples

/-- Lebesgue measure on $`\mathbb{R}` is not σ-finite on the trivial σ-algebra. -/
theorem not_sigmaFinite_volume_trim_bot : ¬ SigmaFinite ((volume : Measure ℝ).trim bot_le) := by
  rw [sigmaFinite_trim_bot_iff]
  intro h
  exact measure_ne_top (volume : Measure ℝ) Set.univ (by simp)

/-- An integrable function on $`\mathbb{R}` measurable for the trivial σ-algebra is $`0`. -/
theorem eq_zero_of_integrable_bot {g : ℝ → ℝ} (hg : StronglyMeasurable[⊥] g)
    (hi : Integrable g) : g = 0 := by
  obtain ⟨c, rfl⟩ := stronglyMeasurable_bot_iff.1 hg
  have hc := (integrable_const_iff.1 hi)
  rw [isFiniteMeasure_iff, Real.volume_univ] at hc
  simp only [lt_self_iff_false, or_false] at hc
  ext
  simp [hc]

/-- *Nothing is determined.* For Lebesgue measure on $`\mathbb{R}` and the trivial σ-algebra, every
constant {lean}`c` satisfies the characterizing identity $`\int c\, g = \int 1\, g` of the
conditional expectation of $`1`, for every {lean}`g` measurable for the trivial σ-algebra: such a
{lean}`g` is a constant, and the integral of a constant over $`\mathbb{R}` is $`0` (by convention
when it is not integrable). -/
theorem integral_const_mul_eq_of_bot (c : ℝ) {g : ℝ → ℝ} (hg : StronglyMeasurable[⊥] g) :
    ∫ x, c * g x = ∫ x, 1 * g x := by
  obtain ⟨k, rfl⟩ := stronglyMeasurable_bot_iff.1 hg
  simp [Measure.real]

end TauCeti.Examples
