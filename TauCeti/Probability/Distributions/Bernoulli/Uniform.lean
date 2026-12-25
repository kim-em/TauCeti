/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Bernoulli
import scripts.DocRoles

set_option doc.verso true

/-!
# Bernoulli variables from uniform variables

Thresholding a uniform random variable $`U` on $`[0, 1]` at $`p` produces a Bernoulli variable: the
event $`U < p` has law $`\operatorname{Ber}(\mathrm{True}, \mathrm{False}, p)`, and the variable
equal to $`a` when $`U \le p` and to $`b` otherwise has law $`\operatorname{Ber}(a, b, p)`.

## Main results

* {forward}`ProbabilityTheory.map_volume_lt_eq_bernoulliMeasure` — the image of the uniform law on
  $`[0, 1]` under $`x \mapsto x < p` is $`\operatorname{Ber}(\mathrm{True}, \mathrm{False}, p)`.
* {forward}`ProbabilityTheory.map_volume_ite_lt_eq_bernoulliMeasure` — its image under
  $`x \mapsto \text{if } p < x \text{ then } b \text{ else } a` is $`\operatorname{Ber}(a, b, p)`.
-/

public section

open MeasureTheory Measure unitInterval

namespace ProbabilityTheory

/-- The indicator of the event $`U < p`, for $`U` uniform on $`[0, 1]`, is a Bernoulli variable
with parameter {lean}`p`. -/
theorem map_volume_lt_eq_bernoulliMeasure (p : I) :
    (volume : Measure I).map (· < p) = Ber(True, False, p) := by
  have hm : Measurable fun x : I => x < p := measurableSet_setOfPred.1 measurableSet_Iio
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_ <;> intro s hs hT hF <;> rw [map_apply hm hs]
  · have : (· < p) ⁻¹' s = Set.univ := by
      ext x; by_cases hx : x < p <;> simp [hx, hT, hF]
    simp [this]
  · have : (· < p) ⁻¹' s = Set.Iio p := by
      ext x; by_cases hx : x < p <;> simp [hx, hT, hF]
    rw [this, volume_Iio, ← coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
  · have : (· < p) ⁻¹' s = Set.Ici p := by
      ext x
      by_cases hx : x < p
      · simp [hx, hT, hx.not_ge]
      · simp [hx, hF, not_lt.1 hx]
    rw [this, volume_Ici, ← coe_symm_eq, ← coe_toNNReal (σ p), ENNReal.ofReal_coe_nnreal]
  · have : (· < p) ⁻¹' s = ∅ := by
      ext x; by_cases hx : x < p <;> simp [hx, hT, hF]
    simp [this]

/-- For $`U` uniform on $`[0, 1]`, the variable equal to {lean}`b` when $`p < U` and to {lean}`a`
when $`U \le p` has law {lean}`Ber(a, b, p)`: the value {lean}`a` is taken with probability
{lean}`p`. -/
theorem map_volume_ite_lt_eq_bernoulliMeasure {α : Type*} [MeasurableSpace α] (a b : α) (p : I) :
    (volume : Measure I).map (fun x => if p < x then b else a) = Ber(a, b, p) := by
  classical
  let f : Prop → α := fun P => if P then a else b
  have hm : Measurable fun x : I => x < p := measurableSet_setOfPred.1 measurableSet_Iio
  -- The two thresholds `x < p` and `x ≤ p` differ only at the null point `p`.
  have h : (fun x : I => if p < x then b else a) =ᵐ[volume] f ∘ (· < p) := by
    filter_upwards [Measure.ae_ne volume p] with x hx
    rcases hx.lt_or_gt with h | h <;> simp [f, h, h.not_gt]
  rw [Measure.map_congr h, ← Measure.map_map .of_discrete hm, map_volume_lt_eq_bernoulliMeasure,
    map_bernoulliMeasure]
  simp [f]

end ProbabilityTheory
