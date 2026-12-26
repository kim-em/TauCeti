/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.CharFun
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniqueness in law of Lévy processes

The law of $`X(1)` determines the law of the whole Lévy process in law $`X`: two Lévy processes in
law, on any two measure spaces, whose values at time $`1` have the same law have the same path
law on $`\mathbb{R}\ge0 \to \mathbb{R}` with the product σ-algebra.

By {name}`TauCeti.IsLevyProcessInLaw.map_eval_eq` the law of $`X(1)` determines the law of every
$`X(t)`, so by stationarity it determines the law of every increment $`X(t) - X(s)`. A process
starting at $`0` with independent increments has its path law determined by the laws of its
increments ({name}`ProbabilityTheory.HasIndepIncrements.identDistrib`).

## Main results

* {forward}`TauCeti.IsLevyProcessInLaw.identDistrib_eval_sub`: the increments $`X(t) - X(s)` and
  $`X'(t) - X'(s)` have the same law.
* {forward}`TauCeti.IsLevyProcessInLaw.map_path_eq`: the path laws of $`X` and $`X'` agree.

## References

* K. Sato, _Lévy Processes and Infinitely Divisible Distributions_, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 7.10.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.IsLevyProcessInLaw

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} {X : ℝ≥0 → Ω → ℝ} {X' : ℝ≥0 → Ω' → ℝ}

/-- Two Lévy processes in law, on any two measure spaces, whose values at time $`1` have the same
law have increments {lean}`X t - X s` and {lean}`X' t - X' s` with the same law, for all times
{lean}`s` and {lean}`t`. -/
lemma identDistrib_eval_sub (hX : IsLevyProcessInLaw X P) (hX' : IsLevyProcessInLaw X' P')
    (h1 : P.map (X 1) = P'.map (X' 1)) (s t : ℝ≥0) :
    IdentDistrib (fun ω ↦ X t ω - X s ω) (fun ω ↦ X' t ω - X' s ω) P P' := by
  -- For `t < s`, the increments are the negatives of those over `[t, s]`.
  wlog hst : s ≤ t generalizing s t
  · simpa [Function.comp_def] using (this t s (le_of_not_ge hst)).comp measurable_neg
  -- Both increments have the law of the value at time `t - s`, and these laws agree.
  have h := hX.identDistrib_eval_add_sub s (t - s)
  have h' := hX'.identDistrib_eval_add_sub s (t - s)
  rw [add_tsub_cancel_of_le hst] at h h'
  exact h.trans <|
    .trans ⟨hX.aemeasurable _, hX'.aemeasurable _, hX.map_eval_eq hX' h1 _⟩ h'.symm

/-- *Uniqueness in law.* Two Lévy processes in law, on any two measure spaces, whose values at
time $`1` have the same law have the same path law on $`\mathbb{R}\ge0 \to \mathbb{R}`. -/
theorem map_path_eq (hX : IsLevyProcessInLaw X P) (hX' : IsLevyProcessInLaw X' P')
    (h1 : P.map (X 1) = P'.map (X' 1)) :
    P.map (fun ω ↦ (X · ω)) = P'.map (fun ω ↦ (X' · ω)) :=
  (hX.hasIndepIncrements.identDistrib hX'.hasIndepIncrements hX.measurable hX'.measurable
    (by simpa using hX.ae_eval_zero) (by simpa using hX'.ae_eval_zero)
    fun s t _ ↦ hX.identDistrib_eval_sub hX' h1 s t).map_eq

end TauCeti.IsLevyProcessInLaw
