/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Single-coordinate vectors of $`\mathcal{l}^p` at a measurable index

For a measurable map $`U : \Omega \to \iota` into a countable discrete index type and a fixed
$`x : E`, the map
{lean}`fun (U : ℕ → ℕ) (ω : ℕ) (x : ℝ) (p : ENNReal) ↦ lp.single (E := fun _ : ℕ => ℝ) p (U ω) x` to
$`\mathcal{l}^p` is strongly measurable ({forward}`Measurable.stronglyMeasurable_lp_single`) and,
having norm $`\|x\|`, essentially bounded ({forward}`Measurable.memLp_top_lp_single`). The case
$`p = 1`, $`x = 1` gives the unit vectors $`e_{U \omega}` of $`\mathcal{l}^1`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Measurable

variable {Ω ι E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace ι]
  [DiscreteMeasurableSpace ι] [Countable ι] [DecidableEq ι] [NormedAddCommGroup E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Ω → ι}

/-- The vector of $`\mathcal{l}^p` with the value {lean}`x` at a measurable index is a strongly
measurable function. -/
theorem stronglyMeasurable_lp_single (hU : Measurable U) (x : E) :
    StronglyMeasurable fun ω => (lp.single p (U ω) x : lp (fun _ : ι => E) p) :=
  (StronglyMeasurable.of_discrete
    (f := fun i : ι => (lp.single p i x : lp (fun _ : ι => E) p))).comp_measurable hU

/-- The vector of $`\mathcal{l}^p` with the value {lean}`x` at a measurable index is essentially
bounded. -/
theorem memLp_top_lp_single (hU : Measurable U) (x : E) :
    MemLp (fun ω => (lp.single p (U ω) x : lp (fun _ : ι => E) p)) ∞ μ :=
  memLp_top_of_bound (hU.stronglyMeasurable_lp_single x).aestronglyMeasurable ‖x‖
    (.of_forall fun _ => (lp.norm_single (zero_lt_one.trans_le Fact.out) _ _).le)

end Measurable
