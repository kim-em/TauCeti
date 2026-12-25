/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import scripts.DocRoles

set_option doc.verso true

/-!
# The subspace {forward_lean (ns := MeasureTheory)}`lpMeas` is closed

For a sub-σ-algebra $`m \le m_0`, a complete space $`F` and $`1 \le p`, the classes in
$`L^p(\mu; F)` with an $`m`-strongly measurable representative form a closed subspace
({forward}`MeasureTheory.isClosed_lpMeas`). This restates Mathlib's
{name}`MeasureTheory.isClosed_aestronglyMeasurable` for the submodule {name}`MeasureTheory.lpMeas`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α F 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {m m0 : MeasurableSpace α} {μ : Measure α}

/-- For $`m \le m_0`, complete {lean}`F` and $`1 \le p`, the subspace {lean}`lpMeas F 𝕜 m p μ` of
$`L^p(\mu; F)` is closed. -/
theorem isClosed_lpMeas (hm : m ≤ m0) : IsClosed (lpMeas F 𝕜 m p μ : Set (Lp F p μ)) := by
  have hset : (lpMeas F 𝕜 m p μ : Set (Lp F p μ)) = {f : Lp F p μ | AEStronglyMeasurable[m] f μ} :=
    Set.ext fun _ ↦ mem_lpMeas_iff_aestronglyMeasurable
  exact hset ▸ isClosed_aestronglyMeasurable hm

end MeasureTheory
