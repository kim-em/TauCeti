/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^p` convergence implies $`L^1` convergence on a finite measure space

On a finite measure space the $`L^p` seminorm dominates the $`L^1` seminorm up to the factor
$`\mu(\operatorname{univ})^{1 - 1/p}`, so a sequence converging in $`L^p` converges in $`L^1`.
Stated with the $`L^1` distance written as a lower Lebesgue integral, which is the form consumed by
arguments that pass an integral identity to a limit.

The finite-set representative version,
{name}`TauCeti.tendsto_setLIntegral_enorm_sub_of_tendsto_Lp`, lives beside the restriction operator
in {module}`TauCeti.MeasureTheory.Function.Lp.Restriction` and is available through this module; the
statement here is its case of the whole space.

## Main declarations

* {forward}`TauCeti.tendsto_lintegral_enorm_sub_of_tendsto_Lp`: $`L^p` convergence gives
  $`\int^- \|f(i) - g\|_e \to 0`.
-/

public section

namespace TauCeti

open Filter _root_.MeasureTheory
open scoped ENNReal Topology

/-- *On a finite measure space, $`L^p` convergence implies $`L^1` convergence.* -/
theorem tendsto_lintegral_enorm_sub_of_tendsto_Lp {α G ι : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] [NormedAddCommGroup G]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {l : Filter ι} {f : ι → Lp G q ν} {g : Lp G q ν}
    (h : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => ∫⁻ x, ‖f i x - g x‖ₑ ∂ν) l (𝓝 0) := by
  simpa using tendsto_setLIntegral_enorm_sub_of_tendsto_Lp (measure_lt_top ν Set.univ) h
    (fun _ => .rfl) .rfl

end TauCeti
