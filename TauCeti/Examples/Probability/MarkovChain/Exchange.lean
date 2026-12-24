/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Cycle

set_option doc.verso true

/-!
# Mixing distances for the exchange chain

The deterministic exchange chain is {lean}`TauCeti.Probability.cycleKernel 2`. Its stationary law is
{lean}`(ProbabilityTheory.uniformOn Set.univ : MeasureTheory.Measure (Fin 2))`, by
{name}`TauCeti.Probability.cycleKernel_invariant_uniformOn`. The normalized worst-case distances
{name (full := ProbabilityTheory.Kernel.tvToStationary)}`Kernel.tvToStationary` and
{name (full := ProbabilityTheory.Kernel.tvBetweenStarts)}`Kernel.tvBetweenStarts` stay at $`1 / 2`
and $`1`, respectively: even though the uniform law is stationary, the chain does not mix.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.ExchangeChain

/-- The exchange chain stays at normalized worst-case distance $`1 / 2` from stationarity. -/
theorem tvToStationary_eq_half (t : ℕ) :
    (cycleKernel 2).tvToStationary (uniformOn (Set.univ : Set (Fin 2))) t = 1 / 2 := by
  rw [cycleKernel_tvToStationary_uniformOn]
  norm_num

/-- At every time the exchange chain has normalized worst-case distance $`1` between starts. -/
theorem tvBetweenStarts_eq_one (t : ℕ) : (cycleKernel 2).tvBetweenStarts t = 1 :=
  cycleKernel_tvBetweenStarts 2 (by norm_num) t

end TauCeti.Examples.ExchangeChain
