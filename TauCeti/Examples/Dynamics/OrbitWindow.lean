/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Bernoulli
public import TauCeti.Dynamics.OrbitWindow

set_option doc.verso true

/-!
# Worked example: orbit labels of the fair Bernoulli shift

For the action of {lean}`IterateMulAct (TauCeti.Probability.shift Bool)` on one-sided paths with
the law of i.i.d. fair bits,
the orbit label of the coordinate label $`x \mapsto x 0` along the window $`\{0, \ldots, n - 1\}` is
the itinerary of length $`n` reindexed along {name}`TauCeti.iterateWindowEquivFin`, so it has
entropy $`n \log 2`. For the window $`\{0, 1\}` it has four equiprobable values and entropy
$`2 \log 2`.
-/

public section

open MeasureTheory Real TauCeti TauCeti.Probability TauCeti.MeasureEntropyExamples
open scoped ENNReal

namespace TauCeti.OrbitWindowExamples

/-- The orbit label of the coordinate label of the fair Bernoulli shift along
$`\{0, \ldots, n - 1\}` has entropy $`n \log 2`. -/
theorem countablePartitionEntropy_orbitLabel_iterateWindow_fairBernoulli (n : ℕ) :
    countablePartitionEntropy fairBernoulli (orbitLabel (iterateWindow (shift Bool) n) coordZero) =
      ENNReal.ofReal (n * log 2) := by
  rw [countablePartitionEntropy_orbitLabel_iterateWindow,
    countablePartitionEntropy_iteratedPartitionLabel_fairBernoulli]

/-- *Check.* For the fair Bernoulli shift, the orbit label of the coordinate label along the
window `{0, 1}` has entropy `2 log 2`. -/
example :
    countablePartitionEntropy fairBernoulli (orbitLabel (iterateWindow (shift Bool) 2) coordZero) =
      ENNReal.ofReal (2 * log 2) := by
  simpa using countablePartitionEntropy_orbitLabel_iterateWindow_fairBernoulli 2

end TauCeti.OrbitWindowExamples
