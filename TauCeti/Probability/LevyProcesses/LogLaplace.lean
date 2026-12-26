/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Basic
public import TauCeti.Probability.LevyProcesses.Triplet
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplace exponent of a Lévy process without negative jumps

Let $`X` be a Lévy process in law whose law at time $`1` has the triplet $`T = (b, \sigma^2, \nu)`,
with $`\nu` carried by $`[0, \infty)`. Then for all $`t, s \ge 0` the exponential $`e^{-s X_t}` is
integrable and

$`E e^{-s X_t} = \exp (t \psi_T(s))`, that is, $`\psi_{X_t}(s) = t \psi_T(s)`,

where $`\psi_T` is the Laplace exponent {name}`TauCeti.tripletLogLaplace` of the triplet. This is
the law at time $`t` having the triplet $`t \cdot T`, combined with the Laplace transform of a law
without negative jumps ({name}`TauCeti.HasLevyTriplet.mgf_id_neg`). For a spectrally positive Lévy
process, $`\psi_T` is the Laplace exponent $`\psi` on which its fluctuation theory rests.

## Main results

* {forward}`TauCeti.IsLevyProcessInLaw.integrable_exp_neg_mul`: $`e^{-s X_t}` is integrable.
* {forward}`TauCeti.IsLevyProcessInLaw.mgf_neg`: $`E e^{-s X_t} = \exp (t \psi_T(s))`.
* {forward}`TauCeti.IsLevyProcessInLaw.logLaplace_map`: $`\psi_{X_t}(s) = t \psi_T(s)`.

## References

* A. E. Kyprianou, _Fluctuations of Lévy Processes with Applications_, 2nd ed., Springer, 2014,
  §8.1, (8.1), p. 231 (for the dual process $`-X`).
* T. Duquesne and J.-F. Le Gall, _Random trees, Lévy processes and spatial branching processes_,
  Astérisque 281, Société Mathématique de France, 2002, §1.1, p. 19.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

namespace TauCeti.IsLevyProcessInLaw

variable {T : LevyTriplet} {s : ℝ}

/-- If the law of {lean}`X 1` has a triplet whose Lévy measure is carried by $`[0, \infty)`, then
$`e^{-s X_t}` is integrable for all $`t, s \ge 0`. -/
theorem integrable_exp_neg_mul (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (t : ℝ≥0)
    (hs : 0 ≤ s) : Integrable (fun ω ↦ Real.exp (-s * X t ω)) P :=
  (integrable_map_measure (by fun_prop) (hX.aemeasurable t)).1
    ((hX.hasLevyTriplet_map hT t).integrable_exp_neg_mul (Measure.ae_smul_measure hν t) hs)

/-- *The Laplace transform at time {lean}`t`.* If the law of {lean}`X 1` has a triplet {lean}`T`
whose Lévy measure is carried by $`[0, \infty)`, then $`E e^{-s X_t} = \exp (t \psi_T(s))` for all
$`t, s \ge 0`. -/
theorem mgf_neg (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (t : ℝ≥0) (hs : 0 ≤ s) :
    mgf (X t) P (-s) = Real.exp (t * tripletLogLaplace T s) := by
  rw [← mgf_id_map (hX.aemeasurable t),
    (hX.hasLevyTriplet_map hT t).mgf_id_neg (Measure.ae_smul_measure hν t) hs,
    tripletLogLaplace_smul]

/-- *The Laplace exponent at time {lean}`t`.* If the law of {lean}`X 1` has a triplet {lean}`T`
whose Lévy measure is carried by $`[0, \infty)`, then the law of {lean}`X t` has Laplace exponent
$`t \psi_T` on $`[0, \infty)`. -/
theorem logLaplace_map (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (t : ℝ≥0) (hs : 0 ≤ s) :
    logLaplace (P.map (X t)) s = t * tripletLogLaplace T s := by
  rw [(hX.hasLevyTriplet_map hT t).logLaplace_eq (Measure.ae_smul_measure hν t) hs,
    tripletLogLaplace_smul]

end TauCeti.IsLevyProcessInLaw
