/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.CharFun
import TauCeti.Probability.InfinitelyDivisible.Uniqueness
import scripts.DocRoles

set_option doc.verso true

/-!
# The law at time $`t` of a Lévy process in law, in triplet form

Let $`X` be a Lévy process in law whose law at time $`1` has the Lévy–Khintchine triplet $`T`, with
exponent $`\psi`. Then the characteristic function of $`X(t)` is $`\exp(t(\psi))` for every
$`t \ge 0`; equivalently, the law of $`X(t)` has the triplet $`t \cdot T`. This is
{name}`TauCeti.IsLevyProcessInLaw.charFun_map_eq_cexp_mul_distLog` once the distinguished logarithm
of $`\exp \circ \psi` is identified with $`\psi`, which holds because $`\psi` is continuous and
vanishes at $`0` ({name}`TauCeti.distLog_cexp`).

## Main results

* {forward}`TauCeti.IsLevyProcessInLaw.charFun_map`:
  $`\operatorname{charFun}(\operatorname{map}(X(t), P))(u) = \exp(t\,\psi(u))`.
* {forward}`TauCeti.IsLevyProcessInLaw.hasLevyTriplet_map`: the law of $`X(t)` has triplet
  $`t \cdot T`.

## References

* K. Sato, _Lévy Processes and Infinitely Divisible Distributions_, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 7.10.
* A. Papapantoleon, _An introduction to Lévy processes with applications in finance_, lecture
  notes, 2008, Theorem 4.9.
-/

public section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

namespace TauCeti.IsLevyProcessInLaw

variable {T : LevyTriplet}

/-- *The law at time {lean}`t`.* If the law of {lean}`X 1` has the Lévy–Khintchine triplet
{lean}`T`, with exponent $`\psi`, then the characteristic function of {lean}`X t` is
$`\exp(t(\psi))`. -/
theorem charFun_map (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (t : ℝ≥0) (u : ℝ) : charFun (P.map (X t)) u = cexp (t * T.exponent u) := by
  rw [hX.charFun_map_eq_cexp_mul_distLog, hT.distLog_charFun]

/-- *The law at time {lean}`t`, as a triplet.* If the law of {lean}`X 1` has the triplet {lean}`T`,
then the law of $`X(t)` has the triplet $`t \cdot T`. -/
theorem hasLevyTriplet_map (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (t : ℝ≥0) : HasLevyTriplet (P.map (X t)) (t • T) :=
  hasLevyTriplet_iff.2 fun u ↦ by rw [hX.charFun_map hT, LevyTriplet.exponent_smul]

end TauCeti.IsLevyProcessInLaw
