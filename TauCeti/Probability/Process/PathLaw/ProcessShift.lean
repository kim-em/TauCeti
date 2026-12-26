/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.PathLaw.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# Process shift operation

The process-level path shift for a process $`X : \mathbb{N} \to \Omega \to \alpha`, the random path
seen from time $`m` onward:

* {forward_lean (ns := TauCeti.Probability)}`processShift X m` — the shifted random path
  $`\omega \mapsto (n \mapsto X (m + n) \omega)`, defined as the $`m`-fold path-space shift
  {forward_lean (ns := TauCeti.Probability)}`(shift α)^[m]` of the process's path.

The {name (scope := "TauCeti.Probability.Process.Tail.Basic")}`processCons` /
{name (scope := "TauCeti.Probability.Process.Tail.Basic")}`processTail` operations on
sequence-valued random variables, together with their σ-algebra-contraction lemmas, live in
{module -checked}`TauCeti.Probability.Process.Tail.Basic`.

Its exported API is the {attr}`@[simp]` coordinate equation
{forward (full := TauCeti.Probability.processShift_apply)}`processShift_apply` and the bridges to
the path shift:
{forward (full := TauCeti.Probability.processShift_eq_shift_iterate)}`processShift_eq_shift_iterate`
(composition) and {forward (full := TauCeti.Probability.map_processShift)}`map_processShift`
(measure level).

Adapted from [cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability) (the
file DeFinetti/ViaMartingale/ShiftOperations.lean, pin
[e0532e59ceff23edab44dda9ab0655debbc9cc22](https://github.com/cameronfreer/exchangeability/commit/e0532e59ceff23edab44dda9ab0655debbc9cc22)).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The shifted random path of a process, as the {lean}`m`-fold path-space shift
{lean}`(shift α)^[m]` of the process's path (reusing the path shift):
$`\omega \mapsto (n \mapsto X (m + n) \omega)`. -/
def processShift (X : ℕ → Ω → α) (m : ℕ) : Ω → (ℕ → α) :=
  fun ω => (shift α)^[m] fun n => X n ω

omit [MeasurableSpace Ω] [MeasurableSpace α] in
/-- Coordinate equation for {name}`processShift`: its {lean}`n`th coordinate is {lean}`X (m + n)`.
-/
@[simp]
theorem processShift_apply (X : ℕ → Ω → α) (m n : ℕ) (ω : Ω) :
    processShift X m ω n = X (m + n) ω := by
  simp only [processShift, shift_iterate_apply, Nat.add_comm]

/-- The shifted process is measurable when its tail coordinates $`X (m + \cdot)` are. -/
@[fun_prop]
theorem measurable_processShift {X : ℕ → Ω → α} {m : ℕ} (hX : ∀ n, Measurable (X (m + n))) :
    Measurable (processShift X m) := by
  refine Measurable.of_eval fun n => ?_
  simpa only [processShift_apply] using hX n

omit [MeasurableSpace Ω] [MeasurableSpace α] in
/-- {lean}`processShift X m` is the {lean}`m`-fold path shift {lean}`(shift α)^[m]` composed with
the process path. -/
theorem processShift_eq_shift_iterate (X : ℕ → Ω → α) (m : ℕ) :
    processShift X m = (shift α)^[m] ∘ fun ω n => X n ω := by
  funext ω
  simp only [processShift, Function.comp_apply]

/-- Measure-level bridge: the law of the shifted process is the pushforward of the path law by the
{lean}`m`-fold path shift {lean}`(shift α)^[m]`. -/
theorem map_processShift (μ : Measure Ω) {X : ℕ → Ω → α} (hX : ∀ i, AEMeasurable (X i) μ) (m : ℕ) :
    μ.map (processShift X m) = (pathLaw μ X).map ((shift α)^[m]) := by
  rw [processShift_eq_shift_iterate, pathLaw_def,
    AEMeasurable.map_map_of_aemeasurable (measurable_shift_iterate m).aemeasurable
      (AEMeasurable.of_eval hX)]

end Probability

end TauCeti
