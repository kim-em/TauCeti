/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DeFinetti.ViaKoopman.CylinderMass
public import TauCeti.Probability.DeFinetti.ConditionalCommonEnding
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Map
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Bridge
import scripts.DocRoles

set_option doc.verso true

/-!
# de Finetti via Koopman operators and the shift-invariant σ-algebra

The summit of the Koopman route.

On path space the witness is
{name (full := TauCeti.Probability.invariantConditionalProbabilityMeasure)}`invariantConditionalProbabilityMeasure`,
the conditional law of the first coordinate given the σ-algebra {name}`MeasurableSpace.invariants`
of {name (full := TauCeti.Probability.shift)}`shift`. The block-cylinder mass computed in
{module}`TauCeti.Probability.DeFinetti.ViaKoopman.CylinderMass` is exactly the hypothesis
{name (full := TauCeti.Probability.conditionallyIIDWith_of_measure_inter_blockCylinder_eq_setLIntegral)}`conditionallyIIDWith_of_measure_inter_blockCylinder_eq_setLIntegral`
consumes, so the path-space statement follows at once;
{name (full := TauCeti.Probability.ConditionallyIIDWith.of_pathLaw)}`ConditionallyIIDWith.of_pathLaw`
carries it to an arbitrary space.

## Main results

* {forward (full := TauCeti.Probability.ContractableLaw.conditionallyIIDWith_invariantConditionalProbabilityMeasure)}`ContractableLaw.conditionallyIIDWith_invariantConditionalProbabilityMeasure`
  — the path-space form, with its witness;
* {forward (full := TauCeti.Probability.conditionallyIID_of_contractable_viaKoopman)}`conditionallyIID_of_contractable_viaKoopman`
  — a contractable process is conditionally i.i.d.;
* {forward (full := TauCeti.Probability.deFinetti_viaKoopman)}`deFinetti_viaKoopman` — an
  exchangeable process is conditionally i.i.d.

## How this route differs from $`L^2`

The two routes are independent at the import level: nothing here reaches the $`L^2` route's
modules, such as {module -checked}`TauCeti.Probability.DeFinetti.ViaL2.Theorem`. The mathematical
difference is in what the block comparison rests on. The $`L^2` route compares two selections
_distributionally_, as an a.e. identity of conditional expectations given the tail. This
route uses actual invariance of the test event under the shift, and
{name (scope := "TauCeti.Probability.Process.Tail.ShiftInvariant")}`TauCeti.Probability.invariants_shift_lt_pathTail`
shows those σ-algebras genuinely differ — strictly, already over {name}`Bool`. They are deliberately
not unified into one σ-algebra-parametric theorem.

Both routes are finite-measure statements: these wrappers and
{name (scope := "TauCeti.Probability.DeFinetti.ViaL2.Theorem")}`TauCeti.Probability.deFinetti_viaL2`
alike ask only for a {name}`MeasureTheory.IsFiniteMeasure` instance on μ. Nothing in the Koopman
chain needs more: the mean ergodic input and the witness are both finite-measure statements.

## Source

No material is adapted from
[cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability). Its Koopman
development concludes the mixture identity; the results here package Tau Ceti's joint-law
disintegration, and are assembled from this repository's own block transport, decoupling and
factorization.

## References

* O. Kallenberg, _Probabilistic Symmetries and Invariance Principles_, Springer, 2005, Chapter 1.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- *The path-space form.* A contractable path law is conditionally i.i.d. with the conditional
law of the first coordinate given the shift-invariant σ-algebra as its witness. -/
theorem ContractableLaw.conditionallyIIDWith_invariantConditionalProbabilityMeasure
    [StandardBorelSpace α] [Nonempty α]
    {ρ : Measure (ℕ → α)} [IsFiniteMeasure ρ] (hρ : ContractableLaw ρ) :
    ConditionallyIIDWith ρ (fun j (x : ℕ → α) => x j)
      (invariantConditionalProbabilityMeasure ρ) := by
  refine conditionallyIIDWith_of_measure_inter_blockCylinder_eq_setLIntegral
    (fun n => (measurable_pi_apply n).aemeasurable)
    ((measurable_invariants_invariantConditionalProbabilityMeasure).mono
      (MeasurableSpace.invariants_le (shift α)) le_rfl) ?_
  intro r k hk S hS B hB
  exact hρ.measure_inter_blockCylinder_eq_setLIntegral_of_measurableSet_invariants hk
    (measurable_invariants_invariantConditionalProbabilityMeasure hS) hB

/-- *A contractable process is conditionally i.i.d.*, via the Koopman route. -/
theorem conditionallyIID_of_contractable_viaKoopman [StandardBorelSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : Contractable μ X) (hX_meas : ∀ n, Measurable (X n)) :
    ConditionallyIID μ X := by
  have hXae : ∀ i, AEMeasurable (X i) μ := fun i => (hX_meas i).aemeasurable
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω⟩⟩
  · exact .of_isEmpty
  have : Nonempty α := ⟨X 0 ω⟩
  -- Supplied for instance resolution below, not referenced by name.
  have : IsFiniteMeasure (pathLaw μ X) := by
    rw [pathLaw_def]
    exact Measure.isFiniteMeasure_map μ _
  exact ConditionallyIID.of_directing (ConditionallyIIDWith.of_pathLaw hX_meas
    ((hX.contractableLaw_pathLaw hXae).conditionallyIIDWith_invariantConditionalProbabilityMeasure))

/-- *de Finetti's theorem via Koopman operators.* An exchangeable process on a standard Borel
state space is conditionally i.i.d. -/
theorem deFinetti_viaKoopman [StandardBorelSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX_meas : ∀ n, Measurable (X n)) (hX : Exchangeable μ X) :
    ConditionallyIID μ X :=
  conditionallyIID_of_contractable_viaKoopman
    (hX.contractable fun n => (hX_meas n).aemeasurable) hX_meas

end Probability

end TauCeti

end
