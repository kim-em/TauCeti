/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.ProbabilityMeasure
public import TauCeti.Probability.Process.PathLaw.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Probability.Kernel.CondDistrib
import scripts.DocRoles

set_option doc.verso true

/-!
# Shift-invariant conditional laws on path space

For a finite measure on one-sided path space, this file bundles the conditional law of the initial
coordinate given {name}`MeasurableSpace.invariants` of $`\operatorname{shift}` on paths in $`\alpha`
(written shift α) as a random probability measure. Its measurable-set evaluations are conditional
expectations of initial-coordinate indicators.

No stationarity or exchangeability assumption is needed. The construction supplies a conditional
law for arguments that condition on shift-invariant events. It does not assert conditional
independence of coordinates. Conditioning on the process tail is a different construction: the
tail and shift-invariant σ-algebras need not agree.

## Main results

* {forward (full := TauCeti.Probability.invariantConditionalProbabilityMeasure)}`invariantConditionalProbabilityMeasure`
  — the conditional law;
* {forward (full := TauCeti.Probability.invariantConditionalProbabilityMeasure_toMeasure)}`invariantConditionalProbabilityMeasure_toMeasure`
  — its underlying measure, the abstraction boundary that lets measure-level operations cross
  without unfolding the definition;
* {forward (full := TauCeti.Probability.measurable_invariants_invariantConditionalProbabilityMeasure)}`measurable_invariants_invariantConditionalProbabilityMeasure`
  — measurability relative to the invariant σ-algebra;
* {forward (full := TauCeti.Probability.measurable_invariantConditionalProbabilityMeasure)}`measurable_invariantConditionalProbabilityMeasure`
  — the ambient corollary;
* {forward (full := TauCeti.Probability.invariantConditionalProbabilityMeasure_ae_eq_condExp)}`invariantConditionalProbabilityMeasure_ae_eq_condExp`
  — the characteristic property: evaluated on a measurable set, it is a version of the conditional
  expectation of that set's indicator at coordinate $`0`, given the invariant σ-algebra.

Adapted from the tail-conditional-law construction in
{module -checked}`TauCeti.Probability.Process.Tail.ConditionalLaw.Basic`, following
[cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability)
([DeFinetti/ViaMartingale/DirectingMeasure.lean](https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/DeFinetti/ViaMartingale/DirectingMeasure.lean),
pin
[e0532e59ceff23edab44dda9ab0655debbc9cc22](https://github.com/cameronfreer/exchangeability/commit/e0532e59ceff23edab44dda9ab0655debbc9cc22)).
Here the conditioning σ-algebra is {name}`MeasurableSpace.invariants` of $`\operatorname{shift}` on
paths in $`\alpha` (written shift α) rather than $`\operatorname{tailProcess}(X)`, and the bundling
uses {name (full := ProbabilityTheory.Kernel.probabilityMeasure)}`Kernel.probabilityMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

namespace Probability

variable {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]

/-- The *invariant conditional law*: the conditional law of the initial coordinate $`x(0)` given
the shift-invariant σ-algebra, bundled as a {name}`ProbabilityMeasure`.

The invariant σ-algebra is a _non-ambient_ {name}`MeasurableSpace` on $`\mathbb{N} \to \alpha`, so
it must be pinned at every layer — both on the bundling wrapper and on the {name}`condDistrib` whose
fibres it bundles. -/
def invariantConditionalProbabilityMeasure (ρ : Measure (ℕ → α)) [IsFiniteMeasure ρ] :
    (ℕ → α) → ProbabilityMeasure α :=
  Kernel.probabilityMeasure (mβ := MeasurableSpace.invariants (shift α))
    (@condDistrib (ℕ → α) (ℕ → α) α _ _ _ _ (MeasurableSpace.invariants (shift α))
      (fun x => x 0) id ρ _)

/-- The underlying measure is the invariant-indexed {name}`condDistrib` fibre.

This is the abstraction boundary: downstream measure-level reasoning goes through this lemma rather
than unfolding the definition. -/
@[simp]
theorem invariantConditionalProbabilityMeasure_toMeasure {ρ : Measure (ℕ → α)} [IsFiniteMeasure ρ]
    (x : ℕ → α) :
    (invariantConditionalProbabilityMeasure ρ x : Measure α)
      = (@condDistrib (ℕ → α) (ℕ → α) α _ _ _ _ (MeasurableSpace.invariants (shift α))
          (fun x => x 0) id ρ _) x := by
  simp only [invariantConditionalProbabilityMeasure, Kernel.probabilityMeasure_toMeasure]

/-- The invariant conditional law is measurable with respect to the *invariant* σ-algebra. -/
theorem measurable_invariants_invariantConditionalProbabilityMeasure {ρ : Measure (ℕ → α)}
    [IsFiniteMeasure ρ] :
    Measurable[MeasurableSpace.invariants (shift α)] (invariantConditionalProbabilityMeasure ρ) :=
  Kernel.measurable_probabilityMeasure (mβ := MeasurableSpace.invariants (shift α))
    (@condDistrib (ℕ → α) (ℕ → α) α _ _ _ _ (MeasurableSpace.invariants (shift α))
      (fun x => x 0) id ρ _)

/-- The ambient corollary, by monotonicity along {name}`MeasurableSpace.invariants_le`. -/
@[fun_prop]
theorem measurable_invariantConditionalProbabilityMeasure {ρ : Measure (ℕ → α)}
    [IsFiniteMeasure ρ] :
    Measurable (invariantConditionalProbabilityMeasure ρ) :=
  measurable_invariants_invariantConditionalProbabilityMeasure.mono
    (MeasurableSpace.invariants_le _) le_rfl

/-- *Characteristic property.* Evaluated on a measurable set {lean}`B`, the invariant conditional
law is a version of the conditional expectation of $`𝟙_B \circ (\cdot 0)` given the shift-invariant
σ-algebra.

This is what identifies the witness: everything the Koopman route needs to know about it is that
its evaluations are these conditional expectations. -/
theorem invariantConditionalProbabilityMeasure_ae_eq_condExp {ρ : Measure (ℕ → α)}
    [IsFiniteMeasure ρ] {B : Set α} (hB : MeasurableSet B) :
    (fun x => ((invariantConditionalProbabilityMeasure ρ x : Measure α)).real B)
      =ᵐ[ρ] ρ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (fun x : ℕ → α => x 0) |
        MeasurableSpace.invariants (shift α)] := by
  have hid : @Measurable (ℕ → α) (ℕ → α) _ (MeasurableSpace.invariants (shift α)) id :=
    measurable_id'' (MeasurableSpace.invariants_le (shift α))
  have hcoord : Measurable fun x : ℕ → α => x 0 := measurable_pi_apply 0
  have h := condDistrib_ae_eq_condExp (μ := ρ) (Y := fun x : ℕ → α => x 0)
    (X := (id : (ℕ → α) → (ℕ → α))) hid hcoord hB
  rw [MeasurableSpace.comap_id] at h
  have hpre : ((fun x : ℕ → α => x 0) ⁻¹' B).indicator (fun _ => (1 : ℝ))
      = Set.indicator B (fun _ => (1 : ℝ)) ∘ (fun x : ℕ → α => x 0) := by
    funext y
    exact Set.indicator_comp_right (g := fun _ => (1 : ℝ)) (fun x : ℕ → α => x 0)
  rw [hpre] at h
  simpa only [invariantConditionalProbabilityMeasure_toMeasure, id_eq] using h

end Probability

end TauCeti
