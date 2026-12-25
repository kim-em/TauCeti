/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.Kernel.Representation
import scripts.DocRoles

set_option doc.verso true

/-!
# Realizing a probability law by a map from the unit interval

Every standard Borel probability space $`(\Omega, \mu)` receives a measure-preserving map from
$`(I, \operatorname{volume})`: there is $`f : I \to \Omega` with
$`\operatorname{volume}.\operatorname{map}(f) = \mu`. This is Theorem A.9 of Janson's _Graphons, cut
norm and distance, couplings and rearrangements_.

*Atoms are allowed.* No atomless hypothesis appears, and none is needed: the statement is an
existence claim about a map _into_ $`\Omega`, not a bijection, so a law concentrated on finitely
many points is realized by a step function on $`I`. The regressions below pin this down at a Dirac
mass, at a finite mixture, and at a mixture of an atom with a continuous part — the cases where an
atomless reading of the theorem would fail.

This is the transport underlying the identification of coupling cut distance with the classical
measure-preserving-map infimum: every coupling, being itself standard Borel, is realized by a pair
of such maps. That identification is not proved here.

## Main results

* {forward}`MeasureTheory.Measure.exists_measurePreserving_from_unitInterval` — a measure-preserving
  $`f : I \to \Omega` realizing any standard-Borel probability law.

## Implementation

Mathlib's {name}`MeasureTheory.Measure.exists_measurable_map_eq` already supplies the function and
the pushforward identity; the content here is packaging them as
{name (full := MeasureTheory.MeasurePreserving)}`MeasurePreserving`, which is definitionally that
pair. Mathlib states it with {forward_lean}`[Nonempty Ω]`, which is not carried here: a probability
measure on $`\Omega` already forces $`\Omega` to be nonempty, and
{name (full := MeasureTheory.nonempty_of_isProbabilityMeasure)}`nonempty_of_isProbabilityMeasure`
supplies the instance inside the proof.

## References

* S. Janson, _Graphons, cut norm and distance, couplings and rearrangements_, NYJM Monographs 4
  (2013), Theorem A.9.
-/

public section

open MeasureTheory unitInterval

open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- *Janson A.9.* Every standard Borel probability space receives a measure-preserving map from
the unit interval with Lebesgue measure.

No atomless hypothesis is needed: {lean}`μ` may be a Dirac mass, a finite mixture, or a mixture of
atoms with a continuous part. -/
theorem exists_measurePreserving_from_unitInterval (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ f : I → Ω, MeasurePreserving f volume μ := by
  have := nonempty_of_isProbabilityMeasure μ
  exact μ.exists_measurable_map_eq.imp fun _ h ↦ ⟨h.1, h.2⟩

/-! ### Regressions: the atomic cases

{forward}`exists_measurePreserving_from_unitInterval` is stated without an atomless hypothesis.
These three instantiations are what that buys, and they fail for any formulation that quietly
assumes $`\mu` has no atoms. -/

/-- Regression: a Dirac mass is realized, by the constant map. -/
private theorem exists_measurePreserving_from_unitInterval_dirac (a : Ω) :
    ∃ f : I → Ω, MeasurePreserving f volume (Measure.dirac a) :=
  exists_measurePreserving_from_unitInterval _

/-- Regression: a finite mixture of atoms is realized. -/
private theorem exists_measurePreserving_from_unitInterval_finite_atomic (a b : Ω) :
    ∃ f : I → Ω, MeasurePreserving f volume
      ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  have : IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
    constructor; simp [ENNReal.inv_two_add_inv_two]
  exact exists_measurePreserving_from_unitInterval _

/-- Regression: a mixture of an atom with a continuous part is realized. -/
private theorem exists_measurePreserving_from_unitInterval_mixed :
    ∃ f : I → ℝ, MeasurePreserving f volume
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)
        + (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)
      + (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    constructor; simp [Real.volume_Icc, ENNReal.inv_two_add_inv_two]
  exact exists_measurePreserving_from_unitInterval _

end MeasureTheory.Measure
