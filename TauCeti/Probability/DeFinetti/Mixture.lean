/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Public: the generic mixture representation this specializes, and the directing measure whose law
-- `deFinettiMeasure` is.
public import TauCeti.Probability.Exchangeability.MixedIID.Mixture
public import TauCeti.Probability.Process.Tail.ConditionalLaw.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The de Finetti measure

The law of the canonical directing measure, as a probability measure on
{name (full := MeasureTheory.ProbabilityMeasure)}`ProbabilityMeasure` $`\alpha`,
together with the specialization of the mixture representation to it.

## Main results

* {forward (full := TauCeti.Probability.deFinettiMeasure)}`deFinettiMeasure` — the law of
  {name (full := TauCeti.Probability.tailConditionalProbabilityMeasure)}`tailConditionalProbabilityMeasure`,
  bundled as a {name (full := MeasureTheory.ProbabilityMeasure)}`ProbabilityMeasure` on
  {name (full := MeasureTheory.ProbabilityMeasure)}`ProbabilityMeasure` $`\alpha`, with
  {forward (full := TauCeti.Probability.deFinettiMeasure_toMeasure)}`deFinettiMeasure_toMeasure`
  exposing its underlying measure.
* {forward (full := TauCeti.Probability.pathLaw_eq_bind_infinitePi_deFinettiMeasure_of_mixedIIDWith)}`pathLaw_eq_bind_infinitePi_deFinettiMeasure_of_mixedIIDWith`
  — the mixture representation against it, for a process whose canonical directing measure is a
  mixing representative.

## Hypotheses

The generic representation
{name (full := TauCeti.Probability.pathLaw_eq_bind_infinitePi_of_mixedIIDWith)}`pathLaw_eq_bind_infinitePi_of_mixedIIDWith`
needs only {name (full := MeasureTheory.IsFiniteMeasure)}`IsFiniteMeasure` $`\mu`, a.e.-measurable
coordinates, and a witness. Defining
{forward (full := TauCeti.Probability.deFinettiMeasure)}`deFinettiMeasure` $`\mu` $`X`
additionally needs a probability base law
{name (full := MeasureTheory.IsProbabilityMeasure)}`IsProbabilityMeasure` $`\mu` and a
standard-Borel nonempty state space ({name}`StandardBorelSpace` $`\alpha` and {name}`Nonempty`
$`\alpha`), because the canonical directing measure is built from a conditional distribution. It
takes no measurability or tail-space hypothesis:
{name (full := MeasureTheory.ProbabilityMeasure.map)}`ProbabilityMeasure.map` is defined
for every function. The later identification uses a
{name (full := TauCeti.Probability.MixedIIDWith)}`MixedIIDWith` witness, whose definition includes
coordinatewise a.e. measurability.

No theorem here assumes {name}`StandardBorelSpace` $`\Omega`, and the specialization below takes
the witness as an explicit hypothesis rather than deriving it. That is an import boundary, not a
mathematical cost:
{name (scope := "TauCeti.Probability.DeFinetti.ViaL2.ConditionallyIID")}`TauCeti.Probability.Contractable.conditionallyIIDWith_directingProbabilityMeasure`
supplies the witness with no hypothesis on $`\Omega` at all, but it belongs to the $`L^2` route,
which this file does not import. {module -checked}`TauCeti.Probability.DeFinetti.CanonicalMixture`
does import it, and states the resulting witness-free representation theorems for contractable and
exchangeable processes.

## Final representation

The final form of the representation is the mixture form with $`\pi` the *unique* law of $`\nu`.
That uniqueness is
{name (full := TauCeti.Probability.mixedIID_mixingLaw_unique)}`mixedIID_mixingLaw_unique`, proved
alongside the generic representation in
{module}`TauCeti.Probability.Exchangeability.MixedIID.Mixture`; it is stated for
{name (full := TauCeti.Probability.MixedIIDWith)}`MixedIIDWith` witnesses and so does not mention
{forward (full := TauCeti.Probability.deFinettiMeasure)}`deFinettiMeasure`. The theorem
{name (scope := "TauCeti.Probability.DeFinetti.Representation")}`TauCeti.Probability.deFinetti_mixture`
in {module -checked}`TauCeti.Probability.DeFinetti.Representation` derives the unique mixing-law
representation from exchangeability without assuming a witness, and
{name (scope := "TauCeti.Probability.DeFinetti.CanonicalMixture")}`TauCeti.Probability.eq_deFinettiMeasure_of_pathLaw_eq_bind_infinitePi`
in {module -checked}`TauCeti.Probability.DeFinetti.CanonicalMixture` identifies its witness with
{forward (full := TauCeti.Probability.deFinettiMeasure)}`deFinettiMeasure`.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]

/-- The law of the canonical directing measure {lean}`tailConditionalProbabilityMeasure μ X`, as a
probability measure on {lean}`ProbabilityMeasure α`.

This is the *de Finetti measure* — the mixing law $`\pi` of the de Finetti representation —
_precisely when_ {lean}`tailConditionalProbabilityMeasure μ X` is a {name}`MixedIIDWith` witness for
{lean}`X`, which is what {forward}`pathLaw_eq_bind_infinitePi_deFinettiMeasure_of_mixedIIDWith`
assumes. The definition itself assumes no exchangeability or contractability, so for a general
measurable process it is just that pushforward and need not represent the path law at all.

Bundling records at the type level that the mixing law is a probability measure, and supports the
downstream weak-topology and convergence APIs, which are stated for {name}`ProbabilityMeasure`; it
coerces back to {name}`Measure` for the {name}`bind` representation. No measurability is required at
construction time: {name}`Measure.map` of a non-measurable function is a Dirac mass, so the
pushforward of a probability measure is always a probability measure. The identification of this
measure with the mixing law instead uses a {name}`MixedIIDWith` witness, which includes
coordinatewise a.e. measurability. -/
def deFinettiMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → α) :
    ProbabilityMeasure (ProbabilityMeasure α) :=
  ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω)
    (tailConditionalProbabilityMeasure μ X)

/-- The underlying measure of the de Finetti measure is the pushforward of the directing measure. -/
@[simp]
theorem deFinettiMeasure_toMeasure {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α} :
    (deFinettiMeasure μ X : Measure (ProbabilityMeasure α))
      = μ.map (tailConditionalProbabilityMeasure μ X) := by
  simpa only [deFinettiMeasure, ProbabilityMeasure.coe_mk] using
    ProbabilityMeasure.toMeasure_map
      (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω)

/-- *The mixture representation against the de Finetti measure.* When the canonical directing
measure is a mixing representative for {lean}`X`, the path law of {lean}`X` is the
{name}`deFinettiMeasure`-mixture of the infinite product measures.

The witness hypothesis is taken rather than derived, to keep this file free of any de Finetti proof
route.
{name (scope := "TauCeti.Probability.DeFinetti.CanonicalMixture")}`TauCeti.Probability.pathLaw_eq_bind_infinitePi_deFinettiMeasure_of_contractable`,
in {module -checked}`TauCeti.Probability.DeFinetti.CanonicalMixture`, discharges it from
contractability alone. -/
theorem pathLaw_eq_bind_infinitePi_deFinettiMeasure_of_mixedIIDWith {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (h : MixedIIDWith μ X (tailConditionalProbabilityMeasure μ X)) :
    pathLaw μ X
      = (deFinettiMeasure μ X : Measure (ProbabilityMeasure α)).bind
          fun P => Measure.infinitePi fun _ : ℕ => (P : Measure α) := by
  rw [deFinettiMeasure_toMeasure]
  exact pathLaw_eq_bind_infinitePi_of_mixedIIDWith h

end Probability

end TauCeti
