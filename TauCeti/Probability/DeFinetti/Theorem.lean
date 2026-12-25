/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DeFinetti.JointRectangle
public import TauCeti.Probability.DeFinetti.BlockFactorization
-- Non-public: used only inside proofs — the bridges `MixedIID.exchangeable` and
-- `MixedIID.contractable`, from the mixture identity back to exchangeability and contractability.
import TauCeti.Probability.Exchangeability.MixedIID.Implications
import TauCeti.Probability.Exchangeability.PathSpace.Law.Bridge
import TauCeti.Probability.Exchangeability.ConditionallyIID.Map
import TauCeti.Probability.Exchangeability.ConditionallyIID.Implications
-- Non-public: used only inside proofs, to move between a process and a coordinatewise measurable
-- version of it.
import TauCeti.Probability.Exchangeability.ConditionallyIID.Congr
import scripts.DocRoles

set_option doc.verso true

/-!
# The de Finetti–Ryll-Nardzewski theorem and equivalences

The de Finetti summit in its *conditional* form, together with its conditional and mixture
equivalences.

{forward (full := TauCeti.Probability.conditionallyIID_of_contractable)}`conditionallyIID_of_contractable`
is the sharp statement: a contractable process valued in a standard Borel space is conditionally
i.i.d., a joint-law disintegration given a directing measure. Since exchangeability implies
contractability,
{forward (full := TauCeti.Probability.conditionallyIID_of_exchangeable)}`conditionallyIID_of_exchangeable`
is de Finetti's theorem in the same sharp form. For a process with a.e. measurable coordinates,
valued in a standard Borel space, under a finite measure, the conditional equivalences read

* exchangeable *iff* conditionally i.i.d.
  ({forward (full := TauCeti.Probability.deFinetti_equivalence)}`deFinetti_equivalence`),
* contractable *iff* conditionally i.i.d.
  ({forward (full := TauCeti.Probability.contractable_iff_conditionallyIID)}`contractable_iff_conditionallyIID`,
  the two-way form), and
* contractable *iff* exchangeable and conditionally i.i.d.
  ({forward (full := TauCeti.Probability.deFinetti_RyllNardzewski_equivalence)}`deFinetti_RyllNardzewski_equivalence`,
  the conjunction form, derived from the two-way form).

Their integrated-out mixture forms read

* exchangeable *iff* mixed i.i.d.
  ({forward (full := TauCeti.Probability.exchangeable_iff_mixedIID)}`exchangeable_iff_mixedIID`),
* contractable *iff* mixed i.i.d.
  ({forward (full := TauCeti.Probability.contractable_iff_mixedIID)}`contractable_iff_mixedIID`, the
  two-way form), and
* contractable *iff* exchangeable and mixed i.i.d.
  ({forward (full := TauCeti.Probability.contractable_iff_exchangeable_and_mixedIID)}`contractable_iff_exchangeable_and_mixedIID`,
  the conjunction form, derived from the two-way form)

— Kallenberg, _Probabilistic Symmetries and Invariance Principles_, Theorem 1.1 (pp. 26–28). The
hard direction is the conditional summit
({forward (full := TauCeti.Probability.conditionallyIID_of_contractable)}`conditionallyIID_of_contractable`),
projected to the mixture identity by
{name (full := TauCeti.Probability.mixedIID_of_conditionallyIID)}`mixedIID_of_conditionallyIID`; the
converse directions are the bridges
({name (full := TauCeti.Probability.MixedIID.exchangeable)}`MixedIID.exchangeable`,
{name (full := TauCeti.Probability.MixedIID.contractable)}`MixedIID.contractable`).

Both conditional implications conclude
{name (full := TauCeti.Probability.ConditionallyIID)}`ConditionallyIID`, not merely
{name (full := TauCeti.Probability.MixedIID)}`MixedIID`. The contractable theorem's witness is
reachable explicitly:
{name (full := TauCeti.Probability.conditionallyIIDWith_of_contractable_pathSpace)}`conditionallyIIDWith_of_contractable_pathSpace`
names the tail conditional law on path space and
{name (full := TauCeti.Probability.ConditionallyIIDWith.of_pathLaw)}`ConditionallyIIDWith.of_pathLaw`
transports it.

All theorems hold on an arbitrary measurable sample space $`\Omega` under an
{name (full := MeasureTheory.IsFiniteMeasure)}`IsFiniteMeasure` instance on $`\mu`; the
standard-Borel hypothesis sits only on the state space $`\alpha`, each value of the mixing
representative being a probability measure on $`\alpha`. (The _mixing law_ itself — the law of
$`\nu` — is a measure on
{name (full := MeasureTheory.ProbabilityMeasure)}`ProbabilityMeasure` $`\alpha`, not on $`\alpha`.)

The mixture equivalences are adapted from
[cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability) (file
DeFinetti/TheoremViaMartingale.lean, pin
[e0532e59ceff23edab44dda9ab0655debbc9cc22](https://github.com/cameronfreer/exchangeability/commit/e0532e59ceff23edab44dda9ab0655debbc9cc22));
those statements are the source's final wrappers, generalized from a {name}`StandardBorelSpace`
instance on $`\Omega` + probability measures to arbitrary measurable $`\Omega` + finite measures.
The conditional summit is not adapted from it: that repository's legacy
{name (full := TauCeti.Probability.ConditionallyIID)}`ConditionallyIID` denotes the mixture
identity, so it proves a strictly weaker statement.

## Main results

* {forward (full := TauCeti.Probability.conditionallyIID_of_contractable)}`conditionallyIID_of_contractable`
  — the conditional form: contractable implies conditionally i.i.d., strengthening the forward
  direction of
  {forward (full := TauCeti.Probability.contractable_iff_mixedIID)}`contractable_iff_mixedIID`.
* {forward (full := TauCeti.Probability.conditionallyIID_of_exchangeable)}`conditionallyIID_of_exchangeable`,
  {forward (full := TauCeti.Probability.deFinetti)}`deFinetti` — de Finetti's theorem in conditional
  form.
* {forward (full := TauCeti.Probability.deFinetti_equivalence)}`deFinetti_equivalence` —
  exchangeable iff conditionally i.i.d.
* {forward (full := TauCeti.Probability.contractable_iff_conditionallyIID)}`contractable_iff_conditionallyIID`
  — the two-way Ryll-Nardzewski equivalence, conditional form.
* {forward (full := TauCeti.Probability.deFinetti_RyllNardzewski_equivalence)}`deFinetti_RyllNardzewski_equivalence`
  — contractable iff exchangeable and conditionally i.i.d.
* {forward (full := TauCeti.Probability.exchangeable_iff_mixedIID)}`exchangeable_iff_mixedIID` — de
  Finetti's theorem as an equivalence, mixture form.
* {forward (full := TauCeti.Probability.contractable_iff_mixedIID)}`contractable_iff_mixedIID` — the
  two-way Ryll-Nardzewski equivalence, mixture form.
* {forward (full := TauCeti.Probability.contractable_iff_exchangeable_and_mixedIID)}`contractable_iff_exchangeable_and_mixedIID`
  — contractable iff exchangeable and mixed i.i.d.

Every statement here asks only for {name}`AEMeasurable` coordinates: the predicates involved see the
process through its finite-dimensional laws, so they do not distinguish coordinatewise a.e. equal
processes. The arguments themselves consume exact measurability, and each statement supplies it by
running on a measurable version. The route-suffixed summits keep exact measurability; see the
section note below for why.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]

/-! ### Measurable versions

Every predicate below sees the process only through its finite-dimensional laws, so all of them are
invariant under a coordinatewise $`\mu`-a.e. change of process. The hypotheses are therefore stated
with {name}`AEMeasurable` throughout, which is what the a.e. viewpoint asks for and what the
uniqueness endpoints
({name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Mixture")}`TauCeti.Probability.MixedIID.existsUnique_mixingLaw`,
{name (scope := "TauCeti.Probability.Exchangeability.ConditionallyIID.Unique")}`TauCeti.Probability.conditionallyIID_ae_unique`)
already assume. The underlying arguments consume exact measurability, so each statement runs on the
canonical measurable version of each coordinate, given by {name}`AEMeasurable.mk`, and transports
the conclusion back with
{name}`ConditionallyIID.congr_process` or {name}`MixedIID.congr_process`.

The route-suffixed summits
({name (scope := "TauCeti.Probability.DeFinetti.ViaL2.Theorem")}`TauCeti.Probability.conditionallyIID_of_contractable_viaL2`,
{name (scope := "TauCeti.Probability.DeFinetti.ViaKoopman.Theorem")}`TauCeti.Probability.deFinetti_viaKoopman`,
and
{name (scope := "TauCeti.Probability.DeFinetti.ViaL2.ConditionallyIID")}`TauCeti.Probability.Contractable.conditionallyIIDWith_directingProbabilityMeasure`)
keep exactly measurable coordinates. They certify a proof route, and the version swap is
route-neutral, so weakening them would say nothing about the route; the named-witness form
additionally _needs_ measurable coordinates, since the canonical directing measure is the
conditional law of $`X(0)`. A caller who holds an a.e. measurable process and wants a specific route
composes {name}`Contractable.congr` with {name}`ConditionallyIID.congr_process`, exactly as the
statements below do. -/

/-- Implementation of {forward}`conditionallyIID_of_contractable` for exactly measurable
coordinates. This is where the mathematics is; the exported statement adds the passage to a
measurable version. -/
private theorem conditionallyIID_of_contractable_measurable [StandardBorelSpace α] [Nonempty α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α} (hX : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n)) :
    ConditionallyIID μ X := by
  have : IsFiniteMeasure (pathLaw μ X) := by rw [pathLaw_def]; infer_instance
  exact ConditionallyIID.of_directing
    ((conditionallyIIDWith_of_contractable_pathSpace
      (Contractable.coordinate_pathLaw hX fun i => (hX_meas i).aemeasurable)).of_pathLaw hX_meas)

/-- *The conditional summit: contractable ⇒ conditionally i.i.d.* A contractable process valued in
a standard Borel space has a directing measure given which every finite distinct block is
i.i.d., as a joint-law disintegration.

This is the sharp form. It strengthens {forward}`contractable_iff_mixedIID`, whose forward direction
concludes only the mixture identity. No standard-Borel hypothesis is imposed on the sample space.

The witness is available explicitly, at the cost of exactly measurable coordinates:
{name}`conditionallyIIDWith_of_contractable_pathSpace` names the tail conditional law on path space,
and {name}`ConditionallyIIDWith.of_pathLaw` transports it. -/
theorem conditionallyIID_of_contractable [StandardBorelSpace α] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → α} (hX : Contractable μ X)
    (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    ConditionallyIID μ X := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω⟩⟩
  · exact .of_isEmpty
  · have : Nonempty α := ⟨X 0 ω⟩
    exact (conditionallyIID_of_contractable_measurable (hX.congr fun n => (hX_meas n).ae_eq_mk)
      fun n => (hX_meas n).measurable_mk).congr_process fun n => ((hX_meas n).ae_eq_mk).symm

/-- *De Finetti's theorem, conditional form.* An exchangeable process valued in a
standard Borel space is conditionally i.i.d. No standard-Borel hypothesis is imposed on the sample
space. -/
theorem conditionallyIID_of_exchangeable [StandardBorelSpace α] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → α} (hX : Exchangeable μ X)
    (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    ConditionallyIID μ X :=
  conditionallyIID_of_contractable (hX.contractable hX_meas) hX_meas

/-- *De Finetti's theorem.* An exchangeable process valued in a standard Borel space is
conditionally i.i.d. This is the conventional theorem-name handle for
{name}`conditionallyIID_of_exchangeable`. -/
theorem deFinetti [StandardBorelSpace α] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → α} (hX_meas : ∀ n, AEMeasurable (X n) μ)
    (hX : Exchangeable μ X) :
    ConditionallyIID μ X :=
  conditionallyIID_of_exchangeable hX hX_meas

/-- *De Finetti's theorem as an equivalence.* A process with a.e. measurable coordinates, valued
in a standard Borel space, is exchangeable iff it is conditionally i.i.d. -/
theorem deFinetti_equivalence [StandardBorelSpace α] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → α} (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    Exchangeable μ X ↔ ConditionallyIID μ X :=
  ⟨fun hX => conditionallyIID_of_exchangeable hX hX_meas,
    fun hX => hX.exchangeable⟩

/-- *De Finetti–Ryll-Nardzewski, two-way conditional form.* A process with a.e. measurable
coordinates, valued in a standard Borel space, under a finite measure, is contractable iff it is
conditionally i.i.d. This is the sharp conditional equivalence, matching
{forward}`contractable_iff_mixedIID` on the mixture side; the converse is
{name}`ConditionallyIID.contractable`, which needs no side hypotheses. -/
theorem contractable_iff_conditionallyIID [StandardBorelSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α} (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    Contractable μ X ↔ ConditionallyIID μ X :=
  ⟨fun hX => conditionallyIID_of_contractable hX hX_meas, fun hX => hX.contractable⟩

/-- *The de Finetti–Ryll-Nardzewski equivalence.* A process with a.e. measurable coordinates, valued
in a standard Borel space, is contractable iff it is both exchangeable and conditionally i.i.d.
Derived from the two-way {name}`contractable_iff_conditionallyIID`, with the exchangeability
conjunct supplied by {name}`ConditionallyIID.exchangeable` (the conjunct is redundant given
conditional i.i.d.-ness). -/
theorem deFinetti_RyllNardzewski_equivalence [StandardBorelSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    Contractable μ X ↔ Exchangeable μ X ∧ ConditionallyIID μ X :=
  (contractable_iff_conditionallyIID hX_meas).trans
    ⟨fun hX => ⟨hX.exchangeable, hX⟩, And.right⟩

/-- *De Finetti's theorem, mixture equivalence form* (Kallenberg, Theorem 1.1). A process with a.e.
measurable coordinates, valued in a standard Borel space, under a finite measure, is exchangeable
iff it is mixed i.i.d. The forward direction is the conditional de Finetti theorem
({name}`conditionallyIID_of_exchangeable`) followed by {name}`mixedIID_of_conditionallyIID`; the
converse is the mixture computation {name}`MixedIID.exchangeable`, which needs no side hypotheses.
-/
theorem exchangeable_iff_mixedIID [StandardBorelSpace α] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → α} (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    Exchangeable μ X ↔ MixedIID μ X :=
  ⟨fun hX => mixedIID_of_conditionallyIID (conditionallyIID_of_exchangeable hX hX_meas),
    fun hX => hX.exchangeable⟩

/-- *De Finetti–Ryll-Nardzewski, two-way mixture form.* A process with a.e. measurable coordinates,
valued in a standard Borel space, under a finite measure, is contractable iff it is mixed i.i.d.
Forward: the conditional summit ({name}`conditionallyIID_of_contractable`) followed by
{name}`mixedIID_of_conditionallyIID`; converse: {name}`MixedIID.contractable`, which needs no side
hypotheses. -/
theorem contractable_iff_mixedIID [StandardBorelSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α} (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    Contractable μ X ↔ MixedIID μ X :=
  ⟨fun hX => mixedIID_of_conditionallyIID (conditionallyIID_of_contractable hX hX_meas),
    fun hX => hX.contractable⟩

/-- *The de Finetti–Ryll-Nardzewski equivalence, mixture form* (Kallenberg, Theorem 1.1), in
conjunction form: contractable iff exchangeable and mixed i.i.d. Derived from the two-way
{name}`contractable_iff_mixedIID`, with the exchangeability conjunct supplied by
{name}`MixedIID.exchangeable` (the conjunct is redundant given mixed i.i.d.). -/
theorem contractable_iff_exchangeable_and_mixedIID [StandardBorelSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α} (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    Contractable μ X ↔ Exchangeable μ X ∧ MixedIID μ X :=
  (contractable_iff_mixedIID hX_meas).trans
    ⟨fun hX => ⟨hX.exchangeable, hX⟩, And.right⟩

end Probability

end TauCeti
