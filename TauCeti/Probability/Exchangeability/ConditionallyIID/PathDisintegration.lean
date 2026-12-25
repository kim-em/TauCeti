/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.ConditionallyIID.Basic
public import TauCeti.Probability.Process.IIDMixture.Basic
public import TauCeti.Probability.Process.PathLaw.Joint
-- Non-public: mixing-law uniqueness is used only inside the proof of
-- `ConditionallyIIDWith.jointPathLaw_eq_of_pathLaw_eq`.
import TauCeti.Probability.Exchangeability.MixedIID.Mixture
import scripts.DocRoles

set_option doc.verso true

/-!
# The full-path joint disintegration

{name (full := TauCeti.Probability.ConditionallyIIDWith)}`ConditionallyIIDWith`, for a measure
$`\mu`, a process $`X` and a directing measure $`\nu`, constrains the joint law of
$`(\nu, \operatorname{block})` along each _finite_ selection of coordinates. This file upgrades
that to the whole path at once: the joint law of the directing measure together with the entire
process is the disintegration
$`\int \delta_{\nu(\omega)} \otimes (\nu(\omega))^{\otimes\mathbb{N}} \, d\mu(\omega)`.

## Main results

* {forward}`TauCeti.Probability.ConditionallyIIDWith.jointPathLaw_eq_iidMixtureLaw`
* {forward}`TauCeti.Probability.ConditionallyIIDWith.jointPathLaw_eq_of_pathLaw_eq` — the joint law
  depends on the process only through its path law.

## Implementation

The right-hand side is not a new construction:
{name (full := TauCeti.Probability.iidMixtureLaw)}`iidMixtureLaw` of $`\nu_*\mu` and {name}`id`
is the canonical two-stage law of {module}`TauCeti.Probability.Process.IIDMixture.Basic` — draw a
probability measure from the mixing law the pushforward
{name (full := MeasureTheory.Measure.map)}`map` of $`\mu` along $`\nu`, then sample i.i.d. from
it, keeping the drawn measure as a coordinate. So the theorem says the abstract conditional
predicate is _exactly_ realised by that generative construction, which is a stronger statement
than naming a bespoke disintegration measure would be.

Both measures live on $`\operatorname{ProbabilityMeasure}(\alpha) \times (\mathbb{N} \to \alpha)`,
and the proof identifies them prefix by prefix. For the joint law that prefix marginal is the
defining identity of {name (full := TauCeti.Probability.ConditionallyIIDWith)}`ConditionallyIIDWith`
at the selection {forward_lean}`Fin n → ℕ`, which is
{forward (full := TauCeti.Probability.ConditionallyIIDWith.map_prefixProjPair_jointPathLaw_eq_disintegration)}`map_prefixProjPair_jointPathLaw_eq_disintegration`.
For the mixture law it is
{name (full := TauCeti.Probability.map_prefixProjPair_iidMixtureLaw)}`map_prefixProjPair_iidMixtureLaw`
— a general fact about {name (full := TauCeti.Probability.iidMixtureLaw)}`iidMixtureLaw`, and so
kept with the construction in {module}`TauCeti.Probability.Process.IIDMixture.Basic` — proved
fibrewise: over each point $`t` of the mixing law the fibre
$`\delta_t \otimes (P t)^{\otimes\mathbb{N}}` projects to
$`\delta_t \otimes (P(t))^{\otimes \operatorname{Fin}(n)}`, which is
{name (full := TauCeti.MeasureTheory.map_infinitePi_pair_block)}`map_infinitePi_pair_block` at the
prefix selection — the tag $`t` and the sampled law $`P(t)` differ there, which is why that lemma
carries an arbitrary tag. Instantiating at the identity kernel and pushing the bind back along
$`\nu` makes the two prefix marginals agree, and
{name (full := TauCeti.Probability.measure_eq_of_prefixProjPair_map_eq)}`measure_eq_of_prefixProjPair_map_eq`
promotes the agreement to equality of the full measures.

That last step is where the paired prefix maps
{forward_lean (ns := TauCeti.Probability.ConditionallyIIDWith)}`prefixProjPair` earn their keep.
Mathlib's {name (full := MeasureTheory.IsProjectiveLimit)}`IsProjectiveLimit` is stated for pure
dependent products $`\forall i,\ \alpha(i)`, so it does not apply to a product with a fixed first
factor;
{name (full := TauCeti.Probability.measure_eq_of_prefixProjPair_map_eq)}`measure_eq_of_prefixProjPair_map_eq`
instead replicates the first factor at every coordinate to reduce to the honest path case.

## References

* O. Kallenberg, _Probabilistic Symmetries and Invariance Principles_ (Springer, 2005), §1.1, where
  the conditional predicate is stated blockwise.

The path-level form is what downstream work consumes — empirical measures as objects, the
affine/barycenter representation, and ergodic decomposition all read the joint law of $`(\nu, X)` in
one piece rather than block by block.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {μ : Measure Ω} {X : ℕ → Ω → α} {ν : Ω → ProbabilityMeasure α}

/-- The prefix pushforward of the joint path law is the block-level disintegration, by the defining
identity at the first {lean}`n` coordinates. -/
theorem ConditionallyIIDWith.map_prefixProjPair_jointPathLaw_eq_disintegration
    (h : ConditionallyIIDWith μ X ν) (n : ℕ) :
    (jointPathLaw μ X ν).map (prefixProjPair (ProbabilityMeasure α) α n)
      = μ.bind fun ω =>
          (Measure.dirac (ν ω)).prod (ProbabilityMeasure.pi fun _ : Fin n => ν ω).toMeasure := by
  rw [map_prefixProjPair_jointPathLaw h.aemeasurable h.measurable_directing.aemeasurable n]
  exact h.jointLaw_eq_disintegration (fun i : Fin n => (i : ℕ)) Fin.val_injective

/-! ### The full-path disintegration -/

/-- *The full-path joint disintegration.* For a conditionally i.i.d. process the joint law of the
directing measure together with the _whole_ path is the disintegration
$`\int \delta_{\nu(\omega)} \otimes (\nu(\omega))^{\otimes\mathbb{N}} \, d\mu(\omega)`.

The definition of {name}`ConditionallyIIDWith` gives this along each finite selection of
coordinates; this upgrades it to the entire path at once. -/
theorem ConditionallyIIDWith.jointPathLaw_eq_iidMixtureLaw [IsFiniteMeasure μ]
    (h : ConditionallyIIDWith μ X ν) :
    jointPathLaw μ X ν = iidMixtureLaw (μ.map ν) id := by
  have : IsFiniteMeasure (jointPathLaw μ X ν) := by
    rw [jointPathLaw_def]; exact Measure.isFiniteMeasure_map _ _
  refine measure_eq_of_prefixProjPair_map_eq fun n => ?_
  set F : ProbabilityMeasure α → Measure (ProbabilityMeasure α × (Fin n → α)) := fun Q =>
    (Measure.dirac Q).prod (ProbabilityMeasure.pi fun _ : Fin n => Q).toMeasure with hF
  have hker : Measurable F :=
    TauCeti.MeasureTheory.measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure _
      measurable_id
  rw [ConditionallyIIDWith.map_prefixProjPair_jointPathLaw_eq_disintegration h n,
    map_prefixProjPair_iidMixtureLaw
      (P := (id : ProbabilityMeasure α → ProbabilityMeasure α)) measurable_id n]
  simp only [id_eq]
  rw [← hF, Measure.bind_map h.measurable_directing.aemeasurable
    hker.aemeasurable]

/-- *The joint law of a directing measure and a path is a function of the path law.* Two
conditionally i.i.d. processes with the same path law — on possibly different sample spaces — have
directing measures jointly distributed with the path in the same way.

This is the conditional-side companion of {name}`mixedIID_mixingLaw_eq_of_pathLaw_eq`, and is
strictly stronger than it: the mixing law is the first marginal of the joint law. It fails for a
mere mixing representative, whose coupling with the path is not determined — an independent copy of
a directing measure witnesses {name}`MixedIIDWith` with a different joint law.

The proof is the full-path disintegration read twice: each joint law is the canonical two-stage
law {name}`iidMixtureLaw` of its mixing law, and equal path laws give equal mixing laws. -/
theorem ConditionallyIIDWith.jointPathLaw_eq_of_pathLaw_eq {Ω' : Type*} [MeasurableSpace Ω']
    [IsFiniteMeasure μ] {μ' : Measure Ω'} [IsFiniteMeasure μ'] {Y : ℕ → Ω' → α}
    {ν' : Ω' → ProbabilityMeasure α}
    (h : ConditionallyIIDWith μ X ν) (h' : ConditionallyIIDWith μ' Y ν')
    (hpath : pathLaw μ X = pathLaw μ' Y) :
    jointPathLaw μ X ν = jointPathLaw μ' Y ν' := by
  rw [h.jointPathLaw_eq_iidMixtureLaw, h'.jointPathLaw_eq_iidMixtureLaw,
    mixedIID_mixingLaw_eq_of_pathLaw_eq (mixedIIDWith_of_conditionallyIIDWith h)
      (mixedIIDWith_of_conditionallyIIDWith h') hpath]

end Probability

end TauCeti
