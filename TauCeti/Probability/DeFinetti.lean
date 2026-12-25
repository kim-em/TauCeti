/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability
public import TauCeti.Probability.DeFinetti.Representation
public import TauCeti.Probability.DeFinetti.ViaL2.Theorem
public import TauCeti.Probability.DeFinetti.ViaKoopman.Theorem
public import TauCeti.Probability.DeFinetti.CountableIndex
public import TauCeti.Probability.Exchangeability.ConditionallyIID.DirectingMap
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Unique
public import TauCeti.Probability.Exchangeability.ConditionallyIID.PathDisintegration
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Extreme
public import TauCeti.Probability.Exchangeability.PathSpace.Law.ZeroOne
public import TauCeti.Probability.DeFinetti.Correspondence
public import TauCeti.Probability.DeFinetti.CanonicalMixture
public import TauCeti.Probability.DeFinetti.WitnessAgreement
public import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence
public import TauCeti.Probability.DeFinetti.EmpiricalMeasure
public import TauCeti.Probability.DeFinetti.Coding

set_option doc.verso true

/-!
# De Finetti's theorem

The completed representation API: the summit theorems, their equivalence forms, the unique mixture
representation, both uniqueness statements, the countable-index extension, and the correspondence
between mixing laws and exchangeable path laws.

This module declares nothing of its own; it is a curated re-export, and it builds on
{module}`TauCeti.Probability.Exchangeability` rather than duplicating it.

## What is here

* {name (full := TauCeti.Probability.conditionallyIID_of_contractable)}`conditionallyIID_of_contractable`
  — the summit: contractable implies conditionally i.i.d.;
* {name (full := TauCeti.Probability.conditionallyIID_of_exchangeable)}`conditionallyIID_of_exchangeable`
  and {name (full := TauCeti.Probability.deFinetti)}`deFinetti` — de Finetti's theorem in
  conditional form;
* {name (full := TauCeti.Probability.deFinetti_equivalence)}`deFinetti_equivalence`,
  {name (full := TauCeti.Probability.contractable_iff_conditionallyIID)}`contractable_iff_conditionallyIID`,
  {name (full := TauCeti.Probability.deFinetti_RyllNardzewski_equivalence)}`deFinetti_RyllNardzewski_equivalence`
  — the equivalence forms. These and the summits above ask only for a.e. measurable coordinates,
  matching the uniqueness endpoints below;
* {name (full := TauCeti.Probability.deFinetti_viaL2)}`deFinetti_viaL2`,
  {name (full := TauCeti.Probability.conditionallyIID_of_contractable_viaL2)}`conditionallyIID_of_contractable_viaL2`
  and
  {name (full := TauCeti.Probability.deFinetti_RyllNardzewski_equivalence_viaL2)}`deFinetti_RyllNardzewski_equivalence_viaL2`
  — the same summits proved by the $`L^2` averaging route rather than the martingale one. The
  unsuffixed names above are the martingale route; the suffixed ones name the route explicitly;
* {name (full := TauCeti.Probability.deFinetti_viaKoopman)}`deFinetti_viaKoopman` and
  {name (full := TauCeti.Probability.conditionallyIID_of_contractable_viaKoopman)}`conditionallyIID_of_contractable_viaKoopman`
  — the same summits proved by the Koopman route, through the shift-invariant σ-algebra rather than
  the tail. The three route modules are independent at the import level: none imports another;
* {name (full := TauCeti.Probability.deFinetti_mixture)}`deFinetti_mixture` — the unique mixture
  representation;
* {name (full := TauCeti.Probability.mixedIID_mixingLaw_unique)}`mixedIID_mixingLaw_unique` —
  uniqueness of the mixing _law_;
* {name (full := TauCeti.Probability.conditionallyIID_ae_unique)}`conditionallyIID_ae_unique` — a.e.
  uniqueness of the directing _measure_;
* {name (full := TauCeti.Probability.ContractableLaw.invariantConditionalProbabilityMeasure_ae_eq_directingProbabilityMeasure)}`ContractableLaw.invariantConditionalProbabilityMeasure_ae_eq_directingProbabilityMeasure`
  — the Koopman route's invariant-conditioned witness agrees a.e. with the canonical
  tail-conditioned directing measure of a contractable path law;
* {name (full := TauCeti.Probability.ConditionallyIIDWith.ae_map_directing_eq_of_comp_injective)}`ConditionallyIIDWith.ae_map_directing_eq_of_comp_injective`
  — compatibility of directing measures with measurable value maps and injective coordinate
  selections;
* {name (full := TauCeti.Probability.conditionallyIID_of_exchangeableFamily)}`conditionallyIID_of_exchangeableFamily`
  — the countable-index extension;
* {name (full := TauCeti.Probability.exchangeable_extreme_iff_iid)}`exchangeable_extreme_iff_iid` —
  the extreme exchangeable laws are exactly the i.i.d. laws;
* {name (full := TauCeti.Probability.ConditionallyIIDWith.jointPathLaw_eq_iidMixtureLaw)}`ConditionallyIIDWith.jointPathLaw_eq_iidMixtureLaw`
  — the full-path joint disintegration;
* {name (full := TauCeti.Probability.exchangeableSigma_trivial_iff_iid)}`exchangeableSigma_trivial_iff_iid`
  — an exchangeable law is a product law exactly when its exchangeable σ-algebra is trivial;
* {name (full := MeasureTheory.Measure.deFinettiBarycenter)}`Measure.deFinettiBarycenter` and
  {name (full := TauCeti.Probability.deFinettiEquiv)}`deFinettiEquiv` — the affine correspondence
  carrying a mixing law to its exchangeable path law, with
  {name (full := TauCeti.Probability.deFinettiBarycenter_mem_extremePoints_iff)}`deFinettiBarycenter_mem_extremePoints_iff`
  identifying the point masses with the extreme laws and
  {name (full := TauCeti.Probability.deFinettiEquiv_convexComb)}`deFinettiEquiv_convexComb` /
  {name (full := TauCeti.Probability.deFinettiEquiv_symm_convexComb)}`deFinettiEquiv_symm_convexComb`
  giving the affinity in both directions, at the bundled level;
* {name (full := TauCeti.Probability.deFinettiMeasure)}`deFinettiMeasure` and its identifications —
  {name (full := TauCeti.Probability.pathLaw_eq_bind_infinitePi_deFinettiMeasure_of_exchangeable)}`pathLaw_eq_bind_infinitePi_deFinettiMeasure_of_exchangeable`,
  {name (full := TauCeti.Probability.eq_deFinettiMeasure_of_pathLaw_eq_bind_infinitePi)}`eq_deFinettiMeasure_of_pathLaw_eq_bind_infinitePi`
  and
  {name (full := TauCeti.Probability.deFinettiEquiv_symm_eq_deFinettiMeasure)}`deFinettiEquiv_symm_eq_deFinettiMeasure`
  — tying the canonical directing measure's law to the
  {name (full := TauCeti.Probability.deFinetti_mixture)}`deFinetti_mixture` witness and to the
  inverse of the correspondence;
* {name (full := TauCeti.Probability.deFinetti_tendsto_empiricalMeasure_apply)}`deFinetti_tendsto_empiricalMeasure_apply`
  — on each fixed measurable set, the mass given by the directing measure of an exchangeable process
  is the almost-sure limit of the empirical frequencies, with
  {name (full := TauCeti.Probability.ConditionallyIIDWith.tendsto_average_ae)}`ConditionallyIIDWith.tendsto_average_ae`
  the conditional strong law behind it;
* {name (full := TauCeti.Probability.deFinetti_empiricalMeasure)}`deFinetti_empiricalMeasure` — on a
  Polish state space, the directing measure is the almost-sure weak limit of the empirical measures
  themselves, with
  {name (full := TauCeti.Probability.ConditionallyIIDWith.tendsto_empiricalMeasure_ae)}`ConditionallyIIDWith.tendsto_empiricalMeasure_ae`
  its conditional form;
* {name (full := TauCeti.Probability.deFinetti_coding)}`deFinetti_coding` — the functional form of
  the representation: the joint law of the directing measure and an exchangeable process is the law
  of their coded pair, formed from an independent i.i.d. uniform sequence under the fixed measurable
  map {name (full := TauCeti.Probability.unitIntervalCoding)}`unitIntervalCoding`, with
  {name (full := TauCeti.Probability.exchangeableLaw_iff_exists_coding)}`exchangeableLaw_iff_exists_coding`
  the resulting path-law equivalence.

The two uniqueness statements are genuinely different, and the difference is the point of the
conditional predicate: only the law {name}`MeasureTheory.Measure.map` of μ along ν is pinned down by
the mixture identity, whereas a directing measure is pinned down almost everywhere.

## Scope

This facade exports the stable representation and uniqueness API. Proof routes keep their own
endpoints and internals in their own modules, and the worked examples live with the examples;
both are reachable directly.

## References

* O. Kallenberg, _Probabilistic Symmetries and Invariance Principles_ (Springer, 2005), Theorem 1.1,
  for the representation theorem this module exposes.
-/
