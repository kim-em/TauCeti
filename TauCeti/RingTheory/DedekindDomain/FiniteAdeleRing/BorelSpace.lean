/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.RestrictedProduct
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
public import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import scripts.DocRoles

set_option doc.verso true

/-!
# The Borel structure of finite adele rings

Let $`R` be a Dedekind domain with countably many places and finite residue fields, and let $`K` be
its fraction field; for example $`R` may be any countable such domain
({name}`IsDedekindDomain.HeightOneSpectrum.countable`), such as the ring of integers of a number
field. Its finite adele ring
$`\operatorname{FiniteAdeleRing}(R, K) = \prod^{\prime}_v [K_v, \mathcal{O}_v]` is second countable
({name}`IsDedekindDomain.FiniteAdeleRing.instSecondCountableTopology`), locally compact and
Hausdorff, hence Polish.

The finite adele ring carries the Borel σ-algebra of its restricted-product topology. It is the
σ-algebra {name}`RestrictedProduct.measurableSpace` of the underlying restricted product, so the
restricted products of local Haar measures (the restricted additive Haar measure construction) are
measures on the finite adele ring.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.instPolishSpace`: the finite adele ring is Polish.
* {forward}`IsDedekindDomain.FiniteAdeleRing.instMeasurableSpace`,
  {forward}`IsDedekindDomain.FiniteAdeleRing.instBorelSpace`: its Borel σ-algebra.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, _Algebraic Groups and Number Theory_, Vol. 1,
  2nd ed., Cambridge University Press (2023), Lemma 3.63, pp. 188–189.
-/

public section
noncomputable section

open IsDedekindDomain

namespace IsDedekindDomain.FiniteAdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The finite adele ring carries the Borel σ-algebra of its restricted-product topology. -/
instance instMeasurableSpace : MeasurableSpace (FiniteAdeleRing R K) :=
  inferInstanceAs <| MeasurableSpace <|
    RestrictedProduct (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
      (fun v ↦ v.adicCompletionIntegers K) Filter.cofinite

/-- The finite adele ring is a Borel space. -/
instance instBorelSpace : BorelSpace (FiniteAdeleRing R K) :=
  inferInstanceAs <| BorelSpace <|
    RestrictedProduct (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
      (fun v ↦ v.adicCompletionIntegers K) Filter.cofinite

variable [Countable (HeightOneSpectrum R)] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]

/-- The finite adele ring of a Dedekind domain with countably many places and finite residue
fields is Polish, being a second-countable locally compact Hausdorff space. -/
instance instPolishSpace : PolishSpace (FiniteAdeleRing R K) :=
  TauCeti.polishSpace_of_weaklyLocallyCompactSpace _

end IsDedekindDomain.FiniteAdeleRing
