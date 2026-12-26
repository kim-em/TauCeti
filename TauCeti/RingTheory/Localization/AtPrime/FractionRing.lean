/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.LocalizationLocalization
import scripts.DocRoles

set_option doc.verso true

/-!
# The localisation of a domain at a prime, inside an abstract fraction field

Let $`R` be a domain with fraction field $`K` and let $`p` be a prime ideal of $`R`. The
localisation {name}`Localization.AtPrime` $`p` embeds in $`K`, and $`K` is again its fraction field.
Mathlib records this only for $`K` = {name}`FractionRing` $`R`: the instance
{name}`IsLocalization.instAlgebraLocalizationAtPrime`, and the {name}`IsScalarTower` and
{name}`IsFractionRing` instances beside it, all target {name}`Localization` ({name}`nonZeroDivisors`
$`R`) on the nose. A statement about a Dedekind domain $`O` and _some_ fraction field $`K` — a
number field $`K` with $`O = \mathcal{O} K`, say — cannot use them.

This file supplies the same three instances for an arbitrary fraction field $`K` (any commutative
ring with {name}`IsFractionRing` $`R` $`K`, as in Mathlib's {name}`IsFractionRing` API), from
{name}`Ideal.primeCompl_le_nonZeroDivisors`, exactly as Mathlib builds the {name}`FractionRing`
case. For $`K` = {name}`FractionRing` $`R` the new {name}`Algebra` instance is definitionally the
existing one: both are {name}`IsLocalization.localizationAlgebraOfSubmonoidLe` for
{name}`Ideal.primeCompl` $`p` ≤ {name}`nonZeroDivisors` $`R`, an {lit}`abbrev`, and they differ
only in the proof of that inequality.

## Main declarations

* {forward}`Localization.AtPrime.algebraOfIsFractionRing`, an {name}`Algebra` structure of $`K` over
  {name}`Localization.AtPrime` $`p`, the lift of {name}`algebraMap` from $`R` to $`K` along the
  localisation;
* {forward}`Localization.AtPrime.isScalarTower_of_isFractionRing`, an instance of
  {name}`IsScalarTower` $`R` ({name}`Localization.AtPrime` $`p`) $`K`, saying that lift extends
  {name}`algebraMap` from $`R` to $`K`;
* {forward}`Localization.AtPrime.isFractionRing`, an instance of {name}`IsFractionRing`
  ({name}`Localization.AtPrime` $`p`) $`K`.
* {forward}`Localization.AtPrime.faithfulSMul`: {name}`FaithfulSMul` ({name}`Localization.AtPrime`
  $`P`) ({name}`Localization.AtPrime` $`M'`) for primes of a faithfully embedded ring inside a
  domain.

The first three are global instances: the point of stating them once is that every consumer — first
the global minimal models of
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel`, where the
localisation is at a height-one prime of a Dedekind domain — finds them by instance search rather
than installing them locally at each use site. The {name}`Algebra` instance carries data and is
{lit}`noncomputable`, as {name}`IsLocalization.lift` is. Likewise,
{forward (full := Localization.AtPrime.faithfulSMul)}`faithfulSMul` is a global instance for
compatible maps between localisations at primes.

The height-one-prime specialisation, where the localisation is moreover a discrete valuation ring,
and its valuation bound are in
{module -checked}`TauCeti.RingTheory.DedekindDomain.Localization.AtPrime`.
-/

public section

namespace Localization.AtPrime

variable {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [CommRing K] [Algebra R K]
  [IsFractionRing R K] (p : Ideal R) [p.IsPrime]

/-- The localisation of a domain {lean}`R` at a prime {lean}`p` maps to any fraction field {lean}`K`
of {lean}`R`: the {name}`Algebra` structure lifting {lean}`algebraMap R K`, which inverts every
element outside {lean}`p` because those are nonzero. For $`K` = {name}`FractionRing` $`R` this is
definitionally Mathlib's {name}`IsLocalization.instAlgebraLocalizationAtPrime`. -/
noncomputable instance algebraOfIsFractionRing : Algebra (Localization.AtPrime p) K :=
  IsLocalization.localizationAlgebraOfSubmonoidLe _ _ _ _ p.primeCompl_le_nonZeroDivisors

/-- The map from {lean}`Localization.AtPrime p` to a fraction field {lean}`K` of {lean}`R` extends
{lean}`algebraMap R K`.
-/
instance isScalarTower_of_isFractionRing : IsScalarTower R (Localization.AtPrime p) K :=
  IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _
    p.primeCompl_le_nonZeroDivisors

/-- A fraction field of a domain {lean}`R` is a fraction field of the localisation of {lean}`R` at
any prime.
-/
instance isFractionRing : IsFractionRing (Localization.AtPrime p) K :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ K

/-- A compatible algebra map {lean}`Localization.AtPrime P → Localization.AtPrime M'` over a
faithful embedding $`C \to C'` into a domain {lean}`C'` is faithful. -/
instance faithfulSMul {C C' : Type*} [CommRing C] [CommRing C'] [IsDomain C'] [Algebra C C']
    [FaithfulSMul C C'] (P : Ideal C) [P.IsPrime] (M' : Ideal C') [M'.IsPrime]
    [Algebra (Localization.AtPrime P) (Localization.AtPrime M')]
    [IsScalarTower C (Localization.AtPrime P) (Localization.AtPrime M')] :
    FaithfulSMul (Localization.AtPrime P) (Localization.AtPrime M') := by
  rw [faithfulSMul_iff_algebraMap_injective]
  refine IsLocalization.injective_of_map_algebraMap_zero (M := P.primeCompl) _ _ fun c hc ↦ ?_
  have := FaithfulSMul.trans C C' (Localization.AtPrime M')
  rw [← IsScalarTower.algebraMap_apply C (Localization.AtPrime P) (Localization.AtPrime M'),
    FaithfulSMul.algebraMap_eq_zero_iff] at hc
  simp [hc]

end Localization.AtPrime

end
