/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Localization.FractionRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The localization away from a non-zero-divisor, inside a fraction ring

Let $`R` be a commutative semiring with total ring of fractions $`K` (any commutative semiring with
{name}`IsFractionRing` for $`R` and $`K`, as in Mathlib's {name}`IsFractionRing` API) and let $`f`
be a non-zero-divisor of $`R`; for a domain, any nonzero $`f`
({name}`mem_nonZeroDivisors_of_ne_zero`). The localization {name}`Localization.Away` of $`f` maps to
$`K`, and $`K` is again its fraction ring. This is the analogue for {name}`Localization.Away` of
{module -checked}`TauCeti.RingTheory.Localization.AtPrime.FractionRing`, built the same way from
{name}`IsLocalization.localizationAlgebraOfSubmonoidLe`, here for the inequality
{name}`Submonoid.powers` $`f` ≤ {name}`nonZeroDivisors` $`R` given by {name}`Submonoid.powers_le`.

Unlike the prime case, the construction needs the hypothesis that $`f` is a non-zero-divisor (for
$`f = 0` the localization is the zero ring, which has no map to a nontrivial $`K`), so the
declarations below are a definition and theorems about it rather than global instances. A consumer
installs them locally.

{forward (full := Localization.Away.isFractionRing)}`isFractionRing` applies
{name}`Submonoid.isFractionRing_of_isLocalization`, the semiring version of Mathlib's
{name}`IsFractionRing.isFractionRing_of_isLocalization`.

## Main declarations

* {forward}`Localization.Away.algebraOfIsFractionRing`, an {name}`Algebra` structure from
  {name}`Localization.Away` of $`f` to $`K`, the lift of {name}`algebraMap` from $`R` to $`K` along
  the localization;
* {forward}`Localization.Away.isScalarTower_of_isFractionRing`, an {name}`IsScalarTower` instance
  for $`R`, {name}`Localization.Away` of $`f` and $`K`, saying that lift extends {name}`algebraMap`
  from $`R` to $`K`;
* {forward}`Localization.Away.isFractionRing`, stating {name}`IsFractionRing` for
  {name}`Localization.Away` of $`f` and $`K`.
-/

public section

namespace Localization.Away

variable {R : Type*} [CommSemiring R] (K : Type*) [CommSemiring K] [Algebra R K]
  [IsFractionRing R K] {f : R}

/-- For a non-zero-divisor {lean}`f` of {lean}`R`, the localization $`R_f` maps to any fraction ring
{lean}`K` of {lean}`R`: the {name}`Algebra` structure lifting {lean}`algebraMap R K`, which inverts
the powers of {lean}`f` because they are non-zero-divisors. -/
noncomputable abbrev algebraOfIsFractionRing (hf : f ∈ nonZeroDivisors R) :
    Algebra (Localization.Away f) K :=
  IsLocalization.localizationAlgebraOfSubmonoidLe _ _ _ _ (Submonoid.powers_le.mpr hf)

/-- The map {name}`algebraOfIsFractionRing` from $`R_f` to a fraction ring {lean}`K` of {lean}`R`
extends {lean}`algebraMap R K`. -/
theorem isScalarTower_of_isFractionRing (hf : f ∈ nonZeroDivisors R) :
    letI := algebraOfIsFractionRing K hf
    IsScalarTower R (Localization.Away f) K :=
  IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ _

/-- Along {name}`algebraOfIsFractionRing`, a fraction ring {lean}`K` of a commutative semiring
{lean}`R` is a fraction ring of the localization $`R_f` away from a non-zero-divisor {lean}`f`. -/
theorem isFractionRing (hf : f ∈ nonZeroDivisors R) :
    letI := algebraOfIsFractionRing K hf
    IsFractionRing (Localization.Away f) K :=
  letI := algebraOfIsFractionRing K hf
  haveI := isScalarTower_of_isFractionRing K hf
  (Submonoid.powers f).isFractionRing_of_isLocalization _ _

end Localization.Away

end
