/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
-- Proof-only: the general localization `Ideal.valuationSubringAtPrime`, its equivariance and
-- stabilizer, and its identification with `valuationSubringAtPrime` at a place.
import TauCeti.RingTheory.DedekindDomain.Prufer
import scripts.DocRoles

set_option doc.verso true

/-!
# Group actions on the valuation subrings at the places of a Dedekind domain

Let $`R` be a Dedekind domain with fraction field $`L`, and let a group $`G` act on $`R` and $`L` by
ring automorphisms, compatibly ({name}`SMulDistribClass` for $`G`, $`R` and $`L`). Then $`G` acts on
the places {name (full := IsDedekindDomain.HeightOneSpectrum)}`HeightOneSpectrum` of $`R` through
{name}`IsDedekindDomain.HeightOneSpectrum.pointwiseMulAction`, with the ideal
{name (full := IsDedekindDomain.HeightOneSpectrum.asIdeal)}`asIdeal` of $`\sigma \cdot w` equal to
$`\sigma` applied to the ideal of $`w`. This file compares that action with Mathlib's pointwise
action on valuation subrings of $`L`: the localization of $`R` at $`\sigma \cdot w`, as a valuation
subring of $`L`, is the image under $`\sigma` of the localization at $`w`, and the stabilizer of
$`w` under $`\operatorname{Gal}(L/K)`, the group of $`K`-algebra automorphisms of $`L`
({name}`AlgEquiv`) is Mathlib's decomposition subgroup
{name}`ValuationSubring.decompositionSubgroup` of the valuation subring
$`\operatorname{valuationSubringAtPrime}(L, w)`. These are the Dedekind case of the general
{name}`Ideal.smul_valuationSubringAtPrime` and {name}`ValuationSubring.IsCenteredAt.stabilizer_eq`
(a valuation subring is determined by its centre), through
{name}`IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_asIdeal`.

For an extension of number fields $`L/K` and $`R = \mathcal{O} L`, this is the Galois action on the
finite places of $`L`, and the stabilizer of a finite place is its decomposition group.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.smul_valuationSubringAtPrime`:
  $`\sigma \cdot \operatorname{valuationSubringAtPrime}(L, w) = \operatorname{valuationSubringAtPrime}(L, \sigma \cdot w)`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.stabilizer_valuationSubringAtPrime`: for any group
  acting compatibly, the stabilizer of a place is the stabilizer of its valuation subring.
* {forward}`IsDedekindDomain.HeightOneSpectrum.stabilizer_eq_decompositionSubgroup`: the stabilizer
  of a place is the decomposition subgroup of its valuation subring.

## References

* {cite "Neukirch1992"}[J. Neukirch, _Algebraic Number Theory_], Chapter I, §9 and Chapter II, §9.
-/

public section

open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

section DedekindDomain

variable {L R : Type*} [Field L] [CommRing R] [IsDedekindDomain R] [Algebra R L]
  [IsFractionRing R L]

section Group

variable {G : Type*} [Group G] [MulSemiringAction G L] [MulSemiringAction G R]
  [SMulDistribClass G R L]

/-- The localization of a Dedekind domain {lean}`R` at $`\sigma \cdot w`, as a valuation subring of
its fraction field {lean}`L`, is the image under {lean}`σ` of the localization at {lean}`w`, for a
group acting compatibly on {lean}`R` and {lean}`L` by ring automorphisms. -/
@[simp]
theorem smul_valuationSubringAtPrime (σ : G) (w : HeightOneSpectrum R) :
    σ • valuationSubringAtPrime L w = valuationSubringAtPrime L (σ • w) := by
  simp [← valuationSubringAtPrime_asIdeal, Ideal.smul_valuationSubringAtPrime]

/-- The stabilizer of a place {lean}`w` is the stabilizer of its valuation subring
{lean}`valuationSubringAtPrime L w`. -/
theorem stabilizer_valuationSubringAtPrime (w : HeightOneSpectrum R) :
    MulAction.stabilizer G (valuationSubringAtPrime L w) = MulAction.stabilizer G w := by
  rw [stabilizer_eq_stabilizer_asIdeal, ← valuationSubringAtPrime_asIdeal (L := L)]
  exact Ideal.isCenteredAt_valuationSubringAtPrime.stabilizer_eq

end Group

variable {K : Type*} [Field K] [Algebra K L] [MulSemiringAction (L ≃ₐ[K] L) R]
  [SMulDistribClass (L ≃ₐ[K] L) R L]

/-- The stabilizer of a place {lean}`w` of a Dedekind domain {lean}`R` with fraction field
{lean}`L`, under an action of $`\operatorname{Gal}(L/K)` on {lean}`R` compatible with its action on
{lean}`L`, is Mathlib's decomposition subgroup of the valuation subring
{lean}`valuationSubringAtPrime L w`. For $`R = \mathcal{O} L` this is the stabilizer of a finite
place of the number field {lean}`L`. -/
theorem stabilizer_eq_decompositionSubgroup (w : HeightOneSpectrum R) :
    MulAction.stabilizer (L ≃ₐ[K] L) w =
      (valuationSubringAtPrime L w).decompositionSubgroup K :=
  (stabilizer_valuationSubringAtPrime w).symm

end DedekindDomain

end IsDedekindDomain.HeightOneSpectrum
