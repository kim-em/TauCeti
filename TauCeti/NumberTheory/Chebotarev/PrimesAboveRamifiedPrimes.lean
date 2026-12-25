/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The primes of a number field above those ramifying in another

For an extension $`L / K` of number fields and a further number field $`E` over $`K`, this file
collects the height-one primes of $`\mathcal{O} E` whose contraction to $`\mathcal{O} K` ramifies in
$`L`. There are finitely many, so they form a {name}`Finset`.

$`E` is unrelated to $`L`: the condition constrains the prime of $`K` below, and says nothing about
how the prime behaves in $`L / E`.

## Main definitions

* {forward}`NumberField.Chebotarev.primesAboveRamifiedPrimes`: the finite set of height-one primes
  of $`\mathcal{O} E` lying above $`\operatorname{ramifiedPrimes}(K, L)`.

## Main results

* {forward}`NumberField.Chebotarev.mem_primesAboveRamifiedPrimes_iff`: the defining condition for
  membership.
* {forward}`NumberField.Chebotarev.under_mem_primesAboveRamifiedPrimes_of_not_isUnramifiedAt`: a
  prime below a ramified prime in a tower satisfies the defining condition.
* {forward}`NumberField.Chebotarev.under_mem_primesAboveRamifiedPrimes_iff_inertia_ne_bot`: in a
  Galois tower, membership of the contraction is equivalent to nontrivial inertia upstairs.

## Comparison with ramification in $`L / E`

Nothing here assumes $`E` embeds in $`L`, so in general there is no ramification in $`L / E` to
compare against: membership is a condition on the prime of $`K` below $`\mathfrak{P}`, and nothing
else.

When a compatible tower $`K \to E \to L` does exist, the two conditions are still not the same one.
Ramification indices multiply along a tower,
$`e(Q/\mathfrak{p}) = e(Q/\mathfrak{P}) \cdot e(\mathfrak{P}/\mathfrak{p})`, so a prime of $`E`
ramifying in $`L / E` always lies in this set. The inclusion can be strict, and that is why the
condition is imposed below rather than on $`L / E`.

For example, take $`K = \mathbb{Q}` and $`L = \mathbb{Q}(\sqrt[3]{2}, \zeta_3)`, so that
$`\operatorname{Gal}(L/K) \cong S_3`; let $`E = \mathbb{Q}(\sqrt[3]{2})`, the field fixed by a
transposition, and let $`p = 2`. The inertia group at a prime $`Q` of $`L` above $`2` is the cyclic
group of order three, so $`e(Q/2) = 3` while $`e(Q/\mathfrak{P}) = 1`: all of the ramification,
$`e(\mathfrak{P}/2) = 3`, happens below $`E`. So $`\mathfrak{P}` is unramified in $`L / E` and yet
lies above a prime ramifying in $`L / K` — a witness that the inclusion is strict here.

## References

Adapted from the source's lemma on the finiteness of the primes ramified below in
[CebotarevDensity/FixedFieldDensity.lean][FixedFieldDensity] of
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0,
Birkbeck--Brasca) on its development branch at commit
[8575c9df1ae0a61120ab5c964c7911414254bec7][chebotarevdensity-8575c9d], where the set appears for
$`E` the fixed field of a cyclic subgroup of $`\operatorname{Gal}(L/K)`.

[FixedFieldDensity]: https://github.com/CBirkbeck/chebotarev-density/blob/8575c9df1ae0a61120ab5c964c7911414254bec7/CebotarevDensity/FixedFieldDensity.lean
[chebotarevdensity-8575c9d]: https://github.com/CBirkbeck/chebotarev-density/tree/8575c9df1ae0a61120ab5c964c7911414254bec7
-/

public section

open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

namespace NumberField.Chebotarev

variable (K L E : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field E] [NumberField E] [Algebra K E]

/-- *The primes of {lean}`E` above those of {lean}`K` ramifying in {lean}`L`.* The height-one primes
of {lean}`𝓞 E` whose contraction to {lean}`𝓞 K` lies in {lean}`ramifiedPrimes K L`.

The condition is on the prime of {lean}`K` below. It is not ramification in $`L / E`, which need not
even be defined here; the module docstring compares the two when a tower exists. -/
noncomputable def primesAboveRamifiedPrimes : Finset (HeightOneSpectrum (𝓞 E)) :=
  (HeightOneSpectrum.primesAbove_finite (𝓞 K) (𝓞 E)
    (ramifiedPrimes K L).finite_toSet).toFinset

variable {K L E}

/-- The defining condition for membership in {name}`primesAboveRamifiedPrimes`: the prime of
{lean}`𝓞 K` below {lean}`𝔓` ramifies in {lean}`L`. -/
@[simp]
theorem mem_primesAboveRamifiedPrimes_iff (𝔓 : HeightOneSpectrum (𝓞 E)) :
    𝔓 ∈ primesAboveRamifiedPrimes K L E ↔ 𝔓.under (𝓞 K) ∈ ramifiedPrimes K L :=
  (Set.Finite.mem_toFinset _).trans (HeightOneSpectrum.mem_primesAbove_iff _ _ _ _)

/-- If {lean}`Q` ramifies over {lean}`K`, its contraction to {lean}`E` lies above a ramified prime
of {lean}`K`. -/
theorem under_mem_primesAboveRamifiedPrimes_of_not_isUnramifiedAt
    [Algebra E L] [IsScalarTower K E L] (Q : HeightOneSpectrum (𝓞 L))
    (hQ : ¬ Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal) :
    Q.under (𝓞 E) ∈ primesAboveRamifiedPrimes K L E := by
  rw [mem_primesAboveRamifiedPrimes_iff, HeightOneSpectrum.under_under,
    mem_ramifiedPrimes_iff]
  intro hur
  exact hQ (hur Q.asIdeal)

/-- In a Galois extension, the contraction of {lean}`Q` to an intermediate number field lies above a
ramified prime of {lean}`K` exactly when the inertia group at {lean}`Q` over {lean}`K` is
nontrivial. -/
theorem under_mem_primesAboveRamifiedPrimes_iff_inertia_ne_bot
    [IsGalois K L] [Algebra E L] [IsScalarTower K E L]
    (Q : HeightOneSpectrum (𝓞 L)) :
    Q.under (𝓞 E) ∈ primesAboveRamifiedPrimes K L E ↔
      Q.asIdeal.inertia (L ≃ₐ[K] L) ≠ ⊥ := by
  rw [mem_primesAboveRamifiedPrimes_iff, HeightOneSpectrum.under_under]
  have h := (under_notMem_ramifiedPrimes_iff_isUnramifiedAt (K := K) (L := L) Q).trans
    (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := K) Q.asIdeal)
  simpa only [not_not] using not_congr h

end NumberField.Chebotarev
