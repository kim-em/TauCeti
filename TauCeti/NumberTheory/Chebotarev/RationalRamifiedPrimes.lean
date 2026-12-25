/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import scripts.DocRoles

set_option doc.verso true

/-!
# Ramified primes of a number field over $`\mathbb{Q}`, as places and as rational primes

A number field $`L` has two descriptions of the primes of $`\mathbb{Q}` that ramify in it. The
Chebotarev API records them as height-one primes of $`\mathcal{O} \mathbb{Q}`,
{name}`NumberField.Chebotarev.ramifiedPrimes` of $`L` over $`\mathbb{Q}`, with unramifiedness
over the base ring $`\mathcal{O} \mathbb{Q}`. The quadratic and multiquadratic API records them
as natural numbers,
{name}`NumberField.ramifiedPrimes` of $`L`, with unramifiedness over $`\mathbb{Z}`. The two agree
under the bijection $`v \mapsto N(v)` between the places of $`\mathbb{Q}` and the rational primes,
because $`\mathbb{Z} \to \mathcal{O} \mathbb{Q}` is an isomorphism, so unramifiedness over
$`\mathbb{Z}` and over $`\mathcal{O} \mathbb{Q}` coincide
({name}`Ideal.isUnramifiedAt_ringOfIntegers_rat_iff`).

## Main results

* {forward}`NumberField.Chebotarev.mem_ramifiedPrimes_rat_iff`: a place $`v` of $`\mathbb{Q}`
  ramifies in $`L` exactly when its rational prime $`N(v)` does.
-/

public section

open IsDedekindDomain
open scoped NumberField

variable {L : Type*} [Field L] [NumberField L]

namespace NumberField.Chebotarev

/-- *Ramified places of $`\mathbb{Q}` and ramified rational primes.* A place {lean}`v` of
$`\mathbb{Q}` ramifies in {lean}`L` exactly when the rational prime $`N(v)` below it does. -/
theorem mem_ramifiedPrimes_rat_iff (v : HeightOneSpectrum (𝓞 ℚ)) :
    v ∈ ramifiedPrimes ℚ L ↔ Ideal.absNorm v.asIdeal ∈ NumberField.ramifiedPrimes L := by
  rw [← not_iff_not, notMem_ramifiedPrimes_iff_isUnramifiedIn, NumberField.mem_ramifiedPrimes_iff,
    not_and, not_not, imp_iff_right (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v)]
  refine ⟨fun h P hP hPv ↦ ?_, fun h P hP hPv ↦ ?_⟩
  · have := Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm v P
    exact (Ideal.isUnramifiedAt_ringOfIntegers_rat_iff P).1 (h P hP this)
  · have := Rat.HeightOneSpectrum.liesOver_span_absNorm v P
    exact (Ideal.isUnramifiedAt_ringOfIntegers_rat_iff P).2 (h P hP this)

end NumberField.Chebotarev
