/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.InducedPrime
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SmallNonsplitPrimes
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace

import TauCeti.Data.Finset.Image
import scripts.DocRoles

set_option doc.verso true

/-!
# Marked sets of induced primes

Let $`D` be admissible data and $`p` a prime. Fix a $`p`-adic embedding $`\iota` of $`\mathbb{C}`.
Every cyclotomic label $`\sigma` induces a prime $`w_{\sigma}` of the host above $`p`
({name}`TauCeti.OneSidedBound.Parameters.hostPadicPrime`). A finite set $`\Lambda` of primes of the
host is _marked_ if $`p` is exceptional ({name}`TauCeti.OneSidedBound.AdmissibleData.IsExceptional`)
and lies in $`\operatorname{smallNonsplitPrimes}(d, x_1)` (with $`d` from $`P` and $`x_1` from
$`D`), $`\Lambda` meets no conjugate of its members, and every member of $`\Lambda` is induced by an
a-place; it is a _full mark_ if moreover it contains $`w_{\tau}` or its conjugate for every a-place
$`\tau`.

A marked set selects, among the primes above $`p` induced by the a-places, one prime from each
conjugate pair. The scaled Hecke operators of the marked-prime estimates are indexed by the members
of $`\Lambda`, so their number is at most the number of a-places. A full mark selects a prime from
every such pair, so the induced primes number at most twice the members of $`\Lambda`.

## Main definitions

* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsMarked`,
  {forward}`TauCeti.OneSidedBound.AdmissibleData.IsFullMark`: marked sets and full marks.

## Main results

* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsMarked.subset_image`: a marked set lies in the
  set of primes induced by the a-places.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsMarked.conjPlace_ne`: the members of a marked set
  are split.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsMarked.card_le`: a marked set has at most
  $`\operatorname{towerDeg}(22 e)` (with $`e` the exponent of $`D`) members.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsFullMark.image_subset`: the primes induced by the
  a-places lie in $`\Lambda \cup \operatorname{conj}(\Lambda)` for a full mark $`\Lambda`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsFullMark.card_image_hostPadicPrime_le`: the
  primes induced by the a-places number at most twice the members of a full mark.

## References

* The definitions follow the formal proof in the folder
  [grh/src](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src)
  of {url}`https://github.com/lsernau/grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC) at
  commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]:
  [New.Data.IsMarked][MarkedPrimes-57], [New.Data.IsFullMark][MarkedPrimes-69] and
  [New.Data.IsMarked.card\_le][MarkedPrimes-314] in
  [New/UpperBound/Divisibility/MarkedPrimes.lean][MarkedPrimes]. The induced prime
  [New.Data.inducedPlace][MarkedPrimes-53] is
  {name}`TauCeti.OneSidedBound.Parameters.hostPadicPrime` at level $`22 e` (with $`e` the exponent
  of $`D`).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[MarkedPrimes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean
[MarkedPrimes-53]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean#L53
[MarkedPrimes-57]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean#L57
[MarkedPrimes-69]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean#L69
[MarkedPrimes-314]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean#L314
-/

public noncomputable section

open IsDedekindDomain
open scoped NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable {F : Type*} [NormedDivisionRing F]

/-- A finite set {lean}`Λ` of primes of the host is _marked_ at {lean}`p` and {lean}`ι` if {lean}`p`
is exceptional and small nonsplit, no conjugate of a member of {lean}`Λ` lies in {lean}`Λ`, and
every member of {lean}`Λ` is the prime induced at {lean}`ι` by an a-place. -/
structure IsMarked (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) : Prop where
  /-- {lean}`p` is exceptional. -/
  isExceptional : D.IsExceptional p
  /-- {lean}`p` is small nonsplit: below {lean}`D.x₁` and not split in the quadratic base. -/
  mem_smallNonsplitPrimes : (⟨p, Fact.out⟩ : Nat.Primes) ∈ smallNonsplitPrimes P.d D.x₁
  /-- {lean}`Λ` is disjoint from its set of conjugates. -/
  conjPlace_notMem : ∀ l ∈ Λ, l.conjPlace ∉ Λ
  /-- Every member of {lean}`Λ` is induced by an a-place. -/
  exists_mem_aPlaces : ∀ l ∈ Λ, ∃ τ ∈ D.aPlaces, P.hostPadicPrime (22 * D.e) p ι τ = l

/-- A marked set lies in the set of primes induced by the a-places. -/
theorem IsMarked.subset_image {D : AdmissibleData P vacuumBound x} {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    [DecidableEq (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))] (h : D.IsMarked p ι Λ) :
    Λ ⊆ D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι) := fun l hl ↦
  Finset.mem_image.mpr (h.exists_mem_aPlaces l hl)

/-- The members of a marked set are split: no member is its own conjugate. -/
theorem IsMarked.conjPlace_ne {D : AdmissibleData P vacuumBound x} {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))} (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))} (hl : l ∈ Λ) : l.conjPlace ≠ l :=
  fun h' ↦ h.conjPlace_notMem l hl (by rwa [h'])

/-- A marked set has at most as many members as there are a-places, since every member is
induced by one. -/
theorem IsMarked.card_le_card_aPlaces {D : AdmissibleData P vacuumBound x} {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    (h : D.IsMarked p ι Λ) : Λ.card ≤ D.aPlaces.card :=
  Finset.card_le_card_of_surjOn (P.hostPadicPrime (22 * D.e) p ι) h.exists_mem_aPlaces

/-- A marked set has at most {lean}`towerDeg (22 * D.e)` members, the number of a-places. -/
theorem IsMarked.card_le {D : AdmissibleData P vacuumBound x} {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    (h : D.IsMarked p ι Λ) : Λ.card ≤ towerDeg (22 * D.e) :=
  D.card_aPlaces ▸ h.card_le_card_aPlaces

/-- A _full mark_: a marked set containing, for every a-place $`\tau`, the prime $`w_{\tau}` induced
by $`\tau` or its conjugate. -/
structure IsFullMark (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) : Prop extends D.IsMarked p ι Λ where
  /-- Every a-place induces a member of {lean}`Λ` or the conjugate of a member of {lean}`Λ`. -/
  mem_or_conjPlace_mem : ∀ τ ∈ D.aPlaces, P.hostPadicPrime (22 * D.e) p ι τ ∈ Λ ∨
    (P.hostPadicPrime (22 * D.e) p ι τ).conjPlace ∈ Λ

/-- Every induced prime of an a-place is in a full mark {lean}`Λ` or the conjugate of a member. -/
theorem IsFullMark.forall_mem_image {D : AdmissibleData P vacuumBound x} {p : ℕ}
    [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    [DecidableEq (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))] (h : D.IsFullMark p ι Λ) :
    ∀ w ∈ D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι), w ∈ Λ ∨ w.conjPlace ∈ Λ :=
  Finset.forall_mem_image.mpr h.mem_or_conjPlace_mem

/-- The primes induced by the a-places lie in $`\Lambda \cup \operatorname{conj}(\Lambda)` for a
full mark {lean}`Λ`. -/
theorem IsFullMark.image_subset {D : AdmissibleData P vacuumBound x} {p : ℕ}
    [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    [DecidableEq (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))] (h : D.IsFullMark p ι Λ) :
    D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι) ⊆
      Λ ∪ Λ.image HeightOneSpectrum.conjPlace :=
  Finset.subset_union_image_of_forall_mem_or_mem HeightOneSpectrum.conjPlace_conjPlace
    h.forall_mem_image

/-- The primes induced by the a-places number at most twice the members of a full mark: each
lies in {lean}`Λ` or is the conjugate of a member of {lean}`Λ`. -/
theorem IsFullMark.card_image_hostPadicPrime_le {D : AdmissibleData P vacuumBound x} {p : ℕ}
    [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    [DecidableEq (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))] (h : D.IsFullMark p ι Λ) :
    (D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι)).card ≤ 2 * Λ.card :=
  Finset.card_le_two_mul_card_of_forall_mem_or_mem HeightOneSpectrum.conjPlace_conjPlace
    h.forall_mem_image

end TauCeti.OneSidedBound.AdmissibleData
