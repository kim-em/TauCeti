/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.MarkedPrimeOrder
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Residue fields at exceptional primes

Let $`D` be admissible data with chain length $`m = 2^e`, where $`e` is
{name}`TauCeti.OneSidedBound.AdmissibleData.e` of $`D`, and let $`p` be an exceptional prime. Let
$`o` be the order of the label $`u(-p)` of $`-p` at the level $`22 e` (with $`e` as above) of the
tower. Every prime $`Q` of the host field above $`p` has residue field with $`p^o` elements.

The order $`o` is a multiple of $`m`, hence even
({name (full := TauCeti.OneSidedBound.AdmissibleData.IsExceptional.two_pow_dvd_orderOf_placeOfInt)}`AdmissibleData.IsExceptional.two_pow_dvd_orderOf_placeOfInt`).
For an inert prime with even signed order the norm of $`Q` is $`p^o`
({name (full := TauCeti.OneSidedBound.Parameters.absNorm_eq_pow_orderOf_placeOfInt_neg)}`Parameters.absNorm_eq_pow_orderOf_placeOfInt_neg`).
The order $`o` is also a multiple of $`o_0(p)`
({name (full := TauCeti.OneSidedBound.Parameters.o₀_dvd_orderOf_placeOfInt)}`Parameters.o₀_dvd_orderOf_placeOfInt`),
so the residue field has $`(p^o_0(p))^{o / o_0(p)}` elements. This is the cardinality that a
Frobenius cycle with prime $`p`, exponent $`o_0(p)` and $`o / o_0(p)` letters requires
({name (scope := "TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.FromLift")}`TauCeti.FrobeniusCycle.ofFrobeniusLift`).

## Main results

* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsExceptional.absNorm_eq_pow_orderOf_placeOfInt`: a
  prime of the host above an exceptional $`p` has norm $`p^o`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsExceptional.natCard_residueField`: its residue
  field has $`p^o` elements.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsExceptional.natCard_residueField_eq_pow_o₀_pow`:
  the same count written as $`(p^o_0(p))^{o / o_0(p)}`.

## References

* Adapted from the formal proof in the folder grh/src of
  {url}`https://github.com/lsernau/grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]:
  the source's lemma [New.Data.IsExceptional.card\_residueField][MarkOperator-282] in
  [New/UpperBound/Divisibility/MarkOperator.lean][MarkOperator].

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[MarkOperator]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkOperator.lean
[MarkOperator-282]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkOperator.lean#L282
-/

public section

open NumberField

namespace TauCeti.OneSidedBound

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} {D : AdmissibleData P vacuumBound x}
  {p : ℕ}

/-- Every prime {lean}`Q` of the host field above an exceptional prime {lean}`p` has absolute norm
$`p^o`, where $`o` is the order of the label $`u(-p)`. -/
theorem IsExceptional.absNorm_eq_pow_orderOf_placeOfInt (h : D.IsExceptional p)
    (Q : Ideal (𝓞 (P.hostField (22 * D.e)))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Q.absNorm = p ^ orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) := by
  have hp : p.Prime := Q.prime_of_isPrime_of_liesOver fun h0 ↦ by
    simpa [h0] using h.legendreSym_eq_neg_one
  refine P.absNorm_eq_pow_orderOf_placeOfInt_neg Q h.legendreSym_eq_neg_one ?_
  exact even_iff_two_dvd.mpr ((dvd_pow_self 2 D.e_pos.ne').trans
    (h.two_pow_dvd_orderOf_placeOfInt hp))

/-- Every prime {lean}`Q` of the host field above an exceptional prime {lean}`p` has residue field
with $`p^o` elements, where $`o` is the order of the label $`u(-p)`. -/
theorem IsExceptional.natCard_residueField (h : D.IsExceptional p)
    (Q : Ideal (𝓞 (P.hostField (22 * D.e)))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Nat.card (IsLocalRing.ResidueField (Localization.AtPrime Q)) =
      p ^ orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) := by
  have hp : p.Prime := Q.prime_of_isPrime_of_liesOver fun h0 ↦ by
    simpa [h0] using h.legendreSym_eq_neg_one
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)})
    (by simpa using hp.ne_zero) Q
  rw [← h.absNorm_eq_pow_orderOf_placeOfInt Q]
  exact (IsDedekindDomain.HeightOneSpectrum.absNorm_eq_natCard_residueField ⟨Q, ‹_›, hQ⟩).symm

/-- With $`o` the order of $`u(-p)`, the residue field at a prime of the host above an exceptional
prime {lean}`p` has $`(p^o_0(p))^{o / o_0(p)}` elements: the size required of a Frobenius cycle with
prime {lean}`p`, exponent $`o_0(p)` and $`o / o_0(p)` letters. -/
theorem IsExceptional.natCard_residueField_eq_pow_o₀_pow (h : D.IsExceptional p)
    (Q : Ideal (𝓞 (P.hostField (22 * D.e)))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Nat.card (IsLocalRing.ResidueField (Localization.AtPrime Q)) =
      (p ^ P.o₀ p) ^ (orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) / P.o₀ p) := by
  rw [h.natCard_residueField Q, ← pow_mul,
    Nat.mul_div_cancel' (P.o₀_dvd_orderOf_placeOfInt _ p)]

end AdmissibleData

end TauCeti.OneSidedBound
