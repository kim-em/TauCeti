/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.Order
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
import scripts.DocRoles

set_option doc.verso true

/-!
# Exceptional primes

Let $`D` be admissible data with chain length $`m = 2^e`, where $`e` is the exponent field of $`D`,
and let $`p` be a prime. For $`1 < p` the number $`\mathfrak{r}(p)` is the least $`r` with
$`m \le p^r`, and $`o_0(p)` is the order of $`-p` in $`(\mathbb{Z}/q_0)^x`, which is also the order
of the base class of the cyclotomic label $`u(-p)` at every level of the tower. The prime $`p` is
_exceptional_ if it is inert in the quadratic base, is not $`\pm1` modulo $`m`, and $`o_0(p)` is odd
and at most $`\mathfrak{r}(p)`.

For an exceptional prime, the chain length divides the order of $`(-p)^o_0(p)` modulo $`q_1`.
This is the cycle-length divisibility that controls the Frobenius orbits through the primes
above $`p` in the marked-prime estimates (the Marked files of OneSidedBound).

## Main definitions

* {forward}`TauCeti.OneSidedBound.AdmissibleData.ceilLogLifts`:
  $`\mathfrak{r}(p) = \lceil\log_p m\rceil`.
* {forward}`TauCeti.OneSidedBound.Parameters.o₀`: the order of $`-p` modulo $`q_0`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsExceptional`: the exceptional primes.

## Main results

* {forward}`TauCeti.OneSidedBound.AdmissibleData.ceilLogLifts_le_iff`: for $`1 < p`,
  $`\mathfrak{r}(p) \le r \leftrightarrow m \le p^r`.
* {forward}`TauCeti.OneSidedBound.Parameters.o₀_eq_orderOf_unitsMap_placeOfInt`: $`o_0(p)` is the
  order of the base class of the label of $`-p` at any level $`s` of the tower.
* {forward}`TauCeti.OneSidedBound.Parameters.o₀_dvd_orderOf_placeOfInt`: $`o_0(p)` divides the order
  of the label $`u(-p)` at every level.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsExceptional.two_pow_dvd_orderOf_neg_pow_o₀`: at
  an exceptional prime, $`m = 2^e` divides the order of $`(-p)^o_0(p)` modulo $`q_1`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsExceptional.two_pow_dvd_orderOf_placeOfInt`: at
  an exceptional prime, $`m = 2^e` divides the order of $`u(-p)` at level $`22 \cdot e`, with $`e`
  the exponent of $`D`.

## References

* The definitions follow the formal proof in the folder
  [grh/src](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src)
  of {url}`https://github.com/lsernau/grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC) at
  commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]: the source's ceilLogLifts
  (here {forward}`TauCeti.OneSidedBound.AdmissibleData.ceilLogLifts`), the source's o₀ (here
  {forward}`TauCeti.OneSidedBound.Parameters.o₀`) and the source's IsExceptional (here
  {forward}`TauCeti.OneSidedBound.AdmissibleData.IsExceptional`) in
  [New/UpperBound/Size/ShortColumns.lean][ShortColumns]. The order-divisibility step follows the
  source's lemma that $`m` divides the order (here
  {forward}`TauCeti.OneSidedBound.AdmissibleData.IsExceptional.two_pow_dvd_orderOf_neg_pow_o₀`) in
  [New/UpperBound/Divisibility/MarkedPrimes.lean][MarkedPrimes].

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ShortColumns]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
[MarkedPrimes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean
-/

public noncomputable section

namespace TauCeti.OneSidedBound

namespace Parameters

variable (P : Parameters)

/-- The number $`o_0(p)`: the order of $`-p` in $`(\mathbb{Z}/q_0)^x`, with the identity for
{lean}`p` not prime to {name}`q₀`. -/
def o₀ (p : ℕ) : ℕ := orderOf (Units.unitOrOne ((-p : ℤ) : ZMod P.q₀))

/-- Unfold $`o_0(p)`. -/
theorem o₀_def (p : ℕ) : P.o₀ p = orderOf (Units.unitOrOne ((-p : ℤ) : ZMod P.q₀)) := (rfl)

/-- At any level {lean}`s`, $`o_0(p)` is the order of the reduction modulo {name}`q₀` of the label
of $`-p`. -/
theorem o₀_eq_orderOf_unitsMap_placeOfInt (s p : ℕ) :
    P.o₀ p = orderOf (ZMod.unitsMap (P.q₀_dvd_q₁ s) (P.placeOfInt s (-(p : ℤ)))) := by
  rw [o₀_def, P.unitsMap_placeOfInt]

/-- The order $`o_0(p)` divides the order of the label $`u(-p)` at any level {lean}`s`: it is the
order of the reduction of that label modulo {name}`q₀`. -/
theorem o₀_dvd_orderOf_placeOfInt (s p : ℕ) :
    P.o₀ p ∣ orderOf (P.placeOfInt s (-(p : ℤ))) := by
  rw [P.o₀_eq_orderOf_unitsMap_placeOfInt s]
  exact orderOf_map_dvd _ _

end Parameters

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The number $`\mathfrak{r}(p)`: for $`1 < p`, the least $`r` with $`2^{D.e} \le p^r`. It is $`0`
for $`p \le 1`. -/
def ceilLogLifts (p : ℕ) : ℕ := Nat.clog p (2 ^ D.e)

/-- $`\mathfrak{r}(p)` is the ceiling logarithm of the chain length to base {lean}`p`. -/
theorem ceilLogLifts_def (p : ℕ) : D.ceilLogLifts p = Nat.clog p (2 ^ D.e) := (rfl)

/-- For $`1 < p`, $`\mathfrak{r}(p) \le r` exactly when the chain length is at most $`p^r`. -/
theorem ceilLogLifts_le_iff {p r : ℕ} (hp : 1 < p) :
    D.ceilLogLifts p ≤ r ↔ 2 ^ D.e ≤ p ^ r :=
  Nat.clog_le_iff_le_pow hp

/-- {lean}`p` is _exceptional_: inert in the quadratic base, neither $`1` nor $`-1` modulo the chain
length {lean}`2 ^ D.e`, and $`o_0(p)` is odd and at most $`\mathfrak{r}(p)`. -/
structure IsExceptional (p : ℕ) : Prop where
  /-- {lean}`p` is inert in the quadratic base. -/
  legendreSym_eq_neg_one : legendreSym P.d p = -1
  /-- {lean}`p` is not $`1` modulo the chain length. -/
  not_dvd_sub_one : ¬ 2 ^ D.e ∣ p - 1
  /-- {lean}`p` is not $`-1` modulo the chain length. -/
  not_dvd_add_one : ¬ 2 ^ D.e ∣ p + 1
  /-- The order $`o_0(p)` is odd. -/
  odd_o₀ : Odd (P.o₀ p)
  /-- The order $`o_0(p)` is at most $`\mathfrak{r}(p)`. -/
  o₀_le_ceilLogLifts : P.o₀ p ≤ D.ceilLogLifts p

/-- An exceptional prime does not split in the quadratic base. -/
theorem IsExceptional.legendreSym_ne_one {D : AdmissibleData P vacuumBound x} {p : ℕ}
    (h : D.IsExceptional p) : legendreSym P.d p ≠ 1 := by
  rw [h.legendreSym_eq_neg_one]
  decide

/-- At an exceptional prime the chain length {lean}`2 ^ D.e` divides the order of $`(-p)^o_0(p)`
modulo $`q_1` at level {lean}`22 * D.e`: {lean}`p` is not $`\pm1` modulo {lean}`2 ^ D.e` and
$`o_0(p)` is odd. -/
theorem IsExceptional.two_pow_dvd_orderOf_neg_pow_o₀ {D : AdmissibleData P vacuumBound x}
    {p : ℕ} (h : D.IsExceptional p) :
    2 ^ D.e ∣ orderOf ((-(p : ZMod (P.q₁ (22 * D.e)))) ^ P.o₀ p) :=
  P.two_pow_dvd_orderOf_neg_natCast_pow_q₁ h.not_dvd_sub_one h.not_dvd_add_one h.odd_o₀

/-- At an exceptional prime {lean}`p`, the chain length {lean}`2 ^ D.e` divides the order of the
label $`u(-p)` at level {lean}`22 * D.e`. -/
theorem IsExceptional.two_pow_dvd_orderOf_placeOfInt {D : AdmissibleData P vacuumBound x}
    {p : ℕ} (h : D.IsExceptional p) (hp : p.Prime) :
    2 ^ D.e ∣ orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) := by
  rw [← orderOf_units, P.val_placeOfInt_of_isUnit _ (by
    simpa using (P.isUnit_natCast_of_legendreSym_ne_one hp h.legendreSym_ne_one).neg)]
  push_cast
  exact h.two_pow_dvd_orderOf_neg_pow_o₀.trans (orderOf_pow_dvd _)

end AdmissibleData

end TauCeti.OneSidedBound
