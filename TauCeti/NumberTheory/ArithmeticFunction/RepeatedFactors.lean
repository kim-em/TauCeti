/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting
import TauCeti.Data.Nat.Factorization.FilterPowDvd
import scripts.DocRoles

set_option doc.verso true

/-!
# Repeated prime factors: the difference $`\Omega n - \omega n`

Let $`\omega n` be the number of distinct prime factors of $`n`
({name}`ArithmeticFunction.cardDistinctFactors`) and $`\Omega n` the number of prime factors of $`n`
counted with multiplicity ({name}`ArithmeticFunction.cardFactors`). The difference
$`\Omega n - \omega n`, with casts before the subtraction, counts the repeated prime factors of
$`n`. Each prime factor $`p` of $`n` contributes its exponent minus one, so
$`\Omega n - \omega n = \sum_{p \mid n} (v_p(n) - 1)`. This holds for every $`n`, also for $`n = 0`
and $`n = 1`, where both sides are $`0`. In particular $`\omega n \le \Omega n`. With natural
subtraction the same sum gives $`a^{\Omega n - \omega n} = \prod_{p \in P} a^{v_p(n) - 1}` in every
commutative monoid, for every finite set $`P` containing the prime factors of $`n`.

For $`0 < n \le N` the difference has a finite expansion as a sum of divisibility indicators of
prime powers:
$`\Omega n - \omega n = \sum_{p \le N,\ p \text{ prime}} \sum_{2 \le j \le N} 1_{p^j \mid n}`. The
cutoff $`N` is a crude bound for the exponents and avoids a logarithm.

## Main statements

* {forward}`ArithmeticFunction.cardDistinctFactors_le_cardFactors`: $`\omega n \le \Omega n`.
* {forward}`ArithmeticFunction.natCast_cardFactors_sub_natCast_cardDistinctFactors_nonneg`:
  $`0 \le \Omega n - \omega n` in an ordered additive group with one.
* {forward}`ArithmeticFunction.natCast_cardFactors_sub_natCast_cardDistinctFactors_eq_sum_primeFactors`:
  $`\Omega n - \omega n = \sum_{p \in \operatorname{primeFactors}(n)} (v_p(n) - 1)`.
* {forward}`ArithmeticFunction.cardFactors_sub_cardDistinctFactors_eq_sum_primeFactors`: the same
  identity with natural subtraction.
* {forward}`ArithmeticFunction.pow_cardFactors_sub_cardDistinctFactors_eq_prod`:
  $`a^{\Omega n - \omega n} = \prod_{p \in P} a^{v_p(n) - 1}` when $`P` contains the prime factors
  of $`n`.
* {forward}`ArithmeticFunction.natCast_cardFactors_sub_natCast_cardDistinctFactors_eq_sum_primesLE`:
  $`\Omega n - \omega n = \sum_{p \le N,\ p \text{ prime}} \sum_{2 \le j \le N} 1_{p^j \mid n}` for
  $`0 < n \le N`.

## References

* T. Tao, _254A, Notes 1: Elementary multiplicative number theory_, web exposition,
  23 November 2014, Section 4.
-/

public section

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace ArithmeticFunction

/-- The number of distinct prime factors is at most the number of prime factors counted with
multiplicity: {lean}`ω n ≤ Ω n`. -/
theorem cardDistinctFactors_le_cardFactors (n : ℕ) : ω n ≤ Ω n := by
  rw [cardDistinctFactors_eq_card_primeFactors, cardFactors_apply, ← Nat.toFinset_factors]
  exact List.toFinset_card_le _

/-- The difference {lean}`Ω n - ω n` is nonnegative in an ordered additive group with one. -/
theorem natCast_cardFactors_sub_natCast_cardDistinctFactors_nonneg {R : Type*}
    [AddCommGroupWithOne R] [PartialOrder R] [IsOrderedAddMonoid R] [ZeroLEOneClass R] (n : ℕ) :
    0 ≤ (Ω n : R) - ω n :=
  sub_nonneg.2 (Nat.mono_cast (cardDistinctFactors_le_cardFactors n))

/-- The difference {lean}`Ω n - ω n` is the sum over the prime factors $`p` of {lean}`n` of the
exponent of $`p` minus one. The casts come before the subtraction. -/
theorem natCast_cardFactors_sub_natCast_cardDistinctFactors_eq_sum_primeFactors {R : Type*}
    [AddCommGroupWithOne R] (n : ℕ) :
    (Ω n : R) - ω n = ∑ p ∈ n.primeFactors, ((n.factorization p : R) - 1) := by
  rw [cardFactors_eq_sum_factorization, cardDistinctFactors_eq_card_primeFactors, Finsupp.sum,
    Nat.support_factorization, Nat.cast_sum, sum_sub_distrib, sum_const, nsmul_one]

/-- The difference {lean}`Ω n - ω n`, with natural subtraction, is the sum over the prime factors
$`p` of {lean}`n` of the exponent of $`p` minus one. -/
theorem cardFactors_sub_cardDistinctFactors_eq_sum_primeFactors (n : ℕ) :
    Ω n - ω n = ∑ p ∈ n.primeFactors, (n.factorization p - 1) := by
  rw [cardFactors_eq_sum_factorization, cardDistinctFactors_eq_card_primeFactors, Finsupp.sum,
    Nat.support_factorization, card_eq_sum_ones, sum_tsub_distrib]
  intro p hp
  rw [← Nat.support_factorization] at hp
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)

/-- If every prime factor of {lean}`n` lies in the finite set {lean}`P`, then
{lean}`a ^ (Ω n - ω n)` (natural subtraction) is the product over $`p \in P` of
$`a^{\operatorname{factorization}(n)(p) - 1}`. -/
theorem pow_cardFactors_sub_cardDistinctFactors_eq_prod {M : Type*} [CommMonoid M] {n : ℕ}
    {P : Finset ℕ} (h : n.primeFactors ⊆ P) (a : M) :
    a ^ (Ω n - ω n) = ∏ p ∈ P, a ^ (n.factorization p - 1) := by
  rw [cardFactors_sub_cardDistinctFactors_eq_sum_primeFactors, ← prod_pow_eq_pow_sum]
  refine prod_subset h fun p _ hp => ?_
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
  rw [hp, Nat.zero_sub, pow_zero]

/-- For $`0 < n \le N`, the difference {lean}`Ω n - ω n` is the number of pairs of a prime
$`p \le N` and an exponent $`2 \le j \le N` with $`p^j \mid n`. -/
theorem natCast_cardFactors_sub_natCast_cardDistinctFactors_eq_sum_primesLE {R : Type*}
    [AddCommGroupWithOne R] {n N : ℕ} (hn : n ≠ 0) (hnN : n ≤ N) :
    (Ω n : R) - ω n = ∑ p ∈ N.primesLE, ∑ j ∈ Icc 2 N, if p ^ j ∣ n then (1 : R) else 0 := by
  have hv (p : ℕ) : n.factorization p ≤ N := (Nat.factorization_lt p hn).le.trans hnN
  calc (Ω n : R) - ω n = ∑ p ∈ n.primeFactors, ((n.factorization p - 1 : ℕ) : R) := by
        rw [natCast_cardFactors_sub_natCast_cardDistinctFactors_eq_sum_primeFactors]
        refine sum_congr rfl fun p hp => ?_
        rw [Nat.cast_pred ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
          (Nat.dvd_of_mem_primeFactors hp))]
    _ = ∑ p ∈ N.primesLE, ((n.factorization p - 1 : ℕ) : R) := by
        refine sum_subset (fun p hp => Nat.mem_primesLE.2 ⟨(Nat.le_of_mem_primeFactors hp).trans
          hnN, Nat.prime_of_mem_primeFactors hp⟩) fun p _ hp => ?_
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
        rw [hp, Nat.zero_sub, Nat.cast_zero]
    _ = _ := sum_congr rfl fun p hp =>
        (Nat.sum_Icc_two_ite_pow_dvd (Nat.prime_of_mem_primesLE hp) hn (hv p)).symm

end ArithmeticFunction
