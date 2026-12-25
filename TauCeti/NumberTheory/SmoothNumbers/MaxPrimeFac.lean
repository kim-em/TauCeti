/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.SmoothNumbers
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth numbers and the largest prime factor

An integer $`n > 1` is $`k`-smooth in Mathlib's sense (all prime factors less than $`k`) exactly
when its largest prime factor is less than $`k`. For a prime $`p`, an integer $`n` has largest prime
factor $`p` exactly when $`p \mid n` and $`n / p` has all its prime factors at most $`p`; so
multiplication by $`p` is a bijection from the positive integers up to $`N / p` with all prime
factors at most $`p` onto the integers in $`[1, N]` with largest prime factor $`p`.

Sorting the integers in $`[1, N]` that are not $`(k + 1)`-smooth by their largest prime factor
$`p > k` gives the identity

  $`\#\{n \le N : n \text{ is } (k + 1)\text{-smooth}\} + \sum_{k < p \le N} \#\{m \le N / p : m \text{ is } (p + 1)\text{-smooth}\} = N`,

the sum being over primes. For real cutoffs this is the recursion
$`\Psi(x, y) + \sum_{y < p \le x} \Psi(x / p, p) = \lfloor x\rfloor_+` for the smooth-number
counting function, where $`\lfloor x\rfloor_+` is the natural floor (zero for negative $`x`), which
underlies the delay differential equation of the Dickman function (Hildebrand and Tenenbaum, p.
414).

## Main definitions

* {forward}`Nat.Prime.smoothNumbersUpToEquiv`: for a prime $`p`, multiplication by $`p` as an
  equivalence from {forward_lean}`Nat.smoothNumbersUpTo (N / p) (p + 1)` onto the integers in
  $`[1, N]` with largest prime factor $`p`.

## Main results

* {forward}`Nat.mem_smoothNumbers_iff_maxPrimeFac_lt`: for $`n > 1`, $`n` is $`k`-smooth exactly
  when $`\operatorname{maxPrimeFac}(n) < k`.
* {forward}`Nat.Prime.maxPrimeFac_eq_iff`: for a prime $`p`,
  {forward_lean}`n.maxPrimeFac = p ↔ p ∣ n ∧ n / p ∈ Nat.smoothNumbers (p + 1)`.
* {forward}`Nat.Prime.card_filter_Icc_maxPrimeFac_eq`: for a prime $`p`, the number of integers in
  $`[1, N]` with largest prime factor $`p` equals the number of positive integers up to $`N / p`
  with all prime factors at most $`p`.
* {forward}`Nat.mem_roughNumbersUpTo_iff_maxPrimeFac`: {forward_lean}`n ∈ Nat.roughNumbersUpTo N k`
  exactly when $`1 < n \le N` and $`k \le \operatorname{maxPrimeFac}(n)`.
* {forward}`Nat.smoothNumbersUpTo_card_add_sum`: the counting identity above.

## References

* A. Hildebrand, G. Tenenbaum, _Integers without large prime factors_, J. Théor. Nombres
  Bordeaux 5 (1993), 411–484, p. 414, for the role of the recursion in the fixed-$`u` limit of
  $`\Psi(x, x^{1 / u}) / x` and the delay equation of the Dickman function. The proofs here are
  not taken from it.
-/

public section

open Finset

/-- An integer $`n > 1` has all its prime factors less than {lean}`k` exactly when its largest prime
factor is less than {lean}`k`. -/
@[simp]
theorem Nat.mem_smoothNumbers_iff_maxPrimeFac_lt {n k : ℕ} (hn : 1 < n) :
    n ∈ Nat.smoothNumbers k ↔ n.maxPrimeFac < k := by
  rw [Nat.mem_smoothNumbers', (Nat.isGreatest_maxPrimeFac hn).lt_iff]
  simp only [Set.mem_ofPred_eq, and_imp]

/-- For a prime {lean}`p`, the largest prime factor of {lean}`n` is {lean}`p` exactly when {lean}`p`
divides {lean}`n` and all prime factors of $`n / p` are at most {lean}`p`. -/
theorem Nat.Prime.maxPrimeFac_eq_iff {p : ℕ} (hp : p.Prime) {n : ℕ} :
    n.maxPrimeFac = p ↔ p ∣ n ∧ n / p ∈ Nat.smoothNumbers (p + 1) := by
  constructor
  · intro h
    have hn : 1 < n := Nat.one_lt_maxPrimeFac_iff.1 (by rw [h]; exact hp.one_lt)
    have hdvd : p ∣ n := by
      rw [← h]
      exact Nat.maxPrimeFac_dvd
    have hsmooth : n ∈ Nat.smoothNumbers (p + 1) :=
      (Nat.mem_smoothNumbers_iff_maxPrimeFac_lt hn).2 (by omega)
    exact ⟨hdvd, Nat.mem_smoothNumbers_of_dvd hsmooth (Nat.div_dvd_of_dvd hdvd)⟩
  · rintro ⟨⟨m, rfl⟩, hm⟩
    rw [Nat.mul_div_cancel_left m hp.pos] at hm
    have hmax : m.maxPrimeFac ≤ p := by
      rcases Nat.lt_or_ge 1 m with h1 | h1
      · exact Nat.lt_add_one_iff.1 ((Nat.mem_smoothNumbers_iff_maxPrimeFac_lt h1).1 hm)
      · obtain rfl : m = 1 := by
          have := Nat.ne_zero_of_mem_smoothNumbers hm
          omega
        simpa using hp.one_le
    rw [Nat.maxPrimeFac_mul hp.ne_zero (Nat.ne_zero_of_mem_smoothNumbers hm),
      hp.maxPrimeFac_eq_self, max_eq_left hmax]

/-- For a prime {lean}`p`, an integer {lean}`n` lies in $`[1, N]` and has largest prime factor
{lean}`p` exactly when {lean}`p` divides {lean}`n` and $`n / p` is an integer up to $`N / p` with
all prime factors at most {lean}`p`. -/
theorem Nat.Prime.mem_filter_Icc_maxPrimeFac_eq_iff {p : ℕ} (hp : p.Prime) {N n : ℕ} :
    n ∈ (Icc 1 N).filter (fun n ↦ n.maxPrimeFac = p) ↔
      p ∣ n ∧ n / p ∈ Nat.smoothNumbersUpTo (N / p) (p + 1) := by
  rw [mem_filter, mem_Icc, hp.maxPrimeFac_eq_iff, Nat.mem_smoothNumbersUpTo]
  constructor
  · rintro ⟨⟨-, hnN⟩, hdvd, hs⟩
    exact ⟨hdvd, Nat.div_le_div_right hnN, hs⟩
  · rintro ⟨hdvd, hmN, hs⟩
    have hmul : n / p * p = n := Nat.div_mul_cancel hdvd
    have hpos : 0 < n / p := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hs)
    exact ⟨⟨(Nat.mul_pos hpos hp.pos).trans_eq hmul,
      hmul.symm.trans_le ((Nat.le_div_iff_mul_le hp.pos).1 hmN)⟩, hdvd, hs⟩

/-- For a prime {lean}`p`, multiplication by {lean}`p` as an equivalence from the positive integers
up to $`N / p` with all prime factors at most {lean}`p` onto the integers in $`[1, N]` whose largest
prime factor is {lean}`p`. Its inverse is division by {lean}`p`. -/
def Nat.Prime.smoothNumbersUpToEquiv {p : ℕ} (hp : p.Prime) (N : ℕ) :
    Nat.smoothNumbersUpTo (N / p) (p + 1) ≃ (Icc 1 N).filter (fun n ↦ n.maxPrimeFac = p) where
  toFun m := ⟨p * m, hp.mem_filter_Icc_maxPrimeFac_eq_iff.2 ⟨dvd_mul_right p m, by
    rw [Nat.mul_div_cancel_left _ hp.pos]
    exact m.property⟩⟩
  invFun n := ⟨n / p, (hp.mem_filter_Icc_maxPrimeFac_eq_iff.1 n.property).2⟩
  left_inv m := Subtype.ext (Nat.mul_div_cancel_left _ hp.pos)
  right_inv n := Subtype.ext
    (Nat.mul_div_cancel' (hp.mem_filter_Icc_maxPrimeFac_eq_iff.1 n.property).1)

/-- {name}`Nat.Prime.smoothNumbersUpToEquiv` is multiplication by {lean}`p`. -/
@[simp]
theorem Nat.Prime.coe_smoothNumbersUpToEquiv_apply {p : ℕ} (hp : p.Prime) (N : ℕ)
    (m : Nat.smoothNumbersUpTo (N / p) (p + 1)) :
    (hp.smoothNumbersUpToEquiv N m : ℕ) = p * m :=
  (rfl)

/-- The inverse of {name}`Nat.Prime.smoothNumbersUpToEquiv` is division by {lean}`p`. -/
@[simp]
theorem Nat.Prime.coe_smoothNumbersUpToEquiv_symm_apply {p : ℕ} (hp : p.Prime) (N : ℕ)
    (n : (Icc 1 N).filter (fun n ↦ n.maxPrimeFac = p)) :
    ((hp.smoothNumbersUpToEquiv N).symm n : ℕ) = n / p :=
  (rfl)

/-- For a prime {lean}`p`, the number of integers in $`[1, N]` whose largest prime factor is
{lean}`p` equals the number of positive integers up to $`N / p` with all prime factors at most
{lean}`p`. The underlying correspondence, multiplication by {lean}`p`, is
{name}`Nat.Prime.smoothNumbersUpToEquiv`. -/
theorem Nat.Prime.card_filter_Icc_maxPrimeFac_eq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    #{n ∈ Icc 1 N | n.maxPrimeFac = p} = #(Nat.smoothNumbersUpTo (N / p) (p + 1)) :=
  (card_eq_of_equiv (hp.smoothNumbersUpToEquiv N)).symm

/-- An integer lies in {lean}`Nat.roughNumbersUpTo N k`, the integers in $`[1, N]` with a prime
factor at least {lean}`k`, exactly when it is greater than $`1`, at most {lean}`N`, and its largest
prime factor is at least {lean}`k`. -/
@[simp]
theorem Nat.mem_roughNumbersUpTo_iff_maxPrimeFac {N k n : ℕ} :
    n ∈ Nat.roughNumbersUpTo N k ↔ 1 < n ∧ n ≤ N ∧ k ≤ n.maxPrimeFac := by
  simp only [Nat.roughNumbersUpTo, mem_filter, mem_range, Nat.lt_add_one_iff]
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · rw [Nat.mem_smoothNumbers_iff_maxPrimeFac_lt h1]
    omega
  · have hsmooth : n ≠ 0 → n ∈ Nat.smoothNumbers k := fun h0 ↦ by
      obtain rfl : n = 1 := by omega
      exact Nat.smoothNumbers_mono (Nat.zero_le k) (by simp [Nat.smoothNumbers_zero])
    constructor
    · rintro ⟨-, h0, hns⟩
      exact absurd (hsmooth h0) hns
    · rintro ⟨h, -⟩
      omega

/-- *Decomposition by the largest prime factor.* The number of integers in $`[1, N]` with all prime
factors at most {lean}`k`, plus the sum over the primes $`k < p \le N` of the number of positive
integers up to $`N / p` with all prime factors at most $`p`, equals {lean}`N`: each integer in
$`[1, N]` with a prime factor greater than {lean}`k` is counted once, at its largest prime factor.
-/
theorem Nat.smoothNumbersUpTo_card_add_sum (N k : ℕ) :
    #(Nat.smoothNumbersUpTo N (k + 1)) +
      ∑ p ∈ Ioc k N with p.Prime, #(Nat.smoothNumbersUpTo (N / p) (p + 1)) = N := by
  have hmaps : Set.MapsTo Nat.maxPrimeFac (Nat.roughNumbersUpTo N (k + 1) : Set ℕ)
      ({p ∈ Ioc k N | p.Prime} : Finset ℕ) := by
    intro n hn
    obtain ⟨h1, hnN, hk⟩ := Nat.mem_roughNumbersUpTo_iff_maxPrimeFac.1 (mem_coe.1 hn)
    rw [mem_coe, mem_filter, mem_Ioc]
    exact ⟨⟨hk, Nat.maxPrimeFac_le.trans hnN⟩, Nat.prime_maxPrimeFac_of_one_lt h1⟩
  have hfiber : ∀ p ∈ ({p ∈ Ioc k N | p.Prime} : Finset ℕ),
      #{n ∈ Nat.roughNumbersUpTo N (k + 1) | n.maxPrimeFac = p} =
        #(Nat.smoothNumbersUpTo (N / p) (p + 1)) := by
    intro p hp
    rw [mem_filter, mem_Ioc] at hp
    rw [← hp.2.card_filter_Icc_maxPrimeFac_eq N]
    congr 1
    ext n
    rw [mem_filter, mem_filter, mem_Icc, Nat.mem_roughNumbersUpTo_iff_maxPrimeFac]
    constructor
    · rintro ⟨⟨h1, hnN, -⟩, hmax⟩
      exact ⟨⟨h1.le, hnN⟩, hmax⟩
    · rintro ⟨⟨-, hnN⟩, hmax⟩
      refine ⟨⟨Nat.one_lt_maxPrimeFac_iff.1 (by rw [hmax]; exact hp.2.one_lt), hnN, ?_⟩, hmax⟩
      omega
  have h := Nat.smoothNumbersUpTo_card_add_roughNumbersUpTo_card N (k + 1)
  rwa [card_eq_sum_card_fiberwise hmaps, sum_congr rfl hfiber] at h
