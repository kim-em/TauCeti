/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Data.Nat.Choose.Factorization
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility and powersmoothness for {name}`Nat.lcmUpto`

Mathlib's {forward_lean}`Nat.lcmUpto n` is the least common multiple
{forward_lean}`(Finset.Icc 1 n).lcm id` of $`\{1, \ldots, n\}`, with prime-power product expansion
{name}`Nat.lcmUpto_eq_prod_pow_log`. Every positive integer $`m \le n` divides
{forward_lean}`Nat.lcmUpto n`, and in general a natural number $`d` divides
{forward_lean}`Nat.lcmUpto n` precisely when $`d` is $`n`-_powersmooth_: every prime-power divisor
$`q` of $`d` satisfies $`q \le n`, equivalently $`d \ne 0` and the full $`p`-primary part
{forward_lean}`ordProj[p] d` is at most $`n` at every prime divisor $`p` of $`d`.

This condition is strictly stronger than bounding only the prime divisors of $`d` by $`n` (for
example, $`16` has sole prime divisor $`2 \le 10` yet does not divide
{lean}`Nat.lcmUpto 10 = 2520`), and governs when the stage-1 multiplier
{forward_lean}`(B₁ : ℕ).lcmUpto` is a multiple of a point or group order in smooth-order
factorization methods such as Pollard's $`p - 1` method and Lenstra's elliptic-curve method.

## Main results

* {forward}`Nat.lcmUpto_zero`, {forward}`Nat.lcmUpto_one`, {forward}`Nat.lcmUpto_two`: small values
  of {name}`Nat.lcmUpto`.
* {forward}`Nat.dvd_lcmUpto`: every positive integer $`m \le n` divides
  {forward_lean}`Nat.lcmUpto n`.
* {forward}`Nat.Prime.pow_dvd_lcmUpto_iff`, {forward}`Nat.Prime.dvd_lcmUpto_iff`,
  {forward}`IsPrimePow.dvd_lcmUpto_iff`: a prime power divides {forward_lean}`Nat.lcmUpto n` if and
  only if it is at most $`n`.
* {forward}`Nat.dvd_lcmUpto_iff`, {forward}`Nat.dvd_lcmUpto_iff_ordProj_le`: $`n`-powersmoothness
  characterizations of {forward_lean}`d ∣ Nat.lcmUpto n`.
* {forward}`Nat.lcmUpto_add_dvd_mul_choose`: {forward_lean}`Nat.lcmUpto (m + k)` divides
  {forward_lean}`Nat.lcmUpto (max m k) * (m + k).choose k`.
* {forward}`Nat.lcmUpto_le_four_pow`: the size bound {forward_lean}`Nat.lcmUpto n ≤ 4 ^ n`.

The last two results follow the proofs of Mathlib's {name}`primorial_add_dvd` and
{name}`primorial_le_four_pow` for the primorial. Kummer's carry count
{name}`Nat.factorization_choose'` extends the divisibility step from primes to prime powers.

## References

* H. W. Lenstra Jr., _Factoring integers with elliptic curves_, Ann. of Math. 126 (1987),
  649–673, §2.
* P. Zimmermann, _20 years of ECM_, ANTS VII, LNCS 4076 (2006), 525–542, §1.1.
-/

public section

namespace Nat

/-! ### Small values and basic divisibility -/

/-- {lean}`lcmUpto 0` is the empty least common multiple $`1`. -/
@[simp]
theorem lcmUpto_zero : lcmUpto 0 = 1 := rfl

/-- {lean}`lcmUpto 1` equals $`1`. -/
@[simp]
theorem lcmUpto_one : lcmUpto 1 = 1 := by decide

/-- {lean}`lcmUpto 2` equals $`2`. -/
@[simp]
theorem lcmUpto_two : lcmUpto 2 = 2 := by decide

/-- Every positive integer at most {lean}`n` divides {lean}`lcmUpto n`. -/
theorem dvd_lcmUpto {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : m ∣ lcmUpto n :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm, hmn⟩)

end Nat

/-! ### Prime-power divisibility and powersmoothness -/

/-- A positive power $`p^k` of a prime {lean}`p` divides {lean}`Nat.lcmUpto n` if and only if
$`p^k \le n`. -/
theorem Nat.Prime.pow_dvd_lcmUpto_iff {p : ℕ} (hp : p.Prime) {k n : ℕ} (hk : k ≠ 0) :
    p ^ k ∣ Nat.lcmUpto n ↔ p ^ k ≤ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.dvd_lcmUpto (pow_pos hp.pos k) h⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.lcmUpto_zero, Nat.dvd_one] at h
    exact absurd h (Nat.one_lt_pow hk hp.one_lt).ne'
  · rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero n),
      Nat.factorization_lcmUpto n hp] at h
    exact Nat.pow_le_of_le_log hn h

/-- A prime {lean}`p` divides {lean}`Nat.lcmUpto n` if and only if $`p \le n`. -/
theorem Nat.Prime.dvd_lcmUpto_iff {p n : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcmUpto n ↔ p ≤ n := by
  simpa using hp.pow_dvd_lcmUpto_iff one_ne_zero

/-- A prime power {lean}`q` divides {lean}`Nat.lcmUpto n` if and only if $`q \le n`. -/
theorem IsPrimePow.dvd_lcmUpto_iff {q n : ℕ} (hq : IsPrimePow q) :
    q ∣ Nat.lcmUpto n ↔ q ≤ n := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  exact hp.pow_dvd_lcmUpto_iff hk.ne'

namespace Nat

/-- *Powersmoothness criterion for {name}`Nat.lcmUpto`*: a natural number {lean}`d` divides
{lean}`lcmUpto n` if and only if every prime-power divisor of {lean}`d` is at most {lean}`n`.
Nonzeroness of {lean}`d` is automatic on the right-hand side because arbitrarily large primes divide
$`0`. Compare {forward}`Nat.dvd_lcmUpto_iff_ordProj_le`. -/
theorem dvd_lcmUpto_iff {d n : ℕ} :
    d ∣ lcmUpto n ↔ ∀ q, IsPrimePow q → q ∣ d → q ≤ n := by
  refine ⟨fun h q hq hqd ↦ hq.dvd_lcmUpto_iff.mp (hqd.trans h), fun h ↦ ?_⟩
  rw [dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpkd
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact (hp.pow_dvd_lcmUpto_iff hk).mpr (h (p ^ k) (hp.prime.isPrimePow.pow hk) hpkd)

/-- *Maximal prime-power criterion for {name}`Nat.lcmUpto`*: {lean}`d` divides {lean}`lcmUpto n` if
and only if $`d \ne 0` and at every prime divisor $`p` of {lean}`d`, the full $`p`-primary part
{forward_lean}`ordProj[p] d` is at most {lean}`n`. Unlike {name}`Nat.dvd_lcmUpto_iff`, $`d \ne 0` is
required here because {lean}`(0 : ℕ).factorization` vanishes. -/
theorem dvd_lcmUpto_iff_ordProj_le {d n : ℕ} :
    d ∣ lcmUpto n ↔ d ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ d → ordProj[p] d ≤ n := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, h⟩ ↦ ?_⟩
  · have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero (lcmUpto_ne_zero n) h
    refine ⟨hd, fun p hp hpd ↦ ?_⟩
    have hk : d.factorization p ≠ 0 :=
      Nat.ne_of_gt ((hp.dvd_iff_one_le_factorization hd).mp hpd)
    exact dvd_lcmUpto_iff.mp h (ordProj[p] d) (hp.prime.isPrimePow.pow hk) (ordProj_dvd d p)
  · rw [dvd_lcmUpto_iff]
    intro q hq hqd
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
    have hpd : p ∣ d := (dvd_pow_self p hk.ne').trans hqd
    have hkle : k ≤ d.factorization p := (hp.pow_dvd_iff_le_factorization hd).mp hqd
    exact (Nat.pow_le_pow_right hp.pos hkle).trans (h p hp hpd)

end Nat

/-! ### Growth of {name}`Nat.lcmUpto` -/

namespace Nat

/-- The least common multiple of $`1, \ldots, m + k` divides the product of the least common
multiple of $`1, \ldots, \max m k` and the binomial coefficient {lean}`(m + k).choose k`. -/
theorem lcmUpto_add_dvd_mul_choose (m k : ℕ) :
    lcmUpto (m + k) ∣ lcmUpto (max m k) * (m + k).choose k := by
  wlog hk : k ≤ m generalizing m k
  · rw [add_comm, max_comm, choose_symm_add]
    exact this k m (by omega)
  rw [max_eq_left hk, ← factorization_prime_le_iff_dvd (lcmUpto_ne_zero _)
    (mul_ne_zero (lcmUpto_ne_zero _) (choose_ne_zero (le_add_left _ _)))]
  intro p hp
  rw [factorization_mul (lcmUpto_ne_zero _) (choose_ne_zero (le_add_left _ _)),
    add_apply, factorization_lcmUpto _ hp, factorization_lcmUpto _ hp]
  have := log_add_sub_log_le_factorization_choose hp hk
  omega

/-- The least common multiple of $`1, \ldots, n` is at most $`4^n`. -/
theorem lcmUpto_le_four_pow (n : ℕ) : lcmUpto n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 1 with hn | hn
    · interval_cases n <;> simp
    have hmk : n - n / 2 + n / 2 = n := by omega
    calc
      lcmUpto n ≤ lcmUpto (n - n / 2) * n.choose (n / 2) := by
        have h := lcmUpto_add_dvd_mul_choose (n - n / 2) (n / 2)
        rw [hmk, max_eq_left (by omega)] at h
        exact le_of_dvd (mul_pos (lcmUpto_pos _) (choose_pos (by omega))) h
      _ ≤ 4 ^ (n - n / 2) * 4 ^ (n / 2) := Nat.mul_le_mul (ih _ (by omega))
        ((choose_le_choose _ (by omega : n ≤ 2 * (n / 2) + 1)).trans (choose_middle_le_pow _))
      _ = 4 ^ n := by rw [← pow_add, hmk]

end Nat
