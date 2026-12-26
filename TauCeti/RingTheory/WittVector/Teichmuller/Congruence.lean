/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

import Mathlib.Algebra.Order.Ring.Pow
import TauCeti.RingTheory.WittVector.Dwork
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Ramified.PTypical
import TauCeti.RingTheory.WittVector.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Congruences for Teichmüller representatives modulo $`p`

For every commutative ring $`R`, this file proves three congruences modulo $`p` in the $`p`-typical
Witt vectors $`W(R)` and in the Witt vectors $`W_n(R)` of length $`n`:

* $`[-a] = -[a]` for odd $`p`, in particular $`[-1] = -1`;
* $`V(1) \equiv [-p]` modulo $`p` for odd $`p`;
* $`[a + b]^p \equiv [a]^p + [b]^p` modulo $`p` for every prime $`p`.

The first two are proved over $`\mathbb{Z}` and transported along the ring homomorphism
$`\mathbb{Z} \to R`. Over $`\mathbb{Z}`, every ghost component of $`[-1]` and of $`-1` is $`-1`,
because $`(-1)^{p^k} = -1` for odd $`p`, and then $`[-a] = [-1] [a] = -[a]`. The ghost components of
$`V(1) - [-p]` are $`p` and then $`p + p^{p^k}` for $`k \ge 1`. They satisfy the ghost-component
criterion {name}`WittVector.natCast_dvd_iff_dvd_ghostComponent` for divisibility by $`p`, with
$`\sigma` the identity of $`\mathbb{Z}`, because $`k + 2 \le p^k` for $`k \ge 1` once $`p \ge 3`, by
Bernoulli's inequality. The third congruence holds over every ring directly: $`[a + b] - [a] - [b]`
has zeroth Witt coordinate zero, so it is a Verschiebung $`V(c)`, and $`V(c)^2 = p V(c^2)` by
{name}`WittVector.verschiebung_mul_verschiebung`.

The odd-prime statements fail for $`p = 2`: over $`\mathbb{Z}`, the same criterion shows that
$`[-1] + 1` is not divisible by $`2` in $`W_2(\mathbb{Z})` and that $`V(1) - [-2]` is not divisible
by $`2` in $`W_3(\mathbb{Z})`.

## Main results

* {forward}`WittVector.teichmuller_neg`, {forward}`TruncatedWittVector.teichmuller_neg`:
  $`[-a] = -[a]` for odd $`p`.
* {forward}`WittVector.natCast_dvd_verschiebung_one_sub_teichmuller_neg_natCast`,
  {forward}`TruncatedWittVector.natCast_dvd_verschiebung_one_sub_teichmuller_neg_natCast`:
  $`V(1) \equiv [-p]` modulo $`p` for odd $`p`.
* {forward}`WittVector.natCast_dvd_teichmuller_add_pow_sub`,
  {forward}`TruncatedWittVector.natCast_dvd_teichmuller_add_pow_sub`:
  $`[a + b]^p \equiv [a]^p + [b]^p` modulo $`p`.

## References

* L. Hesselholt and I. Madsen, _On the K-theory of local fields_, Ann. of Math. 158 (2003),
  §3.1.
-/

public section

open scoped nonZeroDivisors

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

/-- *Teichmüller representatives commute with negation* for odd {lean}`p`: $`[-a] = -[a]` over every
commutative ring. For $`p = 2` this fails already for $`a = 1`, in Witt vectors of length $`2` over
$`\mathbb{Z}`. -/
@[simp]
theorem teichmuller_neg (hp₂ : p ≠ 2) (a : R) : teichmuller p (-a) = -teichmuller p a := by
  -- Over `ℤ`, every ghost component of `[-1]` and of `-1` is `-1`, as `p ^ k` is odd.
  have hodd := hp.out.odd_of_ne_two hp₂
  have h : teichmuller p (-1 : ℤ) = -1 := TauCeti.WittVector.ghostMap_injective
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero)) (funext fun k ↦ by
      simp [ghostMap_apply, (hodd.pow (n := k)).neg_one_pow])
  have h₁ : teichmuller p (-1 : R) = -1 := by simpa using congrArg (map (Int.castRingHom R)) h
  rw [neg_eq_neg_one_mul a, map_mul, h₁, neg_one_mul]

/-- *$`V(1) \equiv [-p]` modulo {lean}`p`.* For odd {lean}`p` and every commutative ring {lean}`R`,
the Verschiebung of $`1` is congruent to the Teichmüller representative of $`-p` modulo $`p W(R)`.
For $`p = 2` this fails in Witt vectors of length $`3` over $`\mathbb{Z}`. -/
theorem natCast_dvd_verschiebung_one_sub_teichmuller_neg_natCast (hp₂ : p ≠ 2) :
    (p : 𝕎 R) ∣ verschiebung 1 - teichmuller p (-(p : R)) := by
  have hp₃ : 3 ≤ p := by have := hp.out.two_le; omega
  have hσ (a : ℤ) : (p : ℤ) ∣ RingHom.id ℤ a - a ^ p :=
    dvd_sub_comm.1 (Int.prime_dvd_pow_self_sub hp.out a)
  -- `p ^ (k + 3)` divides `(-p) ^ (p ^ (k + 1))`, as `k + 3 ≤ 1 + (k + 1) (p - 1) ≤ p ^ (k + 1)` by
  -- Bernoulli's inequality.
  have hpow (k : ℕ) : (p : ℤ) ^ (k + 3) ∣ (-(p : ℤ)) ^ p ^ (k + 1) := by
    have h := one_add_le_pow_of_two_add_nonneg (Nat.zero_le (2 + (p - 1))) (k + 1)
    rw [Nat.cast_id, Nat.add_sub_cancel' hp.out.one_le] at h
    have := Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ p - 1)
    rw [neg_pow]
    exact (pow_dvd_pow _ (by omega)).mul_left _
  -- The ghost components of `V(1) - [-p]` over `ℤ`.
  have hw₀ : ghostComponent 0 (verschiebung 1 - teichmuller p (-(p : ℤ))) = (p : ℤ) := by
    simp [ghostComponent_zero_verschiebung]
  have hw (k : ℕ) : ghostComponent (k + 1) (verschiebung 1 - teichmuller p (-(p : ℤ))) =
      p - (-(p : ℤ)) ^ p ^ (k + 1) := by
    simp only [map_sub, ghostComponent_verschiebung, map_one, mul_one, ghostComponent_teichmuller]
  have h : (p : 𝕎 ℤ) ∣ verschiebung 1 - teichmuller p (-(p : ℤ)) := by
    refine (natCast_dvd_iff_dvd_ghostComponent
      (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero)) (RingHom.id ℤ) hσ _).2
      ⟨by rw [hw₀], fun k ↦ ?_⟩
    rcases k with _ | k
    · simp only [hw, hw₀, RingHom.id_apply, sub_sub_cancel_left, dvd_neg]
      exact (pow_dvd_pow _ (by omega)).trans (hpow 0)
    · simp only [hw, RingHom.id_apply, sub_sub_sub_cancel_left]
      exact dvd_sub (hpow k) ((pow_dvd_pow _ (by omega)).trans (hpow (k + 1)))
  simpa using map_dvd (map (Int.castRingHom R)) h

/-- *$`[a + b]^p \equiv [a]^p + [b]^p` modulo {lean}`p`.* For every prime {lean}`p` and every
commutative ring {lean}`R`, the {lean}`p`-th powers of Teichmüller representatives are additive
modulo $`p W(R)`. -/
theorem natCast_dvd_teichmuller_add_pow_sub (a b : R) :
    (p : 𝕎 R) ∣ teichmuller p (a + b) ^ p - (teichmuller p a ^ p + teichmuller p b ^ p) := by
  -- `[a + b] - [a] - [b]` has zeroth Witt coordinate `0`, so it is a Verschiebung `V(c)`.
  obtain ⟨c, hc⟩ : ∃ c, teichmuller p (a + b) =
      teichmuller p a + teichmuller p b + verschiebung c := by
    have h := eq_teichmuller_add_verschiebung_shift
      (teichmuller p (a + b) - teichmuller p a - teichmuller p b)
    simp only [sub_coeff_zero, teichmuller_coeff_zero, add_sub_cancel_left, sub_self,
      teichmuller_zero, zero_add] at h
    exact ⟨_, by rw [← h]; ring⟩
  -- `p` divides `V(c) ^ p`, because `V(c) ^ 2 = p V(c ^ 2)`.
  obtain ⟨t, ht⟩ : (p : 𝕎 R) ∣ verschiebung c ^ p :=
    (Dvd.intro _ (by rw [sq, verschiebung_mul_verschiebung])).trans (pow_dvd_pow _ hp.out.two_le)
  -- Expand `([a] + [b] + V(c)) ^ p` and `([a] + [b]) ^ p` modulo `p`.
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (teichmuller p a + teichmuller p b)
    (verschiebung c)
  obtain ⟨s, hs⟩ := exists_add_pow_prime_eq hp.out (teichmuller p a) (teichmuller p b)
  rw [hc]
  exact ⟨teichmuller p a * teichmuller p b * s + t +
    (teichmuller p a + teichmuller p b) * verschiebung c * r, by linear_combination hr + hs + ht⟩

end WittVector

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {n : ℕ}

/-- *Teichmüller representatives commute with negation* in Witt vectors of length {lean}`n`, for odd
{lean}`p`: $`[-a] = -[a]`. -/
@[simp]
theorem teichmuller_neg (hp₂ : p ≠ 2) (a : R) : teichmuller p n (-a) = -teichmuller p n a := by
  simp [← wittVector_truncate_teichmuller, hp₂]

/-- *$`V(1) \equiv [-p]` modulo {lean}`p`* in Witt vectors of length $`n + 1`, for odd {lean}`p` and
every commutative ring {lean}`R`. -/
theorem natCast_dvd_verschiebung_one_sub_teichmuller_neg_natCast (hp₂ : p ≠ 2) :
    (p : TruncatedWittVector p (n + 1) R) ∣
      verschiebung n 1 - teichmuller p (n + 1) (-(p : R)) := by
  simpa [← verschiebung_wittVector_truncate] using map_dvd (WittVector.truncate (n + 1))
    (WittVector.natCast_dvd_verschiebung_one_sub_teichmuller_neg_natCast (R := R) hp₂)

/-- *$`[a + b]^p \equiv [a]^p + [b]^p` modulo {lean}`p`* in Witt vectors of length {lean}`n`, for
every prime {lean}`p` and every commutative ring {lean}`R`. -/
theorem natCast_dvd_teichmuller_add_pow_sub (a b : R) :
    (p : TruncatedWittVector p n R) ∣
      teichmuller p n (a + b) ^ p - (teichmuller p n a ^ p + teichmuller p n b ^ p) := by
  simpa using map_dvd (WittVector.truncate n)
    (WittVector.natCast_dvd_teichmuller_add_pow_sub (p := p) a b)

end TruncatedWittVector
