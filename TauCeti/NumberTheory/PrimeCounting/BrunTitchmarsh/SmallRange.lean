/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Data.Int.CardIntervalMod
import TauCeti.Data.Nat.Totient
import scripts.DocRoles

set_option doc.verso true

/-!
# The Brun–Titchmarsh inequality with constant $`2` for intervals of length at most $`25k`

Montgomery and Vaughan's form of the Brun–Titchmarsh inequality says that for real $`x`, $`y` and a
modulus $`k \ge 1` with $`y > k`, the interval $`(x, x + y]` contains at most
$`2y / (\varphi(k) \log(y / k))` primes $`p \equiv l(\operatorname{mod}(k))`. Their proof, by the
weighted large sieve, needs $`y / k` to be large. This file proves the inequality when
$`k < y \le 25k` by counting alone, with no coprimality condition on $`l` and $`k`.

Put $`t = y / k`, so that $`1 < t \le 25`. The class of $`l` meets the integers of $`(x, x + y]` in
fewer than $`t + 1` points. When $`k` is even, $`\varphi(k) \le k / 2`, so the right side is at
least $`4t / \log t`, which exceeds $`t + 1`. When $`k` is odd, every prime of the class other than
$`2` lies in a single class modulo $`2k`, which has fewer than $`t / 2 + 1` points in the interval,
and the right side is at least $`2t / \log t \ge t / 2 + 2`. Both comparisons reduce to
$`(t + 4) \log t \le 4t` for $`1 \le t \le 25`, which follows from the tangent bounds
$`\log t \le \log c + t / c - 1` at $`c = 4, 8, 16, 32`.

## Main results

* {forward}`TauCeti.card_Ioc_filter_prime_modEq_le_two_mul_div_totient_mul_log`: for
  $`k < y \le 25k`, the number of primes $`p \equiv l(\operatorname{mod}(k))` in
  $`(\lfloor x\rfloor_+, \lfloor x + y\rfloor_+]` is at most $`2y / (\varphi(k) \log(y / k))`.

## References

* H. L. Montgomery and R. C. Vaughan, _The large sieve_, Mathematika *20* (1973), 119–134,
  Theorem 2.
-/

public section

open Finset Real
open scoped Nat

namespace TauCeti

/-- $`(t + 4) \log t \le 4t` for $`1 \le t \le 25`, from the tangent bounds of {name}`log` at
$`4, 8, 16, 32`. -/
private theorem add_four_mul_log_le {t : ℝ} (h1 : 1 ≤ t) (h25 : t ≤ 25) :
    (t + 4) * log t ≤ 4 * t := by
  have hl := Real.log_two_lt_d9
  have tangent (j : ℕ) : log t ≤ j * log 2 + t / 2 ^ j - 1 := by
    have h := Real.log_le_sub_one_of_pos (x := t / 2 ^ j) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h
    linarith
  have h4' : 0 ≤ t + 4 := by linarith
  -- On each of `[1, 4]`, `[4, 8]`, `[8, 16]` and `[16, 25]` the tangent bound turns the claim into
  -- a convex quadratic inequality, which holds at both ends of the interval.
  rcases le_total t 4 with h4 | h4
  · have := mul_le_mul_of_nonneg_left (tangent 2) h4'
    push_cast at this
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4)]
  rcases le_total t 8 with h8 | h8
  · have := mul_le_mul_of_nonneg_left (tangent 3) h4'
    push_cast at this
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h8)]
  rcases le_total t 16 with h16 | h16
  · have := mul_le_mul_of_nonneg_left (tangent 4) h4'
    push_cast at this
    nlinarith [mul_nonneg (sub_nonneg.2 h8) (sub_nonneg.2 h16)]
  · have := mul_le_mul_of_nonneg_left (tangent 5) h4'
    push_cast at this
    nlinarith [mul_nonneg (sub_nonneg.2 h16) (sub_nonneg.2 h25)]

/-- For odd {lean}`k`, the primes of one class modulo {lean}`k` in
$`(\lfloor x\rfloor_+, \lfloor x + y\rfloor_+]` number fewer than $`y / (2k) + 2`: apart from $`2`,
they lie in a single class modulo $`2k`. -/
private theorem card_filter_prime_modEq_lt_of_odd (x : ℝ) {y : ℝ} (hy : 0 ≤ y) {k : ℕ}
    (hk : Odd k) (l : ℕ) :
    (#{p ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | p.Prime ∧ p ≡ l [MOD k]} : ℝ) < y / k / 2 + 2 := by
  have hco : Nat.Coprime 2 k := Nat.coprime_two_left.2 hk
  set v := (Nat.chineseRemainder hco 1 l : ℕ)
  have hsub : {p ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | p.Prime ∧ p ≡ l [MOD k]} ⊆
      insert 2 {n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | n ≡ v [MOD 2 * k]} := by
    intro p hp
    obtain ⟨hpI, hp, hpl⟩ := mem_filter.mp hp
    rcases hp.eq_two_or_odd with rfl | hpodd
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hpI,
        Nat.chineseRemainder_modEq_unique hco hpodd hpl⟩)
  have h := Nat.card_Ioc_floor_filter_modEq_lt x hy (by grind : 0 < 2 * k) v
  have hcard := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans (card_insert_le _ _))
  push_cast at h hcard
  have hsplit : y / (2 * k) = y / k / 2 := by rw [div_div, mul_comm]
  linarith

/-- *The Brun–Titchmarsh inequality with constant $`2` for $`k < y \le 25k`.* For real {lean}`x` and
natural numbers {lean}`k`, {lean}`l` with $`k < y \le 25k`, the number of primes
$`p \equiv l(\operatorname{mod}(k))` in $`(\lfloor x\rfloor_+, \lfloor x + y\rfloor_+]`, that is, in
the real interval $`(x, x + y]` when $`x \ge 0`, is at most $`2y / (\varphi(k) \log(y / k))`.
Montgomery and Vaughan's inequality asserts this bound for every $`y > k` when {lean}`k` and
{lean}`l` are coprime; on this range it holds without coprimality. -/
theorem card_Ioc_filter_prime_modEq_le_two_mul_div_totient_mul_log {x y : ℝ} {k l : ℕ}
    (hky : (k : ℝ) < y) (hyk : y ≤ 25 * k) :
    (#{p ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | p.Prime ∧ p ≡ l [MOD k]} : ℝ) ≤
      2 * y / (φ k * log (y / k)) := by
  have hk' : (0 : ℝ) < k := by nlinarith
  have hk : 0 < k := by exact_mod_cast hk'
  have hy : 0 < y := hk'.trans hky
  have ht1 : 1 < y / k := by rwa [one_lt_div hk']
  have hmain := add_four_mul_log_le ht1.le ((div_le_iff₀ hk').2 (by linarith))
  have hlog := log_pos ht1
  have hφ : (0 : ℝ) < φ k := by exact_mod_cast Nat.totient_pos.2 hk
  rw [le_div_iff₀ (mul_pos hφ hlog)]
  set c := (#{p ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | p.Prime ∧ p ≡ l [MOD k]} : ℝ)
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
  · -- For even `k = 2m`, `φ(k) ≤ m = k / 2`, and the class has fewer than `y / k + 1` points.
    have hφm : (φ k : ℝ) ≤ k / 2 := by
      have h : ((φ (2 * m) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.totient_two_mul_le m
      rw [show k = 2 * m by omega]
      push_cast
      linarith
    have hcount : c < y / k + 1 := by
      have hsub : #{p ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | p.Prime ∧ p ≡ l [MOD k]} ≤
          #{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | n ≡ l [MOD k]} :=
        card_le_card (monotone_filter_right _ fun _ _ h ↦ h.2)
      have h := Nat.card_Ioc_floor_filter_modEq_lt x hy.le hk l
      have : c ≤ #{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | n ≡ l [MOD k]} := Nat.cast_le.mpr hsub
      linarith
    calc c * (φ k * log (y / k)) ≤ (y / k + 1) * (k / 2 * log (y / k)) := by
          gcongr
      _ ≤ (y / k + 4) * (k / 2 * log (y / k)) := by gcongr; norm_num
      _ = (y / k + 4) * log (y / k) * (k / 2) := by ring
      _ ≤ 4 * (y / k) * (k / 2) := by gcongr
      _ = 2 * y := by field_simp; ring
  · -- For odd `k`, the class has fewer than `y / k / 2 + 2` primes.
    have hcount := card_filter_prime_modEq_lt_of_odd x hy.le hodd l
    have hφk : (φ k : ℝ) ≤ k := by exact_mod_cast Nat.totient_le k
    calc c * (φ k * log (y / k)) ≤ (y / k / 2 + 2) * (k * log (y / k)) := by
          gcongr
      _ = (y / k + 4) * log (y / k) * (k / 2) := by ring
      _ ≤ 4 * (y / k) * (k / 2) := by gcongr
      _ = 2 * y := by field_simp; ring

end TauCeti
