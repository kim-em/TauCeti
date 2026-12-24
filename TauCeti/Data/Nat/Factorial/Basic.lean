/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonvanishing factorials and falling-factorial bounds

The factorial of a natural number is nonzero. Registering this fact as an instance
also lets {name}`NeZero.charZero` infer nonvanishing of factorials cast to characteristic-zero
scalars, so constructions requiring an invertible factorial apply automatically there.

The file also records {forward}`Nat.sq_eq_descFactorial_two_add`, the expansion $`n^2 = (n)_2 + n`
of a square into falling factorials, which converts second factorial moments into second moments;
{forward}`Nat.pow_succ_le_descFactorial_succ_add`,
$`n^{k + 1} \le (n)_{k + 1} + \binom{k + 1}{2} \cdot n^k`, the pairwise-collision upper bound on
$`n^{k + 1} - (n)_{k + 1}`; {forward}`Nat.six_pow_mul_factorial_le_factorial_two_mul_add_one`,
$`6^n \cdot n! \le (2 \cdot n + 1)!`, the termwise comparison of the power series of
$`x \cdot \exp (x^2 / 6)` and $`\operatorname{sinh}(x)`;
{forward}`Nat.factorial_succ_sq_le_four_pow_mul_factorial_two_mul`,
$`((n + 1)!)^2 \le 4^n \cdot (2 \cdot n)!`, the termwise comparison that sums moment bounds
$`((n + 1)!)^2 a^n` against the series of $`\operatorname{cosh}`;
{forward}`Nat.pow_three_le_two_mul_descFactorial_three`, $`n^3 \le 2 \cdot (n)_3` for $`6 \le n`,
comparing the number of triples of $`n` elements with the number of injective ones;
{forward}`Nat.pow_le_two_pow_mul_descFactorial`, $`n^k \le 2^k \cdot (n)_k` for $`2 \cdot k \le n`;
{forward}`Nat.pow_three_le_factorial`, $`n^3 \le n!` for $`6 \le n`;
{forward}`Nat.factorial_le_pow_sub_one`, $`n! \le n^{n - 1}`;
{forward}`Nat.pow_dvd_factorial_of_mul_le`, the elementary divisibility $`p^m \mid j!` whenever
$`p \cdot m \le j` and $`0 < p`; {forward}`Nat.factorial_add_mul_factorial_add_le`,
$`(s + j)! \cdot (s + j)! \le (2 \cdot s + j)! \cdot j!`, which bounds products of factorials in
double hypergeometric series; {forward}`Nat.factorial_add_le_two_pow_mul_factorial_mul_factorial`,
$`(k + n)! \le 2^{k + n} \cdot k! \cdot n!`, which splits the factorial of a sum at the cost of a
geometric factor; {forward}`Nat.ascFactorial_two_mul_le_pow_add`,
$`n (n + 1) \cdots (n + 2k - 1) \le (n + k)^{2k}`, the inequality of arithmetic and geometric means
for a rising factorial of even length; {forward}`Nat.factorial_div_mul_factorial_div_dvd`,
$`(i / d)! \cdot (j / d)! \mid ((i + j) / d)!`; {forward}`Nat.dvd_factorial_sub_one_add_one`,
$`n \mid (n - 1 + 1)!` for $`n \ne 0`, which exhibits $`n!` as a factorial of the form $`(i + 1)!`
divisible by $`n`; and {forward}`Nat.succ_dvd_factorial_succ_div_factorial`,
$`N + 1 \mid (N + 1)! / n!` for $`n \le N`, used to clear denominators in linear combinations of
$`\xi^n / n!`.
-/

public section

namespace TauCeti

/-- Natural factorials are nonzero, also enabling automatic nonvanishing of their
casts to characteristic-zero scalars. -/
instance instNeZeroFactorial {n : ℕ} : NeZero n.factorial :=
  ⟨Nat.factorial_ne_zero n⟩

end TauCeti

namespace Nat

/-- A square is the second falling factorial plus the number itself: $`n^2 = (n)_2 + n`. -/
theorem sq_eq_descFactorial_two_add (n : ℕ) : n ^ 2 = n.descFactorial 2 + n := by
  cases n <;> simp [Nat.pow_two, succ_mul]

/-- A natural power exceeds the corresponding falling factorial by at most the pairwise-collision
bound {lean}`((k + 1).choose 2) * n ^ k`: $`n^{k + 1} \le (n)_{k + 1} + \binom{k + 1}{2} \cdot n^k`,
with equality for $`k \le 1`. -/
theorem pow_succ_le_descFactorial_succ_add (n k : ℕ) :
    n ^ (k + 1) ≤ n.descFactorial (k + 1) + (k + 1).choose 2 * n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc n ^ (k + 1 + 1) = n ^ (k + 1) * n := Nat.pow_succ n (k + 1)
      _ ≤ (n.descFactorial (k + 1) + (k + 1).choose 2 * n ^ k) * n := Nat.mul_le_mul_right n ih
      _ = n.descFactorial (k + 1 + 1) + (k + 1) * n.descFactorial (k + 1) +
            (k + 1).choose 2 * n ^ (k + 1) := by
          rw [Nat.add_mul, descFactorial_mul_self, Nat.mul_assoc, ← Nat.pow_succ]
      _ ≤ n.descFactorial (k + 1 + 1) + (k + 1) * n ^ (k + 1) +
            (k + 1).choose 2 * n ^ (k + 1) :=
          Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ (descFactorial_le_pow n (k + 1))) _) _
      _ = n.descFactorial (k + 1 + 1) + (k + 1 + 1).choose 2 * n ^ (k + 1) := by
          rw [choose_succ_succ (k + 1) 1, choose_one_right, Nat.add_mul (k + 1), ← Nat.add_assoc]

/-- {lean}`6 ^ n * n ! ≤ (2 * n + 1)!`, with equality at $`n = 0` and $`n = 1`. -/
theorem six_pow_mul_factorial_le_factorial_two_mul_add_one (n : ℕ) :
    6 ^ n * n ! ≤ (2 * n + 1)! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_add_one]
    calc 6 ^ (n + 1) * (n + 1)! = 6 * (n + 1) * (6 ^ n * n !) := by
          rw [Nat.pow_succ, factorial_succ]; ac_rfl
      _ ≤ (2 * n + 2 + 1) * (2 * n + 2) * (2 * n + 1)! := by
          refine Nat.mul_le_mul ?_ ih
          calc 6 * (n + 1) = 3 * (2 * n + 2) := by omega
            _ ≤ (2 * n + 2 + 1) * (2 * n + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * n + 2 + 1)! := by
          rw [factorial_succ (2 * n + 2), factorial_succ (2 * n + 1), Nat.mul_assoc]

/-- $`((n + 1)!)^2 \le 4^n \cdot (2 \cdot n)!`, with equality at $`n = 0`. -/
theorem factorial_succ_sq_le_four_pow_mul_factorial_two_mul (n : ℕ) :
    (n + 1)! ^ 2 ≤ 4 ^ n * (2 * n)! := by
  -- Square `n + 1 ≤ 2 ^ n`.
  have hn : (n + 1) ^ 2 ≤ 4 ^ n :=
    calc (n + 1) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left n.lt_two_pow_self 2
      _ = 4 ^ n := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have hc : n ! * n ! ≤ (2 * n)! := by
    rw [Nat.two_mul]
    exact le_of_dvd (factorial_pos _) (factorial_mul_factorial_dvd_factorial_add n n)
  rw [factorial_succ, Nat.mul_pow, Nat.pow_two n !]
  exact Nat.mul_le_mul hn hc

/-- {lean}`(s + j)! * (s + j)! ≤ (2 * s + j)! * j !`, with equality at $`s = 0`: equivalently,
$`C(s + j, s) \le C(2 \cdot s + j, s)`. -/
theorem factorial_add_mul_factorial_add_le (s j : ℕ) :
    (s + j)! * (s + j)! ≤ (2 * s + j)! * j ! := by
  have e₁ := add_choose_mul_factorial_mul_factorial j s
  have e₂ := add_choose_mul_factorial_mul_factorial (s + j) s
  have e₃ : (j + s).choose s ≤ (s + j + s).choose s := choose_le_choose s (by omega)
  rw [Nat.add_comm j s] at e₁ e₃
  rw [show 2 * s + j = s + j + s by omega]
  calc (s + j)! * (s + j)! = (s + j).choose s * j ! * s ! * (s + j)! := by rw [e₁]
    _ ≤ (s + j + s).choose s * j ! * s ! * (s + j)! :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e₃))
    _ = (s + j + s).choose s * (s + j)! * s ! * j ! := by ac_rfl
    _ = (s + j + s)! * j ! := by rw [e₂]

/-- The factorial of a sum splits at the cost of a geometric factor:
{lean}`(k + n)! ≤ 2 ^ (k + n) * k ! * n !`. -/
theorem factorial_add_le_two_pow_mul_factorial_mul_factorial (k n : ℕ) :
    (k + n)! ≤ 2 ^ (k + n) * k ! * n ! := by
  rw [← add_choose_mul_factorial_mul_factorial k n]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (choose_le_two_pow _ _))

/-- A rising factorial of even length is at most the power of its middle:
$`n (n + 1) \cdots (n + 2k - 1) \le (n + k)^{2k}`, an instance of the inequality of arithmetic and
geometric means. -/
theorem ascFactorial_two_mul_le_pow_add (n k : ℕ) : n.ascFactorial (2 * k) ≤ (n + k) ^ (2 * k) := by
  rw [← Nat.pow_le_pow_iff_left two_ne_zero, ascFactorial_eq_prod_range]
  calc (∏ j ∈ Finset.range (2 * k), (n + j)) ^ 2
      = ∏ j ∈ Finset.range (2 * k), (n + j) * (n + (2 * k - 1 - j)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_range_reflect (fun j ↦ n + j), sq]
    _ ≤ ∏ _j ∈ Finset.range (2 * k), (n + k) ^ 2 := by
        refine Finset.prod_le_prod fun j hj ↦ ?_
        have hj := Finset.mem_range.1 hj
        have h : ((n : ℤ) + (2 * k - 1 - j : ℕ)) + (n + j) = 2 * (n + k) - 1 := by
          push_cast [Nat.sub_sub, Nat.cast_sub (by omega : 1 + j ≤ 2 * k)]
          ring
        zify
        nlinarith [sq_nonneg (((n : ℤ) + (2 * k - 1 - j : ℕ)) - (n + j))]
    _ = ((n + k) ^ (2 * k)) ^ 2 := by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul, mul_comm]

/-- From $`n = 6` on, the cube of {lean}`n` is at most twice the third falling factorial:
$`n^3 \le 2 \cdot (n)_3`. -/
theorem pow_three_le_two_mul_descFactorial_three {n : ℕ} (hn : 6 ≤ n) :
    n ^ 3 ≤ 2 * n.descFactorial 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [descFactorial_succ, descFactorial_zero]
  grind

/-- For $`2 \cdot k \le n`, the falling factorial $`(n)_k` is at least $`(n / 2)^k`:
$`n^k \le 2^k \cdot (n)_k`. -/
theorem pow_le_two_pow_mul_descFactorial {n k : ℕ} (hk : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * n.descFactorial k :=
  calc n ^ k ≤ (2 * (n + 1 - k)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ = 2 ^ k * (n + 1 - k) ^ k := Nat.mul_pow 2 _ k
    _ ≤ 2 ^ k * n.descFactorial k := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n k)

/-- From $`n = 6` on, the cube of {lean}`n` is at most $`n!`: {lean}`n ^ 3 ≤ n !`. -/
theorem pow_three_le_factorial {n : ℕ} (hn : 6 ≤ n) : n ^ 3 ≤ n ! := by
  have h2 : 2 ≤ (n - 3)! := Nat.factorial_two ▸ Nat.factorial_le (by omega)
  calc n ^ 3 ≤ 2 * n.descFactorial 3 := pow_three_le_two_mul_descFactorial_three hn
    _ ≤ (n - 3)! * n.descFactorial 3 := Nat.mul_le_mul_right _ h2
    _ = n ! := Nat.factorial_mul_descFactorial (by omega)

/-- The factorial {lean}`n !` is at most $`n^{n - 1}`: {lean}`n !` is the falling factorial
$`(n)_{n - 1}`. -/
theorem factorial_le_pow_sub_one (n : ℕ) : n ! ≤ n ^ (n - 1) := by
  rcases n with _ | n
  · simp
  have h : (n + 1)! = (n + 1).descFactorial n := by
    simpa using (Nat.factorial_mul_descFactorial (Nat.le_add_right n 1)).symm
  rw [Nat.add_sub_cancel, h]
  exact Nat.descFactorial_le_pow _ _

/-- Elementary factorial divisibility: $`p^m` divides $`j!` whenever $`p \cdot m \le j` and
$`0 < p`. -/
theorem pow_dvd_factorial_of_mul_le {p m j : ℕ} (hp : 0 < p) (h : p * m ≤ j) :
    p ^ m ∣ j.factorial := by
  have h1 : p ^ m ∣ p ! ^ m := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp le_rfl) m
  have h2 : p ! ^ m ∣ (m * p)! := by
    simpa using Nat.prod_factorial_dvd_factorial_sum (Finset.range m) (fun _ ↦ p)
  exact h1.trans (h2.trans (Nat.factorial_dvd_factorial (by rwa [Nat.mul_comm] at h)))

/-- Factorial divisibility under Euclidean division: $`(i / d)! \cdot (j / d)! \mid ((i + j) / d)!`.
-/
theorem factorial_div_mul_factorial_div_dvd (d i j : ℕ) :
    (i / d)! * (j / d)! ∣ ((i + j) / d)! :=
  Nat.dvd_trans (factorial_mul_factorial_dvd_factorial_add (i / d) (j / d))
    (factorial_dvd_factorial div_add_div_le_add_div)

/-- A nonzero natural number divides the factorial {lean}`(n - 1 + 1)! = n !`, written with index
$`n - 1` for factorials of the form $`(i + 1)!`. -/
theorem dvd_factorial_sub_one_add_one (n : ℕ) [NeZero n] : n ∣ (n - 1 + 1)! :=
  dvd_factorial (NeZero.pos n) (by omega)

/-- For $`n \le N`, the quotient {lean}`(N + 1)! / n !` is still divisible by $`N + 1`. -/
theorem succ_dvd_factorial_succ_div_factorial {N n : ℕ} (hn : n ≤ N) :
    N + 1 ∣ (N + 1)! / n ! := by
  refine Nat.dvd_div_of_mul_dvd ?_
  rw [Nat.factorial_succ, mul_comm]
  exact mul_dvd_mul_left _ (Nat.factorial_dvd_factorial hn)

end Nat
