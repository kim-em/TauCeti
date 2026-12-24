/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import TauCeti.Data.Nat.Choose.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Upper-index Vandermonde convolution

This file proves the convolution identity for binomial coefficients whose _lower_ index is
fixed and whose upper index runs along an antidiagonal:

```
  ∑_{i + j = n} C(a + i, a) * C(b + j, b) = C(a + b + 1 + n, a + b + 1).
```

It is the coefficient identity behind
$`(1 - X)^{-(a+1)} \cdot (1 - X)^{-(b+1)} = (1 - X)^{-(a+b+2)}`, and generalizes Mathlib's
hockey-stick identity {name}`Finset.sum_antidiagonal_choose_add` (the case $`b = 0`). In probability
it normalizes the negative hypergeometric law: placing the $`(a + 1)`st of $`a + b + 1` marked
objects at position $`a + 1 + i` among $`a + b + 1 + n` objects leaves $`C(a + i, a)` choices before
it and $`C(b + j, b)` after it.

Weighting the summands by a rising factorial $`(k + r)^{(m)}` of the position of the marked object
gives again a single binomial coefficient, $`r^{(m)} \cdot C(N + m, K + m)`; these are the rising
factorial moments of the negative hypergeometric law.

The partial-sum complement identity partitions subsets according to the position of their $`r`th
element. Its recurrence follows from Pascal's identity, and the initial value is Mathlib's
{name}`Nat.add_choose_eq`.

Weighting a binomial antidiagonal sum by its first index lowers its order by one. This identity
applies to sums in any additive commutative monoid, including coefficient sums for formal fields.
The top term of a binomially weighted sum $`\sum_{i \le n} \binom{n}{i} f_i`, such as a Leibniz sum,
has coefficient one, so it splits off as $`f_n`.

## Main results

* {forward}`Nat.sum_antidiagonal_choose_add_mul_choose_add`: the upper-index Vandermonde
  convolution.
* {forward}`Nat.sum_antidiagonal_snd_add_choose`: summing $`\binom{r + m}{k + m}` over the second
  coordinate of the antidiagonal of $`N` gives {forward_lean}`(N + (m + 1)).choose (k + (m + 1))`.
* {forward}`Nat.sum_range_ascFactorial_mul_choose_mul_choose`: its version weighted by a rising
  factorial,
  $`\sum_{k \le N - K} (k + r)^{(m)} \cdot C(k + r - 1, k) \cdot C(N - r - k, K - r) = r^{(m)} \cdot C(N + m, K + m)`.
* {forward}`Nat.sum_range_choose_mul_choose_add_sum_range_choose_mul_choose`: the complementary
  partial sums, distinguished by whether the $`r`th element lies among the first $`k + r` positions.
* {forward}`Finset.sum_range_succ_choose_nsmul`: splitting the top term off a binomially weighted
  sum, $`\sum_{i \le n} \binom{n}{i} f_i = \sum_{i < n} \binom{n}{i} f_i + f_n`.
* {forward}`Finset.sum_range_choose_mul_choose_nsmul_pow`: the binomial expansion around $`1`,
  $`\sum_{i \le k} \binom{k}{i} \binom{i}{n} t^{i - n} = \binom{k}{n} (1 + t)^{k - n}` in any
  semiring.
* {forward}`Finset.sum_antidiagonal_choose_mul_pow`: the reindexing $`l = k - t` of
  $`\sum_{l + r = k + n} C(k, l) a^l C(e, r)` as
  $`\sum_{t \le k + e} C(k, t) C(e, t + n) a^{k - t}`.
* {forward}`Nat.one_add_mul_sum_range_add_choose_le`: the hockey-stick majorant bound
  {forward_lean (ns := Finset)}`1 + m * ∑ k ∈ range (n + 1), (k + m).choose m ≤ (n + 1) * (n + 1 + m).choose m`.
* {forward}`Nat.sum_range_add_one_eq_choose_two`: Gauss's sum in binomial form,
  {forward_lean (ns := Finset)}`∑ j ∈ range n, (j + 1) = (n + 1).choose 2`.
* {forward}`Nat.sum_range_sub_two_mul_mul_choose`: the telescoping sum
  $`\sum_{j < N} (m - 2 \cdot j) \cdot C(m, j) = N \cdot C(m, N)` for $`2 \cdot N \le m + 2`.
* {forward}`Nat.sum_range_one_div_factorial_mul_factorial`:
  $`\sum_{j \le N} \frac{1}{j!\,(N - j)!} = 2^N / N!`.
* {forward}`Nat.sum_Icc_factorial_div_mul_pow_mul_pow`: the derivative of the binomial theorem,
  $`\sum_{i = 1}^N \frac{N!}{(i - 1)!\,(N - i)!} x^{i - 1} y^{N - i} = N (x + y)^{N - 1}`.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, _Concrete Mathematics_, 2nd ed., Addison-Wesley, 1994,
  Section 5.1, equation (5.26).
-/

public section

open Finset

namespace Finset

/-- Weighting a binomial antidiagonal sum by its first index lowers its order by one. -/
theorem sum_antidiagonal_choose_succ_nsmul_nsmul {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (N : ℕ) :
    ∑ ij ∈ antidiagonal (N + 1), (N + 1).choose ij.1 • ij.1 • f ij.1 ij.2 =
      (N + 1) • ∑ ij ∈ antidiagonal N, N.choose ij.1 • f (ij.1 + 1) ij.2 := by
  rw [Nat.sum_antidiagonal_succ]
  simp only [zero_smul, smul_zero, zero_add]
  simp_rw [← mul_smul, ← Nat.add_one_mul_choose_eq, mul_smul]
  rw [smul_sum]

/-- The top term of a binomially weighted sum has coefficient {lean}`n.choose n = 1`:
$`\sum_{i \le n} \binom{n}{i} f_i = \sum_{i < n} \binom{n}{i} f_i + f_n`. -/
theorem sum_range_succ_choose_nsmul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (n + 1), n.choose i • f i = ∑ i ∈ range n, n.choose i • f i + f n := by
  rw [sum_range_succ, Nat.choose_self, one_smul]

/-- *Binomial expansion around $`1`:* $`\sum_{i \le k} \binom{k}{i} \binom{i}{n} t^{i - n}` is
$`\binom{k}{n} (1 + t)^{k - n}`, the {lean}`n`-th Taylor coefficient of $`(1 + t)^k` with respect to
{lean}`t`. -/
theorem sum_range_choose_mul_choose_nsmul_pow {R : Type*} [Semiring R] (t : R) (k n : ℕ) :
    ∑ i ∈ range (k + 1), (k.choose i * i.choose n) • t ^ (i - n) =
      k.choose n • (1 + t) ^ (k - n) := by
  rcases lt_or_ge k n with hkn | hnk
  · rw [Nat.choose_eq_zero_of_lt hkn, zero_smul]
    exact sum_eq_zero fun i hi ↦ by
      simp [Nat.choose_eq_zero_of_lt ((mem_range_succ_iff.mp hi).trans_lt hkn)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  -- Only the indices `n + j` contribute, and `(n + d choose n + j) (n + j choose n)` is
  -- `(n + d choose n) (d choose j)`, so the sum is `(n + d choose n)` times the binomial expansion
  -- of `(1 + t) ^ d`.
  rw [show n + d + 1 = n + (d + 1) by omega, sum_range_add, sum_eq_zero fun i hi ↦ by
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)], zero_add, Nat.add_sub_cancel_left,
    add_comm 1 t, (Commute.one_right t).add_pow, smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Nat.choose_mul (by omega)]
  simp [mul_smul, nsmul_eq_mul, Nat.cast_comm]

/-- Reindexing $`l = k - t` of the binomially weighted antidiagonal sum
$`\sum_{l + r = k + n} C(k, l) a^l C(e, r) = \sum_{t \le k + e} C(k, t) C(e, t + n) a^{k - t}`, in
any semiring. -/
theorem sum_antidiagonal_choose_mul_pow {R : Type*} [Semiring R] (k n e : ℕ) (a : R) :
    ∑ lr ∈ antidiagonal (k + n), (k.choose lr.1 : R) * a ^ lr.1 * (e.choose lr.2 : R) =
      ∑ t ∈ range (k + e + 1), (k.choose t * e.choose (t + n) : ℕ) * a ^ (k - t) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_subset (range_subset_range.2 (by omega : k + 1 ≤ k + n + 1)) fun l _ hl ↦ by
      rw [mem_range, not_lt] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul],
    ← sum_subset (range_subset_range.2 (by omega : k + 1 ≤ k + e + 1)) fun t _ ht ↦ by
      rw [mem_range, not_lt] at ht
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero, zero_mul],
    ← sum_range_reflect]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht : t ≤ k := Nat.lt_succ_iff.1 (mem_range.1 ht)
  -- the index of `e.choose` after reflection, a truncated subtraction that needs `t ≤ k`
  have hidx : k + n - (k - t) = t + n := by omega
  rw [Nat.add_sub_cancel, hidx,
    Nat.choose_symm ht, Nat.cast_mul, mul_assoc, mul_assoc, Nat.cast_comm (e.choose (t + n))]

end Finset

namespace Nat

/-- *Gauss's sum in binomial form:* $`\sum_{j < n} (j + 1) = \binom{n + 1}{2}`. -/
theorem sum_range_add_one_eq_choose_two (n : ℕ) :
    ∑ j ∈ range n, (j + 1) = (n + 1).choose 2 := by
  rw [choose_two_right, ← sum_range_id, sum_range_succ']
  simp

/-- The partial sums of $`(m - 2 \cdot j) \cdot C(m, j)` telescope: for $`2 \cdot N \le m + 2`,
$`\sum_{j < N} (m - 2 \cdot j) \cdot C(m, j) = N \cdot C(m, N)`. -/
theorem sum_range_sub_two_mul_mul_choose {m N : ℕ} (hN : 2 * N ≤ m + 2) :
    ∑ j ∈ range N, (m - 2 * j) * m.choose j = N * m.choose N := by
  induction N with
  | zero => simp
  | succ N ih =>
    -- `N * C(m, N) + (m - 2 * N) * C(m, N) = (m - N) * C(m, N) = (N + 1) * C(m, N + 1)`.
    have h := choose_succ_right_eq m N
    rw [show m - N = N + (m - 2 * N) by omega, mul_add] at h
    rw [sum_range_succ, ih (by omega)]
    linarith

/-- *Upper-index Vandermonde convolution:*
$`\sum_{i + j = n} C(a + i, a) \cdot C(b + j, b) = C(a + b + 1 + n, a + b + 1)`.

For $`b = 0` this is the hockey-stick identity {name}`Finset.sum_antidiagonal_choose_add`. -/
theorem sum_antidiagonal_choose_add_mul_choose_add (a b n : ℕ) :
    ∑ ij ∈ antidiagonal n, (a + ij.1).choose a * (b + ij.2).choose b =
      (a + b + 1 + n).choose (a + b + 1) := by
  -- Compare the `n`th coefficients of `(∑ Xᵏ) ^ (a + b + 2) = (∑ Xᵏ) ^ (a + 1) * (∑ Xᵏ) ^ (b + 1)`.
  have h := congrArg (PowerSeries.coeff (R := ℤ) n)
    (pow_add (PowerSeries.mk 1 : PowerSeries ℤ) (a + 1) (b + 1))
  rw [show a + 1 + (b + 1) = a + b + 1 + 1 by omega, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.coeff_mul] at h
  simp only [PowerSeries.coeff_mk] at h
  exact_mod_cast h.symm

/-- *Upper-index Vandermonde convolution weighted by a rising factorial:* for $`r \le K \le N`,
$`\sum_{k \le N - K} (k + r)^{(m)} \cdot C(k + r - 1, k) \cdot C(N - r - k, K - r) = r^{(m)} \cdot C(N + m, K + m)`,
where $`n^{(m)}` is the rising factorial {name}`Nat.ascFactorial` of $`n` and $`m`.

For $`m = 0` it is the normalization $`\sum_k C(k + r - 1, k) \cdot C(N - r - k, K - r) = C(N, K)`
of the negative hypergeometric law. The hypotheses are needed because natural subtraction is
totalized: for instance, without $`r \le K`, the case $`N = 1`, $`K = 0`, $`r = 1`, $`m = 0` has
left-hand side $`2` and right-hand side $`1`. -/
theorem sum_range_ascFactorial_mul_choose_mul_choose {N K r : ℕ} (hr : r ≤ K) (hK : K ≤ N)
    (m : ℕ) :
    ∑ k ∈ Finset.range (N - K + 1),
        (k + r).ascFactorial m * ((k + r - 1).choose k * (N - r - k).choose (K - r)) =
      r.ascFactorial m * (N + m).choose (K + m) := by
  have hterm : ∀ k ∈ Finset.range (N - K + 1),
      (k + r).ascFactorial m * ((k + r - 1).choose k * (N - r - k).choose (K - r)) =
        r.ascFactorial m * ((k + r + m - 1).choose k * (N - r - k).choose (K - r)) := by
    intro k _
    have h := add_ascFactorial_mul_multichoose r m k
    rw [multichoose_eq, multichoose_eq] at h
    rw [← mul_assoc, ← mul_assoc, add_comm k r, h,
      show r + k + m - 1 = r + m + k - 1 by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rcases eq_zero_or_pos (r + m) with hrm | hrm
  · -- With `r = m = 0`, only the term `k = 0` survives.
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ m = 0 := by omega
    rw [Finset.sum_range_succ']
    simp [choose_succ_self]
  · -- Otherwise this is the upper-index Vandermonde convolution with lower indices
    -- `r + m - 1` and `K - r`.
    have h := sum_antidiagonal_choose_add_mul_choose_add (r + m - 1) (K - r) (N - K)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (r + m - 1 + i).choose (r + m - 1) * (K - r + j).choose (K - r))] at h
    rw [show N + m = r + m - 1 + (K - r) + 1 + (N - K) by omega,
      show K + m = r + m - 1 + (K - r) + 1 by omega, ← h]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk : k ≤ N - K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show k + r + m - 1 = r + m - 1 + k by omega, choose_symm_add,
      show N - r - k = K - r + (N - K - k) by omega]

/-- Moving one element from the second population to the first in a partial Vandermonde sum
changes it by the boundary term at the cutoff. -/
theorem sum_range_choose_mul_choose_succ (m n K r : ℕ) (hr : r < K) :
    (∑ j ∈ range (r + 1), (m + 1).choose j * n.choose (K - j)) +
        m.choose r * n.choose (K - (r + 1)) =
      ∑ j ∈ range (r + 1), m.choose j * (n + 1).choose (K - j) := by
  induction r with
  | zero =>
    simp only [zero_add, sum_range_one, choose_zero_right, one_mul, Nat.sub_zero]
    rw [choose_succ_left _ _ (by omega)]
    omega
  | succ r ih =>
    have ih := ih (by omega)
    rw [sum_range_succ _ (r + 1),
      sum_range_succ (fun j ↦ m.choose j * (n + 1).choose (K - j)) (r + 1),
      choose_succ_succ']
    rw [choose_succ_left n (K - (r + 1)) (by omega)]
    have heq : K - (r + 1) - 1 = K - (r + 1 + 1) := by omega
    rw [heq]
    nlinarith

/-- A partial upper-index Vandermonde sum and its complementary lower tail add to the full binomial
coefficient. It partitions {lean}`K`-element subsets by whether their {lean}`r`th element occurs
among the first $`k + r` positions. For $`r = 0` the second sum is empty and only the term $`i = 0`
of the first sum is nonzero. -/
theorem sum_range_choose_mul_choose_add_sum_range_choose_mul_choose
    {N K r k : ℕ} (hrK : r ≤ K) (hk : k + r ≤ N) :
    (∑ i ∈ range (k + 1), (i + r - 1).choose i * (N - r - i).choose (K - r)) +
        (∑ j ∈ range r, (k + r).choose j * (N - k - r).choose (K - j)) =
      N.choose K := by
  rcases eq_zero_or_pos r with rfl | hr
  · -- Only the term `i = 0` of the first sum is nonzero, and the second sum is empty.
    simp [sum_range_succ', choose_succ_self]
  induction k with
  | zero =>
    have hsum := add_choose_eq r (N - r) K
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ r.choose i * (N - r).choose j)] at hsum
    have htruncate :
        (∑ j ∈ range (K + 1), r.choose j * (N - r).choose (K - j)) =
          ∑ j ∈ range (r + 1), r.choose j * (N - r).choose (K - j) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      simp only [mem_range, not_lt] at hj
      simp [choose_eq_zero_of_lt (by omega : r < j)]
    rw [htruncate, sum_range_succ] at hsum
    simp only [sum_range_one, zero_add, choose_zero_right, one_mul, Nat.sub_zero,
      choose_self] at *
    rw [add_sub_of_le (by omega : r ≤ N)] at hsum
    omega
  | succ k ih =>
    have ih := ih (by omega)
    have hstep := sum_range_choose_mul_choose_succ (k + r) (N - (k + 1) - r) K
      (r - 1) (by omega)
    have heq : r - 1 + 1 = r := by omega
    have hn : N - (k + 1) - r + 1 = N - k - r := by omega
    rw [heq, hn, (choose_symm (by omega : r - 1 ≤ k + r)).symm] at hstep
    have hi : k + r - (r - 1) = k + 1 := by omega
    rw [hi] at hstep
    rw [sum_range_succ]
    have hm : k + 1 + r - 1 = k + r := by omega
    have hsub : N - r - (k + 1) = N - (k + 1) - r := by omega
    rw [hm, hsub]
    have hadd : k + 1 + r = k + r + 1 := by omega
    rw [hadd]
    omega

/-- Summing $`\binom{r + m}{k + m}` over the second coordinate of the antidiagonal of {lean}`N`
raises both binomial indices by one. -/
theorem sum_antidiagonal_snd_add_choose (N k m : ℕ) :
    ∑ r ∈ antidiagonal N, (r.2 + m).choose (k + m) = (N + (m + 1)).choose (k + (m + 1)) := by
  rw [← Nat.sum_antidiagonal_swap]
  simp only [Prod.snd_swap]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    ∑ r ∈ range (N + 1), (r + m).choose (k + m) =
        ∑ r ∈ Icc m (N + m), r.choose (k + m) := by
      convert! (sum_map (range (N + 1)) (addRightEmbedding m)
        (fun r ↦ r.choose (k + m))).symm using 2
      rw [range_eq_Ico, map_add_right_Ico, zero_add, add_right_comm,
        Ico_add_one_right_eq_Icc]
    _ = ∑ r ∈ Icc (k + m) (N + m), r.choose (k + m) := by
      symm
      apply sum_subset (by intro r hr; simp only [mem_Icc] at *; omega)
      intro r hr hnot
      apply choose_eq_zero_of_lt
      simp only [mem_Icc] at *
      omega
    _ = (N + (m + 1)).choose (k + (m + 1)) := by
      simpa only [add_assoc] using sum_Icc_choose (N + m) (k + m)

/-- Majorant bound from the hockey-stick identity {name}`Nat.sum_range_add_choose` and absorption
{name}`Nat.choose_succ_right_eq`:
{lean}`1 + m * ∑ k ∈ range (n + 1), (k + m).choose m ≤ (n + 1) * (n + 1 + m).choose m`. -/
theorem one_add_mul_sum_range_add_choose_le (n m : ℕ) :
    1 + m * ∑ k ∈ range (n + 1), (k + m).choose m ≤
      (n + 1) * (n + 1 + m).choose m := by
  rw [sum_range_add_choose n m]
  have h1 : 1 ≤ (n + m + 1).choose (m + 1) := choose_pos (by omega)
  have h2 : (n + m + 1).choose (m + 1) * (m + 1) = (n + 1) * (n + 1 + m).choose m := by
    rw [choose_succ_right_eq (n + m + 1) m, Nat.add_right_comm n m 1,
      Nat.add_sub_cancel, Nat.mul_comm]
  calc
    1 + m * (n + m + 1).choose (m + 1)
        ≤ (n + m + 1).choose (m + 1) + m * (n + m + 1).choose (m + 1) :=
          Nat.add_le_add_right h1 _
    _ = (n + m + 1).choose (m + 1) * (m + 1) := by ring
    _ = (n + 1) * (n + 1 + m).choose m := h2

/-- The reciprocals $`1 / (j!\,(N - j)!)` add up to $`2^N / N!`: this is the binomial identity
{lean}`∑ j ≤ N, N.choose j = 2 ^ N` divided by $`N!`. -/
theorem sum_range_one_div_factorial_mul_factorial {K : Type*} [DivisionSemiring K] [CharZero K]
    (N : ℕ) : ∑ j ∈ range (N + 1), 1 / ((j ! : K) * (N - j)!) = 2 ^ N / N ! := by
  have h2 : (2 : K) ^ N = ∑ j ∈ range (N + 1), (N.choose j : K) := by
    exact_mod_cast (Nat.sum_range_choose N).symm
  rw [eq_div_iff (Nat.cast_ne_zero.2 N.factorial_ne_zero), sum_mul, h2]
  refine sum_congr rfl fun j hj => ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hx : (j ! : K) * (N - j)! ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 j.factorial_ne_zero)
    (Nat.cast_ne_zero.2 (N - j).factorial_ne_zero)
  have hN : (N ! : K) = (j ! : K) * (N - j)! * N.choose j := by
    have h : N ! = j ! * (N - j)! * N.choose j := by
      rw [← Nat.choose_mul_factorial_mul_factorial hjN]
      ring
    exact_mod_cast h
  rw [hN, one_div, inv_mul_cancel_left₀ hx]

/-- *The derivative of the binomial theorem* in factorial form: in a semifield of characteristic
zero, $`\sum_{i = 1}^N \frac{N!}{(i - 1)!\,(N - i)!} x^{i - 1} y^{N - i} = N (x + y)^{N - 1}`. For
$`y = 1 - x` the summands are the densities at {lean}`x` of the beta laws
$`\operatorname{Beta}(i, N - i + 1)` of the order statistics of {lean}`N` uniform observations,
which therefore sum to {lean}`N`. -/
theorem sum_Icc_factorial_div_mul_pow_mul_pow {K : Type*} [Semifield K] [CharZero K] (N : ℕ)
    (x y : K) :
    ∑ i ∈ Icc 1 N, (N ! : K) / ((i - 1)! * (N - i)!) * x ^ (i - 1) * y ^ (N - i) =
      N * (x + y) ^ (N - 1) := by
  rcases N with _ | n
  · simp
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, add_tsub_cancel_right,
    add_tsub_cancel_right, add_pow, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [show 1 + k - 1 = k by omega, show n + 1 - (1 + k) = n - k by omega,
    Nat.cast_choose K hk', Nat.factorial_succ]
  push_cast
  field_simp

end Nat
