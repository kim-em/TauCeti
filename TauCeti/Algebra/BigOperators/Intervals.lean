/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums over intervals of natural numbers and integers

A sum $`\sum_{k \in [m, n + 1)} f(k)` whose summands split as $`f m = \beta m`, $`f n = \gamma n`,
and $`f k = \gamma k + \beta k` for $`m < k < n` regroups as the sum over $`m \le k < n` of the
adjacent pairs $`\beta k + \gamma (k + 1)`. The codomain is any additive commutative monoid. In a
not necessarily associative ring, a constant summed over the $`n - 2` indices $`1 \le k < n - 1` is
$`(n - 2)` times it. For an integer interval $`[-a, b]` with $`a, b : \mathbb{N}`, adding the term
$`F(0)` to $`\sum_{i \in [-a, b]} F(i)` splits the sum into the nonnegative part
$`\sum_{j < b + 1} F(j)` and the nonpositive part $`\sum_{j < a + 1} F(-j)`. The centred interval
$`[-n, n]` reindexes as $`\operatorname{range}(2 n + 1)` shifted by $`-n`. In a ring, the partial
sums $`\sum_{1 \le k \le n} (-1)^{k + 1}` of the alternating sequence $`1, -1, 1, \ldots` are $`0`
or $`1`. The sum of squares $`\sum_{r < n} r^2 = n (n - 1) (2 n - 1) / 6` holds in $`\mathbb{N}`,
and with the denominator cleared it holds in any ring, as does Gauss's sum
$`2 \sum_{r < n} r = n (n - 1)`. Shifted by one, $`6 \sum_{j < n} (j + 1)^2 = n (n + 1) (2 n + 1)`
holds in any semiring. Read backwards, $`\sum_{j < n} (n - j) = n (n + 1) / 2` in $`\mathbb{N}`.
Counted with sign, the integers between $`0` and any $`k : \mathbb{Z}` sum to $`k(k - 1) / 2`, the
signed form of Gauss's sum; more generally, the signed partial sums of a sequence indexed by
$`\mathbb{Z}` form its discrete primitive vanishing at $`0`. Likewise, the signed sums of $`k - j`,
$`j^2`, and $`j(k - j)` between $`0` and $`k` equal $`k(k + 1) / 2`, $`k (k - 1) (2 k - 1) / 6`, and
$`(k^3 - k) / 6`. Grouping $`i < n` into blocks of length $`H`, the quotients $`i / H` sum to
$`H \binom{q}{2} + \rho q` for $`n = H q + \rho` with $`\rho < H`. A sum over
{forward_lean (ns := Finset.sum_Icc_succ_bot)}`Icc 0 N` of a sequence vanishing at $`0` is its sum
over {forward_lean (ns := Finset.sum_Icc_succ_bot)}`Icc 1 N`. For a sequence $`N` symmetric on
$`0, \ldots, R` and $`k \le R + 1`, {forward}`Finset.sum_range_center_eq_sum_Icc_of_symmetric`
identifies the sum of the $`k` consecutive terms starting at $`(R + 1 - k) / 2` with
$`\sum_{1 \le j \le k} N((R + 1 - j) / 2)`. A window sum $`\sum_{j - L \le k < j + L} f k` is the
sum over $`d < 2 L` of the shifts of $`f` that read $`f` at $`j + d - L` where this index is
defined, and vanish otherwise. Grouping the pairs $`j, k < H` by their integer difference,
$`\sum_{j, k < H} A (k - j)` counts the lag $`0` $`H` times and each lag $`h \ge 1` $`H - h` times
together with $`-h`. The sum of $`f` over the integers of $`s` in the window $`(m - H, m]` is a sum
over the $`H` shifts $`m - j` of the zero extension of $`f` off $`s`. For naturals $`N` and $`K`,
writing the weight $`\lfloor K N / n\rfloor` of $`\sum_{N < n \le K N} \lfloor K N / n\rfloor f(n)`
as the number of $`1 \le j < K` with $`n \le K N / j` and swapping the sums gives
$`\sum_{1 \le j < K} \sum_{N < n \le K N / j} f(n)`. For $`0 < n \le H`, each distance
$`k = |n - n'|` with $`0 < n' \le H` lies in $`[0, H)` and is taken by at most two $`n'`, so
$`\sum_{0 < n' \le H} w(|n - n'|) \le 2 w(0) + 2 \sum_{1 \le k \le H} w(k)` for $`w \ge 0`. A sum
over $`U < m \le 2^J U` is the sum of its dyadic blocks $`2^j U < m \le 2 \cdot 2^j U`, $`j < J`.
The dyadic block $`[2^k, 2^{k+1})` has $`2^k` elements. In any locally finite linear order, such as
$`\mathbb{Z}`, the products over the consecutive intervals $`(a, b]` and $`(b, c]` combine into the
product over $`(a, c]`. For $`x : \mathbb{Z} \to G` in an additive commutative group, the backward
differences $`x(j) - x(j - 1)` over $`a < j \le b` telescope to $`x(b) - x(a)`; cut off after time
$`k`, they telescope to $`x(m) - x(a)` with $`m` the clamp of $`k` to $`[a, b]`. Products over the
symmetric integer interval $`[-N, N]` and over $`[1 - N, N]`, which is symmetric about $`1 / 2`,
regroup into the pairs of indices exchanged by the symmetry, in any commutative monoid.

## Main results

* {forward}`Finset.sum_Ioc_two_pow_mul_eq_sum_range`: the dyadic decomposition of a sum over
  $`U < m \le 2^J U`.
* {forward}`Nat.card_Ico_two_pow`: the dyadic block $`[2^k, 2^{k+1})` has $`2^k` elements.
* {forward}`Finset.prod_Ioc_eq_prod_range`, {forward}`Finset.sum_Ioc_eq_sum_range`: a product or sum
  over a natural interval $`(m, n]` as one over
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`range (n - m)` shifted by $`m + 1`.

* {forward}`Finset.sum_range_sum_range_ite_int_sub_eq_nsmul`: pairs $`i, j < N` with integer
  difference $`k` contribute $`N - |k|` copies of a fixed element of an additive commutative
  monoid.
* {forward}`Finset.sum_range_sum_range_int_sub_eq`: the double sum $`\sum_{j, k < H} A (k - j)` is
  $`H \cdot A 0` plus $`\sum_{1 \le h < H} (H - h) \cdot (A h + A (-h))`.
* {forward}`Finset.sum_inter_Ioc_eq_sum_range`: the sum of $`f` over $`s \cap (m - H, m]` is the sum
  over $`j < H` of the zero extension of $`f` off $`s` at $`m - j`.

* {forward}`Finset.sum_Ico_eq_sum_Ico_add`: the regrouping of $`\sum_{k \in [m, n + 1)} f(k)` into
  the pairs $`\beta k + \gamma (k + 1)`.
* {forward}`Finset.sum_Ico_one_sub_one_const`:
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`∑ _k ∈ Ico 1 (n - 1), c = (n - 2) * c` for
  $`2 \le n`.
* {forward}`Finset.sum_Icc_eq_add_sum_range`: $`\left(\sum_{i \in [-a, b]} F(i)\right) + F(0)`
  equals the sum of $`F(j)` over {forward_lean (ns := Finset.sum_Icc_succ_bot)}`j ∈ range (b + 1)`
  plus the sum of $`F (-(j : \mathbb{Z}))` over
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`j ∈ range (a + 1)`.
* {forward}`Finset.sum_Ico_neg_zero_eq_sum_range`: reindex the sum over $`-a \le j < 0` by
  $`k < a`, with summand $`F (-(k : \mathbb{Z}) - 1)`.
* {forward}`Finset.prod_Ioc_sub_eq_prod_range`, {forward}`Finset.sum_Ioc_sub_eq_sum_range`: the
  product (sum) of $`F(j)` over $`c - a < j \le c` is the product (sum) of $`F(c - k)` over
  $`k < a`.
* {forward}`Finset.prod_Ioc_add_eq_prod_range`, {forward}`Finset.sum_Ioc_add_eq_sum_range`: the
  product (sum) of $`F(j)` over $`c < j \le c + b` is the product (sum) of $`F(c + k + 1)` over
  $`k < b`.
* {forward}`Finset.prod_Ioc_zero_eq_prod_range`, {forward}`Finset.sum_Ioc_zero_eq_sum_range`: the
  case $`c = 0`, the product (sum) of $`F(j)` over $`0 < j \le b` is the product (sum) of
  $`F(k + 1)` over $`k < b`.
* {forward}`Finset.sum_Icc_neg_natCast_eq_sum_range`: the sum of $`F(j)` over $`-n \le j \le n` is
  the sum of $`F(k - n)` over $`k < 2 n + 1`.
* {forward}`Finset.sum_Icc_neg_eq_sum_fin`, {forward}`Finset.sum_Ico_int_add_eq_sum_range`, and
  {forward}`Finset.sum_fin_ite_sub_eq_sum_range`: reindex symmetric integer intervals $`[-K, K]` by
  {forward_lean}`Fin (2 * K + 1)`, shifted integer intervals $`[M, M + H)` by
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`range H`, and zero-padded windows $`[L, L + H)`
  inside {forward_lean}`Fin D`.
* {forward}`Finset.sum_range_natCast_mul_two`, {forward}`Finset.sum_range_id_sq_mul_six`,
  {forward}`Finset.sum_range_id_sq`, {forward}`Finset.sum_range_natCast_sq_mul_six`: Gauss's sum in
  a ring and the sum of squares below $`n`.
* {forward}`Finset.sum_range_natCast_add_one_sq_mul_six`: the sum of the squares of $`1, \ldots, n`
  in a semiring.
* {forward}`Finset.sum_range_div`: $`\sum_{i < n} i / H = H \binom{q}{2} + \rho q` with
  $`q = n / H`, $`\rho = n \bmod H`.
* {forward}`Finset.sum_range_sub_mul_two`: twice the sum of $`r + 1 - j` over $`j < e` is
  $`e (2 r + 3 - e)`.
* {forward}`Finset.sum_range_sub_id`: the sum of $`n - j` over $`j < n` is $`n(n + 1) / 2`.
* {forward}`Finset.sum_Icc_neg_one_pow_add_one`:
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`∑ k ∈ Icc 1 n, (-1) ^ (k + 1)` is $`0` for even
  $`n` and $`1` for odd $`n`.
* {forward}`Finset.sum_Ico_zero_add_one_sub_sum_Ico_add_one_zero`: the signed partial sums
  $`\sum_{0 \le j < i} a j - \sum_{i \le j < 0} a j` of a sequence $`a : \mathbb{Z} \to M` increase
  by $`a(i)` from $`i` to $`i + 1`.
* {forward}`Finset.two_mul_sum_Ico_zero_sub_sum_Ico_zero`: twice
  $`\sum_{0 \le j < k} j - \sum_{k \le j < 0} j` is $`k(k - 1)` for every $`k : \mathbb{Z}`.
* {forward}`Finset.two_mul_sum_Ico_zero_of_nonneg`: its unsigned case
  $`2 \sum_{0 \le j < k} j = k (k - 1)` for $`0 \le k`.
* {forward}`Finset.card_Ico_sub_card_Ico`,
  {forward}`Finset.two_mul_sum_Ico_zero_sub_sub_sum_Ico_zero_sub`,
  {forward}`Finset.six_mul_sum_Ico_zero_sq_sub_sum_Ico_zero_sq`,
  {forward}`Finset.six_mul_sum_Ico_zero_mul_sub_sub_sum_Ico_zero_mul_sub`: signed cardinality and
  signed sums of $`k - j`, $`j^2`, and $`j(k - j)` between $`0` and $`k : \mathbb{Z}`, with
  denominators cleared.
* {forward}`Finset.prod_Icc_one_eq_prod_range`, {forward}`Finset.sum_Icc_one_eq_sum_range`: a
  product or sum over {forward_lean (ns := Finset.sum_Icc_succ_bot)}`Icc 1 k` as one over
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`range k` of the shifted factors.
* {forward}`Finset.sum_Icc_zero_eq_sum_Icc_one`: a sum over
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`Icc 0 N` of a sequence vanishing at $`0` is its sum
  over {forward_lean (ns := Finset.sum_Icc_succ_bot)}`Icc 1 N`.
* {forward}`Finset.sum_Ico_sub_add_eq_sum_range_indicator`: a window sum
  $`\sum_{j - L \le k < j + L} f k` as the sum of $`2 L` shifts of $`f`.
* {forward}`Finset.prod_Ico_mul_mul_endpoints`, {forward}`Finset.sum_Ico_add_add_endpoints`:
  trapezoidal pairing of adjacent products or sums over $`[a, n)` ($`a \le n` in $`\mathbb{Z}`) with
  the two endpoints.
* {forward}`Finset.sum_Ioc_div_smul_eq_sum_Ico_sum_Ioc`:
  $`\sum_{N < n \le K N} \lfloor K N / n\rfloor f(n) = \sum_{1 \le j < K} \sum_{N < n \le K N / j} f(n)`.
* {forward}`Finset.sum_Ioc_dist_le`:
  $`\sum_{0 < n' \le H} w(|n - n'|) \le 2 w(0) + 2 \sum_{1 \le k \le H} w(k)` for $`0 < n \le H` and
  nonnegative $`w`.
* {forward}`Finset.sum_Ioc_ite_le_eq_sub`:
  $`\sum_{t \in (a, b]} (\text{if } t \le c \text{ then } 1 \text{ else } 0) = c - a` for
  $`a \le c \le b`.
* {forward}`Finset.prod_Icc_succ_bot`: the product over
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`Icc a (b + 1)` in $`\mathbb{N}` is $`f(a)` times
  the shifted product $`\prod_{a \le k \le b} f (k + 1)`; the bottom counterpart of Mathlib's
  {name}`Finset.prod_Icc_succ_top`.
* {forward}`Finset.sum_Ioc_add_sum_Ioc`: for $`a \le b \le c` in a locally finite linear order, the
  sums over the adjacent intervals $`(a, b]` and $`(b, c]` add up to the sum over $`(a, c]`,
  extending Mathlib's {name}`Finset.sum_Ioc_consecutive` beyond $`\mathbb{N}`.
* {forward}`Finset.sum_Ioc_sub_sub_one`: the backward differences $`x(j) - x(j - 1)` of
  $`x : \mathbb{Z} \to G` over $`a < j \le b` telescope to $`x(b) - x(a)`, the integer-indexed
  counterpart of Mathlib's {name}`Finset.sum_Ico_sub`.
* {forward}`Finset.sum_Ioc_ite_forall_Ico_eq_sub`: summing the increments $`x(j) - x(j - 1)` over
  $`(k, n]` for as long as a predicate has held since $`k` telescopes to $`x(m) - x(k)`, where $`m`
  is the first index at which it fails, or $`n`.
* {forward}`Finset.sum_Ioc_ite_le_sub_sub_one`: the increments $`x(j) - x(j - 1)` over $`(a, b]`,
  cut off after time $`k`, telescope to $`x(m) - x(a)`, where $`m` is $`k` clamped to $`[a, b]`.
* {forward}`Finset.prod_Icc_neg_natCast_succ`, {forward}`Finset.prod_Icc_one_sub_natCast_succ`:
  enlarging $`N` by one multiplies the product over
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`Icc (-(N : ℤ)) N`, resp.
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`Icc (1 - (N : ℤ)) N`, by the two new factors.
* {forward}`Finset.prod_Icc_neg_natCast_eq_mul_prod_range`: the product over
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`Icc (-(N : ℤ)) N` is $`f(0)` times the product over
  $`k < N` of the pairs $`f(-(k + 1)) \cdot f(k + 1)`.
* {forward}`Finset.prod_Icc_one_sub_natCast_eq_prod_range`: the product over
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`Icc (1 - (N : ℤ)) N` is the product over $`k < N`
  of the pairs $`f(-k) \cdot f(k + 1)`.
* {forward}`Finset.prod_Icc_neg_natCast_eq_mul_prod_Icc_one_sub`: the product over
  {forward_lean (ns := Finset.sum_Icc_succ_bot)}`Icc (-(N : ℤ)) N` is $`f(-N)` times the product
  over {forward_lean (ns := Finset.sum_Icc_succ_bot)}`Icc (1 - (N : ℤ)) N`.
-/

public section

namespace Finset

/-- Reindex the product over a natural interval $`(m, n]` as a product starting at $`m + 1`. -/
@[to_additive
  /-- Reindex the sum over a natural interval `(m, n]` as a sum starting at `m + 1`. -/]
theorem prod_Ioc_eq_prod_range {A : Type*} [CommMonoid A] (m n : ℕ) (f : ℕ → A) :
    ∏ i ∈ Ioc m n, f i = ∏ i ∈ range (n - m), f (m + 1 + i) := by
  rw [← Ico_add_one_add_one_eq_Ioc, prod_Ico_eq_prod_range, Nat.add_sub_add_right]

/-- A product over {lean}`Icc 1 k` is the product over {lean}`range k` of the shifted factors. -/
@[to_additive sum_Icc_one_eq_sum_range
  /-- A sum over `Icc 1 k` is the sum over `range k` of the shifted terms. -/]
theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∏ j ∈ Icc 1 k, g j = ∏ j ∈ range k, g (j + 1) := by
  simpa only [← Icc_add_one_left_eq_Ioc, zero_add, Nat.sub_zero, Nat.add_comm 1] using
    prod_Ioc_eq_prod_range 0 k g

/-- For a sequence symmetric on $`0, \ldots, R`, the sum of its central {lean}`k` terms equals
the sum obtained by reading from the middle outwards, using the lower index of each
reflected pair for both terms. -/
theorem sum_range_center_eq_sum_Icc_of_symmetric {M : Type*} [AddCommMonoid M] {R k : ℕ}
    (N : ℕ → M) (hs : ∀ i ≤ R, N (R - i) = N i)
    (hk : k ≤ R + 1) :
    ∑ t ∈ range k, N ((R + 1 - k) / 2 + t) = ∑ j ∈ Icc 1 k, N ((R + 1 - j) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ← ih (by omega)]
    by_cases h : (R + 1 - (k + 1)) / 2 = (R + 1 - k) / 2
    · have he : (R + 1 - k) / 2 + k = R - (R + 1 - k) / 2 := by omega
      rw [sum_range_succ, h, he, hs _ (by omega)]
    · rw [sum_range_succ', Nat.add_zero]
      congr 1
      exact sum_congr rfl fun t _ ↦ congrArg N (by omega)

/-- *Dyadic decomposition.* A sum over $`U < m \le 2^J U` is the sum of its dyadic blocks
$`2^j U < m \le 2 \cdot 2^j U` for $`j < J`. -/
theorem sum_Ioc_two_pow_mul_eq_sum_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (U J : ℕ) :
    ∑ m ∈ Ioc U (2 ^ J * U), f m =
      ∑ j ∈ range J, ∑ m ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), f m := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ← ih, sum_Ioc_consecutive _ (Nat.le_mul_of_pos_left U (by positivity))
      (by omega), pow_succ, mul_comm _ 2, mul_assoc]

/-- Counting pairs of natural numbers below {lean}`N` with prescribed integer difference, with
one copy of {lean}`c` for each pair. There are $`N - |k|` such pairs, truncated to zero. -/
theorem sum_range_sum_range_ite_int_sub_eq_nsmul {M : Type*} [AddCommMonoid M]
    (N : ℕ) (k : ℤ) (c : M) :
    (∑ i ∈ range N, ∑ j ∈ range N, if (i : ℤ) - j = k then c else 0) =
      (N - k.natAbs) • c := by
  have hnat (m : ℕ) :
      (∑ i ∈ range N, ∑ j ∈ range N, if (i : ℤ) - j = (m : ℤ) then c else 0) =
        (N - m) • c := by
    have hi (i : ℕ) (hi : i ∈ range N) :
        (∑ j ∈ range N, if (i : ℤ) - j = (m : ℤ) then c else 0) =
          if m ≤ i then c else 0 := by
      by_cases hmi : m ≤ i
      · rw [ite_eq_left hmi, sum_eq_single (i - m)]
        · rw [ite_eq_left (by omega)]
        · intro j _hj hne
          rw [ite_eq_right (by omega)]
        · intro hnot
          exact (hnot (mem_range.mpr
            (lt_of_le_of_lt (Nat.sub_le i m) (mem_range.mp hi)))).elim
      · rw [ite_eq_right hmi]
        apply sum_eq_zero
        intro j _
        rw [ite_eq_right (by omega)]
    rw [sum_congr rfl hi, ← sum_filter, sum_const]
    have hs : (range N).filter (m ≤ ·) = Ico m N := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [hs, Nat.card_Ico]
  rcases k.eq_nat_or_neg with ⟨m, rfl | rfl⟩
  · simpa using hnat m
  · rw [sum_comm]
    have heq (i j : ℕ) : (i : ℤ) - j = -(m : ℤ) ↔ (j : ℤ) - i = (m : ℤ) := by omega
    simp_rw [heq]
    simpa using hnat m

/-- In the double sum $`\sum_{j, k < H} A (k - j)`, the lag $`0` occurs {lean}`H` times and each lag
$`h \ge 1` occurs $`H - h` times together with the opposite lag $`-h`. -/
theorem sum_range_sum_range_int_sub_eq {M : Type*} [AddCommMonoid M] (A : ℤ → M) (H : ℕ) :
    ∑ j ∈ range H, ∑ k ∈ range H, A ((k : ℤ) - j) =
      H • A 0 + ∑ h ∈ Ico 1 H, (H - h) • (A h + A (-h)) := by
  induction H with
  | zero => simp
  | succ H ih =>
    -- The new row and the new column contribute the lags `h` and `-h` for `1 ≤ h ≤ H`.
    have hrow (g : ℤ → M) : ∑ j ∈ range H, g ((H : ℤ) - j) = ∑ h ∈ Ico 1 (H + 1), g h := by
      refine sum_nbij' (fun j ↦ H - j) (fun h ↦ H - h) ?_ ?_ ?_ ?_ ?_ <;>
        intro j hj <;> simp only [mem_range, mem_Ico] at hj ⊢ <;>
        first | omega | rw [Nat.cast_sub hj.le]
    have hcol : ∑ k ∈ range H, A ((k : ℤ) - H) = ∑ h ∈ Ico 1 (H + 1), A (-h) := by
      rw [← hrow fun h ↦ A (-h)]
      exact sum_congr rfl fun k _ ↦ by rw [neg_sub]
    have hweight : ∑ h ∈ Ico 1 (H + 1), (H - h) • (A h + A (-h)) =
        ∑ h ∈ Ico 1 H, (H - h) • (A h + A (-h)) := by
      refine (sum_subset (Ico_subset_Ico_right H.le_succ) fun h hh hh' ↦ ?_).symm
      simp only [mem_Ico] at hh hh'
      rw [show h = H by omega, Nat.sub_self, zero_nsmul]
    have hsplit : ∑ h ∈ Ico 1 (H + 1), (H + 1 - h) • (A h + A (-h)) =
        ∑ h ∈ Ico 1 H, (H - h) • (A h + A (-h)) + ∑ h ∈ Ico 1 (H + 1), (A h + A (-h)) := by
      rw [← hweight, ← sum_add_distrib]
      refine sum_congr rfl fun h hh ↦ ?_
      rw [show H + 1 - h = H - h + 1 by have := (mem_Ico.mp hh).2; omega, succ_nsmul]
    simp only [sum_range_succ, sum_add_distrib, hrow, hcol, sub_self, ih, hsplit, succ_nsmul]
    abel

/-- Reindexing a left-shifted integer interval: the product of $`F(j)` over $`c - a < j \le c` is
the product of $`F(c - k)` over $`k < a`. -/
@[to_additive /-- Reindexing a left-shifted integer interval: the sum of $`F(j)` over
$`c - a < j \le c` is the sum of $`F(c - k)` over $`k < a`. -/]
theorem prod_Ioc_sub_eq_prod_range {M : Type*} [CommMonoid M] (F : ℤ → M) (c : ℤ) (a : ℕ) :
    ∏ j ∈ Ioc (c - a) c, F j = ∏ k ∈ range a, F (c - k) := by
  rw [Int.Ioc_eq_finset_map, sub_sub_cancel, Int.toNat_natCast, prod_map, ← prod_range_reflect]
  refine prod_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  congr 1
  omega

/-- The sum of {lean}`f` over the window $`m - H < n \le m` intersected with {lean}`s`, written as a
sum over the {lean}`H` shifts $`m - j`, $`j < H`, of the zero extension of {lean}`f` off {lean}`s`.
-/
theorem sum_inter_Ioc_eq_sum_range {M : Type*} [AddCommMonoid M] (s : Finset ℤ) (f : ℤ → M)
    (m : ℤ) (H : ℕ) :
    ∑ n ∈ s ∩ Ioc (m - H) m, f n = ∑ j ∈ range H, if m - j ∈ s then f (m - j) else 0 := by
  rw [inter_comm, ← sum_ite_mem (Ioc (m - H) m) s f, sum_Ioc_sub_eq_sum_range]

/-- If $`m < n`, the summands {lean}`f m = β m`, {lean}`f n = γ n`, and $`f k = \gamma k + \beta k`
for $`m < k < n` regroup as the adjacent pairs $`\beta k + \gamma (k + 1)` over $`m \le k < n`. -/
theorem sum_Ico_eq_sum_Ico_add {M : Type*} [AddCommMonoid M] {f β γ : ℕ → M} {m n : ℕ}
    (hmn : m < n) (hfirst : f m = β m) (hmid : ∀ k ∈ Ico (m + 1) n, f k = γ k + β k)
    (hlast : f n = γ n) :
    ∑ k ∈ Ico m (n + 1), f k = ∑ k ∈ Ico m n, (β k + γ (k + 1)) := by
  -- peel off the endpoint summands
  have hf : ∑ k ∈ Ico m (n + 1), f k = f m + ∑ k ∈ Ico (m + 1) n, f k + f n := by
    rw [sum_eq_sum_Ico_succ_bot (by omega), sum_Ico_succ_top (by omega), add_assoc]
  -- peel off the first `β`-summand
  have hβ : ∑ k ∈ Ico m n, β k = β m + ∑ k ∈ Ico (m + 1) n, β k :=
    sum_eq_sum_Ico_succ_bot hmn β
  -- shift the `γ`-summands down by one and peel off the last one
  have hγ : ∑ k ∈ Ico m n, γ (k + 1) = ∑ k ∈ Ico (m + 1) n, γ k + γ n := by
    rw [sum_Ico_add' γ, sum_Ico_succ_top (by omega : m + 1 ≤ n)]
  simp only [hf, sum_congr rfl hmid, sum_add_distrib, hβ, hγ, hfirst, hlast]
  abel

/-- A constant summed over the $`n - 2` indices $`1 \le k < n - 1` is $`(n - 2)` times it. -/
theorem sum_Ico_one_sub_one_const {R : Type*} [NonAssocRing R] {n : ℕ} (hn : 2 ≤ n) (c : R) :
    ∑ _k ∈ Ico 1 (n - 1), c = ((n : R) - 2) * c := by
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub hn, Nat.cast_ofNat]

/-- Splitting an integer interval $`[-a, b]` into its parts $`0 \le j \le b` and $`-a \le -j \le 0`,
which overlap in $`0`. -/
theorem sum_Icc_eq_add_sum_range {M : Type*} [AddCommMonoid M] (F : ℤ → M) (a b : ℕ) :
    (∑ i ∈ Icc (-(a : ℤ)) b, F i) + F 0 =
      (∑ j ∈ range (b + 1), F j) + ∑ j ∈ range (a + 1), F (-(j : ℤ)) := by
  classical
  set s : Finset ℤ := (range (b + 1)).image (fun j : ℕ ↦ (j : ℤ)) with hs
  set t : Finset ℤ := (range (a + 1)).image (fun j : ℕ ↦ -(j : ℤ)) with ht
  have hunion : s ∪ t = Icc (-(a : ℤ)) b := by
    ext i
    simp only [hs, ht, mem_union, mem_image, mem_range, mem_Icc]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
    · intro hi
      rcases le_or_gt 0 i with h | h
      · exact Or.inl ⟨i.toNat, by omega, by omega⟩
      · exact Or.inr ⟨(-i).toNat, by omega, by omega⟩
  have hinter : s ∩ t = {(0 : ℤ)} := by
    ext i
    simp only [hs, ht, mem_inter, mem_image, mem_range, mem_singleton]
    constructor
    · rintro ⟨⟨j, _, rfl⟩, k, _, hk'⟩
      omega
    · rintro rfl
      exact ⟨⟨0, by omega, by simp⟩, 0, by omega, by simp⟩
  have hkey := sum_union_inter (s₁ := s) (s₂ := t) (f := F)
  rw [hunion, hinter, sum_singleton] at hkey
  rw [hkey, hs, ht, sum_image (fun _ _ _ _ h ↦ by exact_mod_cast h),
    sum_image (fun _ _ _ _ h ↦ by omega)]

/-- Reindexing a negative integer interval: the sum of F j over -a ≤ j < 0 is the sum
of F (-(k : ℤ) - 1) over k < a. -/
theorem sum_Ico_neg_zero_eq_sum_range {M : Type*} [AddCommMonoid M] (F : ℤ → M) (a : ℕ) :
    ∑ j ∈ Ico (-(a : ℤ)) 0, F j = ∑ k ∈ range a, F (-(k : ℤ) - 1) := by
  rw [← sum_Ico_add_right_sub_eq (f := F) (-(a : ℤ)) 0 1, Ico_add_one_add_one_eq_Ioc]
  simpa only [zero_sub] using sum_Ioc_sub_eq_sum_range (fun x ↦ F (x - 1)) 0 a

/-- Reindexing a right-shifted integer interval: the product of $`F(j)` over $`c < j \le c + b` is
the product of $`F(c + k + 1)` over $`k < b`. -/
@[to_additive /-- Reindexing a right-shifted integer interval: the sum of $`F(j)` over
$`c < j \le c + b` is the sum of $`F(c + k + 1)` over $`k < b`. -/]
theorem prod_Ioc_add_eq_prod_range {M : Type*} [CommMonoid M] (F : ℤ → M) (c : ℤ) (b : ℕ) :
    ∏ j ∈ Ioc c (c + b), F j = ∏ k ∈ range b, F (c + k + 1) := by
  rw [Int.Ioc_eq_finset_map, add_sub_cancel_left, Int.toNat_natCast, prod_map]
  simp [add_right_comm c 1]

/-- Reindexing an integer interval starting at $`0`: the product of $`F(j)` over $`0 < j \le b` is
the product of $`F(k + 1)` over $`k < b`. -/
@[to_additive /-- Reindexing an integer interval starting at $`0`: the sum of $`F(j)` over
$`0 < j \le b` is the sum of $`F(k + 1)` over $`k < b`. -/]
theorem prod_Ioc_zero_eq_prod_range {M : Type*} [CommMonoid M] (F : ℤ → M) (b : ℕ) :
    ∏ j ∈ Ioc 0 (b : ℤ), F j = ∏ k ∈ range b, F ((k : ℤ) + 1) := by
  simpa only [zero_add] using prod_Ioc_add_eq_prod_range F 0 b

/-- Reindexing a centred integer interval: the sum of $`F(j)` over $`-n \le j \le n` is the sum of
$`F(k - n)` over $`k < 2 n + 1`. -/
theorem sum_Icc_neg_natCast_eq_sum_range {M : Type*} [AddCommMonoid M] (F : ℤ → M) (n : ℕ) :
    ∑ j ∈ Icc (-(n : ℤ)) n, F j = ∑ k ∈ range (2 * n + 1), F (k - n) := by
  refine sum_nbij' (fun j ↦ (j + n).toNat) (fun k ↦ (k : ℤ) - n) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    (fun j hj ↦ ?_) (fun k _ ↦ by simp) (fun j hj ↦ ?_)
  · simp only [mem_Icc, mem_range] at hj ⊢
    omega
  · simp only [mem_Icc, mem_range] at hk ⊢
    omega
  · simp only [mem_Icc] at hj
    omega
  · simp only [mem_Icc] at hj
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right]

/-- Reindex a sum over {lean}`Ico M (M + H)` by {lean}`range H`. -/
theorem sum_Ico_int_add_eq_sum_range {α : Type*} [AddCommMonoid α]
    (M : ℤ) (H : ℕ) (g : ℤ → α) :
    ∑ n ∈ Ico M (M + H), g n = ∑ j ∈ range H, g (M + (j : ℤ)) := by
  rw [Int.Ico_eq_finset_map, sum_map, add_sub_cancel_left, Int.toNat_natCast]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]

/-- Telescoping over an interval of integers:
$`\prod_{m \le k < n} f (k + 1) / f k = f n / f m` for $`m \le n`. -/
@[to_additive /-- Telescoping over an interval of integers:
$`\sum_{m \le k < n} (f (k + 1) - f k) = f n - f m` for $`m \le n`. -/]
theorem prod_Ico_int_div_of_le {α : Type*} [CommGroup α] (f : ℤ → α) {m n : ℤ} (h : m ≤ n) :
    ∏ k ∈ Ico m n, f (k + 1) / f k = f n / f m := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = m + t := ⟨(n - m).toNat, by omega⟩
  clear h
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ, ← add_assoc, Ico_add_one_right_eq_Icc, ← insert_right_Ico (by omega),
      prod_insert (by simp), ih, div_mul_div_cancel]

/-- Reindex a sum over the symmetric integer interval $`[-K, K]` by {lean}`Fin (2 * K + 1)`. -/
theorem sum_Icc_neg_eq_sum_fin {M : Type*} [AddCommMonoid M] (K : ℕ) (g : ℤ → M) :
    ∑ n ∈ Icc (-(K : ℤ)) K, g n = ∑ k : Fin (2 * K + 1), g ((k : ℤ) - K) := by
  rw [sum_Icc_neg_natCast_eq_sum_range, ← Fin.sum_univ_eq_sum_range]

/-- Reindex a zero-padded sum over {lean}`Fin D` on the shifted window $`[L, L + H)` by
{lean}`range H`, assuming $`L + H \le D`. -/
theorem sum_fin_ite_sub_eq_sum_range {α : Type*} [AddCommMonoid α]
    {D L H : ℕ} (hD : L + H ≤ D) (g : ℕ → α) :
    (∑ k : Fin D, if L ≤ (k : ℕ) ∧ (k : ℕ) - L < H then g ((k : ℕ) - L) else 0) =
      ∑ j ∈ range H, g j := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if L ≤ k ∧ k - L < H then g (k - L) else 0),
    ← sum_filter]
  have hfilt : (range D).filter (fun k ↦ L ≤ k ∧ k - L < H) = Ico L (L + H) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hfilt, sum_Ico_eq_sum_range, add_tsub_cancel_left]
  simp

/-- Gauss's sum cast into a not necessarily associative ring: twice the sum of the natural numbers
below {lean}`n` is $`n(n - 1)`. -/
theorem sum_range_natCast_mul_two {R : Type*} [NonAssocRing R] (n : ℕ) :
    (∑ r ∈ range n, (r : R)) * 2 = n * (n - 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h := congrArg (Nat.cast : ℕ → R) (sum_range_id_mul_two n)
  push_cast [Nat.cast_sub hn] at h
  exact h

/-- Six times the sum of the squares of the natural numbers below {lean}`n` is
$`n (n - 1) (2 n - 1)`. -/
theorem sum_range_id_sq_mul_six (n : ℕ) :
    (∑ i ∈ range n, i ^ 2) * 6 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, show 2 * (n + 1 + 1) - 1 = 2 * n + 3 by omega,
        show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      ring

/-- The sum of the squares of the natural numbers below {lean}`n` is $`n (n - 1) (2 n - 1) / 6`. -/
theorem sum_range_id_sq (n : ℕ) : ∑ i ∈ range n, i ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  rw [← sum_range_id_sq_mul_six, Nat.mul_div_cancel _ (by decide)]

/-- The quotients $`i / H` for $`i < H q + \rho` with $`\rho \le H` sum to
$`H \binom{q}{2} + \rho q`.
-/
private theorem sum_range_mul_add_div {H ρ : ℕ} (hρ : ρ ≤ H) (q : ℕ) :
    ∑ i ∈ range (H * q + ρ), i / H = H * q.choose 2 + ρ * q := by
  rcases H.eq_zero_or_pos with rfl | hH
  · simp [Nat.le_zero.mp hρ]
  -- A block `H q ≤ i < H q + ρ'` with `ρ' ≤ H` has constant quotient `q`.
  have hblock {ρ' : ℕ} (hρ' : ρ' ≤ H) (q : ℕ) : ∑ i ∈ range ρ', (H * q + i) / H = ρ' * q := by
    rw [sum_congr rfl fun i hi ↦ by
      rw [Nat.mul_add_div hH, Nat.div_eq_of_lt ((mem_range.mp hi).trans_le hρ'), add_zero],
      sum_const, card_range, smul_eq_mul]
  -- The complete blocks below `H q` contribute `H (q choose 2)`.
  have hfull (q : ℕ) : ∑ i ∈ range (H * q), i / H = H * q.choose 2 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, sum_range_add, ih, hblock le_rfl, Nat.choose_succ_succ,
        Nat.choose_one_right]
      ring
  rw [sum_range_add, hfull, hblock hρ]

/-- *Block sums of quotients.* Write $`n = H q + \rho` with $`q = n / H` and $`\rho = n \bmod H`.
The quotients $`i / H` for $`i < n` sum to $`H \binom{q}{2} + \rho q`: the complete block
$`H k \le i < H (k + 1)` contributes $`H k` for each $`k < q`, and the last block $`H q \le i < n`
contributes $`\rho q`. -/
theorem sum_range_div (n H : ℕ) :
    ∑ i ∈ range n, i / H = H * (n / H).choose 2 + n % H * (n / H) := by
  rcases H.eq_zero_or_pos with rfl | hH
  · simp
  conv_lhs => rw [← Nat.div_add_mod n H]
  exact sum_range_mul_add_div (Nat.mod_lt n hH).le _

/-- The sum of the squares of the natural numbers below {lean}`n`, cast into a ring, is
$`n (n - 1) (2 n - 1)` after multiplying by $`6`. -/
theorem sum_range_natCast_sq_mul_six {R : Type*} [Ring R] (n : ℕ) :
    (∑ r ∈ range n, (r : R) ^ 2) * 6 = n * (n - 1) * (2 * n - 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h := congrArg (Nat.cast : ℕ → R) (sum_range_id_sq_mul_six n)
  push_cast [Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ 2 * n)] at h
  exact h

/-- The sum of the squares of $`1, \ldots, n`, cast into a semiring, is $`n (n + 1) (2 n + 1)` after
multiplying by $`6`. -/
theorem sum_range_natCast_add_one_sq_mul_six {R : Type*} [Semiring R] (n : ℕ) :
    (∑ j ∈ range n, ((j : R) + 1) ^ 2) * 6 = (n : R) * (n + 1) * (2 * n + 1) := by
  have h := sum_range_id_sq_mul_six (n + 1)
  rw [sum_range_succ', Nat.add_sub_cancel, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
    mul_comm (n + 1) n] at h
  simpa using congrArg (Nat.cast : ℕ → R) h

/-- Twice the number of pairs $`(j, i)` with $`j < e` and $`i + j \le r`, that is, the sum of
$`r + 1 - j` over $`j < e`, doubled. -/
theorem sum_range_sub_mul_two (r e : ℕ) (he : e ≤ r + 1) :
    (∑ j ∈ range e, ((r + 1 - j : ℕ) : ℤ)) * 2 = e * (2 * r + 3 - e) := by
  rw [sum_congr rfl fun j hj ↦ Nat.cast_sub (by grind), sum_sub_distrib, sub_mul,
    sum_range_natCast_mul_two]
  simp
  ring

/-- Gauss's sum read backwards: the sum of $`n - j` over $`j < n` is $`1 + 2 + \cdots + n`, which is
$`n(n + 1) / 2`. -/
theorem sum_range_sub_id (n : ℕ) : ∑ j ∈ range n, (n - j) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, ih]
    grind

/-- The partial sums $`\sum_{1 \le k \le n} (-1)^{k + 1}` of the alternating sequence
$`1, -1, 1, \ldots` are $`0` for even {lean}`n` and $`1` for odd {lean}`n`; this is Mathlib's
{name}`neg_one_geom_sum` with the index shifted by one. -/
theorem sum_Icc_neg_one_pow_add_one {R : Type*} [Ring R] (n : ℕ) :
    ∑ k ∈ Icc 1 n, (-1 : R) ^ (k + 1) = if Even n then 0 else 1 := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, add_tsub_cancel_right, ← neg_one_geom_sum]
  simp [pow_add]

/-- The signed partial sums $`\sum_{0 \le j < i} a j - \sum_{i \le j < 0} a j` of a sequence
{lean}`a` indexed by $`\mathbb{Z}` increase by {lean}`a i` from {lean}`i` to $`i + 1`: they are the
discrete primitive of {lean}`a` vanishing at $`0`. -/
theorem sum_Ico_zero_add_one_sub_sum_Ico_add_one_zero {M : Type*} [AddCommGroup M] (a : ℤ → M)
    (i : ℤ) : ∑ j ∈ Ico 0 (i + 1), a j - ∑ j ∈ Ico (i + 1) 0, a j =
      ∑ j ∈ Ico 0 i, a j - ∑ j ∈ Ico i 0, a j + a i := by
  rcases le_or_gt 0 i with h | h
  · rw [Ico_eq_empty_of_le (by omega : (0 : ℤ) ≤ i + 1), Ico_eq_empty_of_le h,
      ← insert_Ico_right_eq_Ico_add_one h, sum_insert right_notMem_Ico]
    abel
  · rw [Ico_eq_empty_of_le (by omega : i + 1 ≤ 0), Ico_eq_empty_of_le h.le,
      ← insert_Ico_add_one_left_eq_Ico h, sum_insert (by simp)]
    abel

/-- Counted with sign, the integers between $`0` and {lean}`k` sum to $`k(k - 1) / 2`: twice
$`\sum_{0 \le j < k} j - \sum_{k \le j < 0} j` is $`k(k - 1)`. For $`k \ge 0` only the first sum is
nonempty and this is Gauss's sum; for $`k < 0` only the second one is. -/
theorem two_mul_sum_Ico_zero_sub_sum_Ico_zero (k : ℤ) :
    2 * (∑ j ∈ Ico 0 k, j - ∑ j ∈ Ico k 0, j) = k * (k - 1) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [sum_Ico_zero_add_one_sub_sum_Ico_add_one_zero (fun j => j)]
    linear_combination ih
  | pred i ih =>
    have := sum_Ico_zero_add_one_sub_sum_Ico_add_one_zero (fun j => j) (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    linear_combination ih - 2 * this

/-- Gauss's sum over the integer interval $`[0, k)` for $`0 \le k`:
$`2 \sum_{0 \le j < k} j = k (k - 1)`, the case of
{name}`Finset.two_mul_sum_Ico_zero_sub_sum_Ico_zero` whose reverse interval is empty. -/
theorem two_mul_sum_Ico_zero_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    2 * ∑ j ∈ Ico 0 k, j = k * (k - 1) := by
  have := two_mul_sum_Ico_zero_sub_sum_Ico_zero k
  rwa [Ico_eq_empty_of_le hk, sum_empty, sub_zero] at this

/-- The signed cardinality of the integer interval between {lean}`a` and {lean}`b` is $`b - a`:
{lean}`#(Ico a b) - #(Ico b a) = b - a` for all $`a b : \mathbb{Z}`. -/
theorem card_Ico_sub_card_Ico (a b : ℤ) :
    ((Ico a b).card : ℤ) - (Ico b a).card = b - a := by
  simp only [Int.card_Ico]
  omega

/-- Counted with sign, the differences $`k - j` for integers between $`0` and {lean}`k` sum to
$`k(k + 1) / 2`: twice $`\sum_{0 \le j < k} (k - j) - \sum_{k \le j < 0} (k - j)` is $`k(k + 1)` for
every $`k : \mathbb{Z}`. -/
theorem two_mul_sum_Ico_zero_sub_sub_sum_Ico_zero_sub (k : ℤ) :
    2 * (∑ j ∈ Ico 0 k, (k - j) - ∑ j ∈ Ico k 0, (k - j)) = k * (k + 1) := by
  have hcard : ((Ico 0 k).card : ℤ) - (Ico k 0).card = k := by
    rw [card_Ico_sub_card_Ico, sub_zero]
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linear_combination 2 * k * hcard - two_mul_sum_Ico_zero_sub_sum_Ico_zero k

/-- Counted with sign, the squares of the integers between $`0` and {lean}`k` sum to
$`k (k - 1) (2 k - 1) / 6`: six times $`\sum_{0 \le j < k} j^2 - \sum_{k \le j < 0} j^2` is
$`k (k - 1) (2 k - 1)` for every $`k : \mathbb{Z}`. -/
theorem six_mul_sum_Ico_zero_sq_sub_sum_Ico_zero_sq (k : ℤ) :
    6 * (∑ j ∈ Ico 0 k, j ^ 2 - ∑ j ∈ Ico k 0, j ^ 2) = k * (k - 1) * (2 * k - 1) := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Ico_eq_empty_of_le hk, sum_empty, sub_zero, Int.Ico_eq_finset_map, sum_map]
    simp [mul_comm (6 : ℤ), sum_range_natCast_sq_mul_six]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    have hkn : k = -(n : ℤ) := by omega
    rw [hkn, Ico_eq_empty_of_le (by omega : -(n : ℤ) ≤ 0), sum_empty, zero_sub, mul_neg,
      Int.Ico_eq_finset_map, sum_map]
    simp only [sub_neg_eq_add, zero_add, Int.toNat_natCast, Function.Embedding.trans_apply,
      Nat.castEmbedding_apply, addLeftEmbedding_apply]
    have hsq_term (r : ℕ) : (-(n : ℤ) + (r : ℤ)) ^ 2 =
        (r : ℤ) ^ 2 - 2 * (n : ℤ) * (r : ℤ) + (n : ℤ) ^ 2 := by ring
    simp only [hsq_term, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul]
    have hsq := sum_range_natCast_sq_mul_six (R := ℤ) n
    have hlin := sum_range_natCast_mul_two (R := ℤ) n
    linear_combination -hsq + 6 * (n : ℤ) * hlin

/-- Counted with sign, the products $`j(k - j)` for integers between $`0` and {lean}`k` sum to
$`(k^3 - k) / 6`: six times
$`\sum_{0 \le j < k} j \cdot (k - j) - \sum_{k \le j < 0} j \cdot (k - j)` is $`k^3 - k` for every
$`k : \mathbb{Z}`. -/
theorem six_mul_sum_Ico_zero_mul_sub_sub_sum_Ico_zero_mul_sub (k : ℤ) :
    6 * (∑ j ∈ Ico 0 k, j * (k - j) - ∑ j ∈ Ico k 0, j * (k - j)) = k ^ 3 - k := by
  simp only [mul_sub, ← sq, sum_sub_distrib, ← sum_mul]
  linear_combination
    3 * k * two_mul_sum_Ico_zero_sub_sum_Ico_zero k -
      six_mul_sum_Ico_zero_sq_sub_sum_Ico_zero_sq k

/-- A window sum $`\sum_{j - L \le k < j + L} f k` is the sum of $`2 L` shifts of {lean}`f`: the
$`d`-th one reads {lean}`f` at $`j + d - L`, where this index is defined. -/
theorem sum_Ico_sub_add_eq_sum_range_indicator {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (L j : ℕ) :
    ∑ k ∈ Ico (j - L) (j + L), f k =
      ∑ d ∈ range (2 * L), {i | L ≤ i + d}.indicator (f ∘ fun i ↦ i + d - L) j := by
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Function.comp_apply]
  rw [← sum_filter]
  refine sum_nbij' (fun k ↦ k + L - j) (fun d ↦ j + d - L) (fun k hk ↦ ?_) (fun d hd ↦ ?_)
    (fun k hk ↦ ?_) (fun d hd ↦ ?_) fun k hk ↦ ?_
  all_goals simp only [mem_Ico, mem_filter, mem_range] at *
  all_goals first | omega | (congr 1; omega)

/-- Trapezoidal pairing on an integer interval $`a \le n`: multiplying $`g(j) \cdot g(j + 1)` over
$`j \in [a, n)` together with the two endpoint values {lean}`g a` and {lean}`g n` yields the square
of {lean}`∏ j ∈ Icc a n, g j`. -/
@[to_additive /-- Trapezoidal pairing on an integer interval $`a \le n`: summing $`g(j) + g(j + 1)`
over $`j \in [a, n)` together with the two endpoint values {lean}`g a` and {lean}`g n` yields
{lean}`2 • ∑ j ∈ Icc a n, g j`. -/]
theorem prod_Ico_mul_mul_endpoints {M : Type*} [CommMonoid M] (g : ℤ → M) {a n : ℤ}
    (han : a ≤ n) :
    (∏ j ∈ Ico a n, (g j * g (j + 1))) * g a * g n = (∏ j ∈ Icc a n, g j) ^ 2 := by
  have hshift : ∏ j ∈ Ico a n, g (j + 1) = ∏ j ∈ Ioc a n, g j := by
    rw [prod_Ico_add' (f := g), Ico_add_one_add_one_eq_Ioc]
  calc (∏ j ∈ Ico a n, (g j * g (j + 1))) * g a * g n
      = ((∏ j ∈ Ico a n, g j) * g n) * (g a * ∏ j ∈ Ico a n, g (j + 1)) := by
          rw [prod_mul_distrib]; ac_rfl
    _ = (∏ j ∈ Icc a n, g j) * ∏ j ∈ Icc a n, g j := by
          rw [prod_Ico_mul_eq_prod_Icc han, hshift, mul_prod_Ioc_eq_prod_Icc han]
    _ = (∏ j ∈ Icc a n, g j) ^ 2 := (pow_two _).symm

/-- A sum over {lean}`Finset.Icc 0 N` of a sequence vanishing at $`0` is its sum over
{lean}`Finset.Icc 1 N`. -/
theorem sum_Icc_zero_eq_sum_Icc_one {M : Type*} [AddCommMonoid M] {f : ℕ → M} (h0 : f 0 = 0)
    (N : ℕ) : ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons, h0, zero_add, ← Icc_add_one_left_eq_Ioc,
    zero_add]

/-- For naturals {lean}`N` and {lean}`K`, writing the weight $`\lfloor K N / n\rfloor` as the number
of $`1 \le j < K` with $`n \le K N / j` and swapping the sums:
$`\sum_{N < n \le K N} \lfloor K N / n\rfloor f(n) = \sum_{1 \le j < K} \sum_{N < n \le K N / j} f(n)`.
-/
theorem sum_Ioc_div_smul_eq_sum_Ico_sum_Ioc {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (N K : ℕ) :
    ∑ n ∈ Ioc N (K * N), (K * N / n) • f n = ∑ j ∈ Ico 1 K, ∑ n ∈ Ioc N (K * N / j), f n := by
  have hcard : ∀ n ∈ Ioc N (K * N), K * N / n = #{j ∈ Ico 1 K | n ≤ K * N / j} := by
    intro n hn
    obtain ⟨hNn, hnKN⟩ := mem_Ioc.mp hn
    have hn0 : 0 < n := (Nat.zero_le N).trans_lt hNn
    have hK : 0 < K := Nat.pos_of_ne_zero fun hK ↦ by rw [hK, zero_mul] at hnKN; omega
    have hlt : K * N / n < K :=
      (Nat.div_lt_iff_lt_mul hn0).mpr ((Nat.mul_lt_mul_left hK).mpr hNn)
    have hfilter : {j ∈ Ico 1 K | n ≤ K * N / j} = Icc 1 (K * N / n) := by
      ext j
      simp only [mem_filter, mem_Ico, mem_Icc]
      constructor
      · rintro ⟨⟨hj, -⟩, h⟩
        exact ⟨hj, (Nat.le_div_iff_mul_le hn0).mpr
          (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hj).mp h)⟩
      · rintro ⟨hj, h⟩
        exact ⟨⟨hj, h.trans_lt hlt⟩, (Nat.le_div_iff_mul_le hj).mpr
          (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hn0).mp h)⟩
    rw [hfilter, Nat.card_Icc, add_tsub_cancel_right]
  calc ∑ n ∈ Ioc N (K * N), (K * N / n) • f n
      = ∑ n ∈ Ioc N (K * N), ∑ j ∈ Ico 1 K, if n ≤ K * N / j then f n else 0 :=
        sum_congr rfl fun n hn ↦ by rw [hcard n hn, ← sum_filter, sum_const]
    _ = ∑ j ∈ Ico 1 K, ∑ n ∈ Ioc N (K * N), if n ≤ K * N / j then f n else 0 := sum_comm
    _ = ∑ j ∈ Ico 1 K, ∑ n ∈ Ioc N (K * N / j), f n := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← sum_filter]
        congr 1
        ext n
        simp only [mem_filter, mem_Ioc]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (Nat.div_le_self _ _)⟩, h.2⟩⟩

/-- For $`0 < n \le H`, the distances $`|n - n'|` with $`0 < n' \le H` lie in $`[0, H)` and each is
taken at most twice, so $`\sum_{0 < n' \le H} w(|n - n'|) \le 2 w(0) + 2 \sum_{1 \le k \le H} w(k)`
for $`w \ge 0`. -/
theorem sum_Ioc_dist_le {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] {w : ℕ → R}
    (hw : ∀ k, 0 ≤ w k) {n H : ℕ} (hn : n ∈ Ioc 0 H) :
    ∑ n' ∈ Ioc 0 H, w (Nat.dist n n') ≤ 2 * w 0 + 2 * ∑ k ∈ Icc 1 H, w k := by
  have hmaps : ∀ n' ∈ Ioc 0 H, Nat.dist n n' ∈ insert 0 (Icc 1 H) := by
    intro n' hn'
    simp only [mem_Ioc] at hn hn'
    simp only [mem_insert, mem_Icc, Nat.dist]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps, ← mul_add, ← sum_insert (by simp), mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_congr rfl fun n' hn' ↦ by rw [(mem_filter.1 hn').2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw k)
  have hcard : {n' ∈ Ioc 0 H | Nat.dist n n' = k}.card ≤ ({n + k, n - k} : Finset ℕ).card :=
    card_le_card fun n' hn' ↦ by
      obtain ⟨-, hk⟩ := mem_filter.1 hn'
      unfold Nat.dist at hk
      simp only [mem_insert, mem_singleton]
      omega
  simpa using Nat.mono_cast (α := R) (hcard.trans card_le_two)

/-- For integers $`a \le c \le b` and any {lean}`AddCommGroupWithOne R`, the threshold indicators
$`\text{if } t \le c \text{ then } 1 \text{ else } 0` over $`t \in (a, b]` sum to $`(c : R) - a`. -/
theorem sum_Ioc_ite_le_eq_sub {R : Type*} [AddCommGroupWithOne R] {a b c : ℤ}
    (ha : a ≤ c) (hb : c ≤ b) :
    ∑ t ∈ Finset.Ioc a b, (if t ≤ c then (1 : R) else 0) = (c : R) - a := by
  rw [Finset.sum_boole, Finset.Ioc_filter_le_of_le_right hb, ← Int.cast_natCast,
    Int.card_Ioc, Int.toNat_of_nonneg (sub_nonneg.2 ha), Int.cast_sub]

/-- For $`a \le b \le c` in a locally finite linear order, the product over {lean}`Ioc a b` times
the product over {lean}`Ioc b c` is the product over {lean}`Ioc a c`. This is
{name}`Finset.prod_Ioc_consecutive` with any such order, for instance $`\mathbb{Z}`, in place of
$`\mathbb{N}`. -/
@[to_additive /-- For $`a \le b \le c` in a locally finite linear order, the sum over
{lean}`Ioc a b` plus the sum over {lean}`Ioc b c` is the sum over {lean}`Ioc a c`. This is
{name}`Finset.sum_Ioc_consecutive` with any such order, for instance $`\mathbb{Z}`, in place of
$`\mathbb{N}`. -/]
theorem prod_Ioc_consecutive' {ι M : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] [CommMonoid M]
    (f : ι → M) {a b c : ι} (hab : a ≤ b) (hbc : b ≤ c) :
    (∏ i ∈ Ioc a b, f i) * ∏ i ∈ Ioc b c, f i = ∏ i ∈ Ioc a c, f i := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, prod_union (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- Splitting off the bottom factor of a product over {lean}`Icc a (b + 1)` in $`\mathbb{N}` and
shifting the rest: $`\prod_{a \le k \le b + 1} f(k) = f(a) \cdot \prod_{a \le k \le b} f(k + 1)`. -/
@[to_additive /-- Splitting off the bottom term of a sum over {lean}`Icc a (b + 1)` in $`\mathbb{N}`
and shifting the rest: $`\sum_{a \le k \le b + 1} f k = f a + \sum_{a \le k \le b} f (k + 1)`. -/]
theorem prod_Icc_succ_bot {M : Type*} [CommMonoid M] {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → M) :
    ∏ k ∈ Icc a (b + 1), f k = f a * ∏ k ∈ Icc a b, f (k + 1) := by
  rw [← Ico_add_one_right_eq_Icc, prod_eq_prod_Ico_succ_bot (by omega),
    ← Ico_add_one_right_eq_Icc, prod_Ico_add']

/-- For $`a \le b \le c`, the product over $`(a, b]` times the product over $`(b, c]` is the product
over $`(a, c]`. -/
@[to_additive /-- For $`a \le b \le c`, the sum over $`(a, b]` plus the sum over $`(b, c]` is the
sum over $`(a, c]`. -/]
theorem prod_Ioc_mul_prod_Ioc {α M : Type*} [LinearOrder α] [LocallyFiniteOrder α] [CommMonoid M]
    (f : α → M) {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) :
    (∏ k ∈ Ioc a b, f k) * ∏ k ∈ Ioc b c, f k = ∏ k ∈ Ioc a c, f k := by
  rw [← prod_union (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc hab hbc]

/-- *Telescoping over an integer interval.* For $`a \le b`, the backward differences
$`x(j) - x(j - 1)` over $`a < j \le b` add up to {lean}`x b - x a`. -/
theorem sum_Ioc_sub_sub_one {G : Type*} [AddCommGroup G] (x : ℤ → G) {a b : ℤ} (h : a ≤ b) :
    ∑ j ∈ Ioc a b, (x j - x (j - 1)) = x b - x a := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one hab, sum_insert (by simp), ih, add_sub_cancel_right,
      sub_add_sub_cancel]

/-- Summing the increments of {lean}`x` over $`(k, n]` for as long as {lean}`P` has held at every
index from {lean}`k` on telescopes to {lean}`x m - x k`, where {lean}`m` is the first index from
{lean}`k` on at which {lean}`P` fails, or {lean}`n` if there is none. -/
theorem sum_Ioc_ite_forall_Ico_eq_sub {G : Type*} [AddCommGroup G] (x : ℤ → G) (P : ℤ → Prop)
    [DecidablePred P] {k m n : ℤ} (hm : m ∈ Icc k n) (hP : ∀ i ∈ Ico k m, P i)
    (hPm : m < n → ¬ P m) :
    ∑ j ∈ Ioc k n, (if ∀ i ∈ Ico k j, P i then x j - x (j - 1) else 0) = x m - x k := by
  rw [mem_Icc] at hm
  -- Split `(k, n]` at `m`: on `(k, m]` the predicate has held throughout, so the sum telescopes;
  -- on `(m, n]` it has failed at `m`, so every term vanishes.
  rw [← Ioc_union_Ioc_eq_Ioc hm.1 hm.2, sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
    ← sum_Ioc_sub_sub_one x hm.1, ← add_zero (∑ j ∈ Ioc k m, (x j - x (j - 1)))]
  congr 1
  · refine sum_congr rfl fun j hj ↦ ite_eq_left fun i hi ↦ hP i ?_
    simp only [mem_Ioc, mem_Ico] at hj hi ⊢
    omega
  · refine sum_eq_zero fun j hj ↦ ite_eq_right fun h ↦ ?_
    rw [mem_Ioc] at hj
    exact hPm (by omega) (h m (mem_Ico.2 ⟨hm.1, hj.1⟩))

/-- Summing the backward differences $`x(j) - x(j - 1)` over $`a < j \le b`, cut off after time
{lean}`k`, telescopes to $`x(m) - x(a)`, where $`m = \max(a, \min(k, b))` is {lean}`k` clamped to
$`[a, b]` (and $`m = a` when the interval is empty). -/
theorem sum_Ioc_ite_le_sub_sub_one {G : Type*} [AddCommGroup G] (x : ℤ → G) (a b k : ℤ) :
    ∑ j ∈ Ioc a b, (if j ≤ k then x j - x (j - 1) else 0) = x (max a (min k b)) - x a := by
  rw [← sum_filter]
  have hfilter : (Ioc a b).filter (· ≤ k) = Ioc a (max a (min k b)) := by
    ext j
    simp only [mem_filter, mem_Ioc]
    omega
  rw [hfilter, sum_Ioc_sub_sub_one x (le_max_left _ _)]

/-- The product over {forward_lean}`Icc (-(N + 1)) (N + 1)` is the product over
{forward_lean}`Icc (-N) N` times the two new factors. This is
{name (scope := "Mathlib.Algebra.BigOperators.Group.Finset.Interval")}`Finset.prod_Icc_succ_eq_mul_endpoints`
for a commutative monoid. -/
@[to_additive /-- The sum over {forward_lean}`Icc (-(N + 1)) (N + 1)` is the sum over
{forward_lean}`Icc (-N) N` plus the two new terms. This is
{name (scope := "Mathlib.Algebra.BigOperators.Group.Finset.Interval")}`Finset.sum_Icc_succ_eq_add_endpoints`
for an additive commutative monoid. -/]
theorem prod_Icc_neg_natCast_succ {M : Type*} [CommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), f n =
      (∏ n ∈ Icc (-(N : ℤ)) N, f n) * (f (-((N : ℤ) + 1)) * f ((N : ℤ) + 1)) := by
  rw [Icc_succ_succ, prod_union (by simp), prod_pair (by omega)]

/-- The product over {lean}`Icc (1 - (N + 1)) (N + 1)` is the product over {lean}`Icc (1 - N) N`
times the two new factors {lean}`f (-N)` and {lean}`f (N + 1)`. -/
@[to_additive /-- The sum over {lean}`Icc (1 - (N + 1)) (N + 1)` is the sum over
{lean}`Icc (1 - N) N` plus the two new terms {lean}`f (-N)` and {lean}`f (N + 1)`. -/]
theorem prod_Icc_one_sub_natCast_succ {M : Type*} [CommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (1 - ((N : ℤ) + 1)) ((N : ℤ) + 1), f n =
      (∏ n ∈ Icc (1 - (N : ℤ)) N, f n) * (f (-(N : ℤ)) * f ((N : ℤ) + 1)) := by
  have h : Icc (1 - ((N : ℤ) + 1)) ((N : ℤ) + 1) =
      Icc (1 - (N : ℤ)) N ∪ {-(N : ℤ), (N : ℤ) + 1} := by
    ext n
    simp only [mem_Icc, mem_union, mem_insert, mem_singleton]
    omega
  rw [h, prod_union (by simp [disjoint_left]; omega), prod_pair (by omega)]

/-- The product over the symmetric interval {forward_lean}`Icc (-N) N` is {lean}`f 0` times the
product of the pairs $`f(-(k + 1)) \cdot f(k + 1)` over $`k < N`. -/
@[to_additive /-- The sum over the symmetric interval {forward_lean}`Icc (-N) N` is {lean}`f 0` plus
the sum of the pairs $`f(-(k + 1)) + f(k + 1)` over $`k < N`. -/]
theorem prod_Icc_neg_natCast_eq_mul_prod_range {M : Type*} [CommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (-(N : ℤ)) N, f n =
      f 0 * ∏ k ∈ range N, (f (-((k : ℤ) + 1)) * f ((k : ℤ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.cast_succ, prod_Icc_neg_natCast_succ, ih, prod_range_succ, mul_assoc]

/-- The product over the interval {lean}`Icc (1 - N) N` is the product of the pairs
$`f(-k) \cdot f(k + 1)` over $`k < N`. -/
@[to_additive /-- The sum over the interval {lean}`Icc (1 - N) N` is the sum of the pairs
$`f(-k) + f(k + 1)` over $`k < N`. -/]
theorem prod_Icc_one_sub_natCast_eq_prod_range {M : Type*} [CommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (1 - (N : ℤ)) N, f n = ∏ k ∈ range N, (f (-(k : ℤ)) * f ((k : ℤ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.cast_succ, prod_Icc_one_sub_natCast_succ, ih, prod_range_succ]

/-- The product over {forward_lean}`Icc (-N) N` is {lean}`f (-N)` times the product over
{lean}`Icc (1 - N) N`. -/
@[to_additive /-- The sum over {forward_lean}`Icc (-N) N` is {lean}`f (-N)` plus the sum over
{lean}`Icc (1 - N) N`. -/]
theorem prod_Icc_neg_natCast_eq_mul_prod_Icc_one_sub {M : Type*} [CommMonoid M] (f : ℤ → M)
    (N : ℕ) :
    ∏ n ∈ Icc (-(N : ℤ)) N, f n = f (-(N : ℤ)) * ∏ n ∈ Icc (1 - (N : ℤ)) N, f n := by
  have h : Icc (-(N : ℤ)) N = insert (-(N : ℤ)) (Icc (1 - (N : ℤ)) N) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  rw [h, prod_insert (by simp only [mem_Icc]; omega)]

end Finset

namespace Nat

/-- The first {lean}`z` odd numbers, written using natural subtraction, sum to $`z^2`. -/
theorem sum_Icc_one_two_mul_sub_one (z : ℕ) :
    ∑ j ∈ Finset.Icc 1 z, (2 * j - 1) = z ^ 2 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  calc
    _ = ∑ j ∈ Finset.range z, (0 + 2 * j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by omega
    _ = z ^ 2 := by simpa only [zero_add, pow_two] using Finset.sum_range_add_two_mul 0 z

/-- The dyadic block $`[2^k, 2^{k+1})` has $`2^k` elements. -/
theorem card_Ico_two_pow (k : ℕ) : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
  rw [Nat.card_Ico, pow_succ]
  omega

end Nat
