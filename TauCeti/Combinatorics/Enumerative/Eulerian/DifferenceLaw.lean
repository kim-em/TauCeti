/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Enumerative.Eulerian
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.WeightedVariance
import TauCeti.Combinatorics.Enumerative.Eulerian.Moments
import TauCeti.Combinatorics.Enumerative.Eulerian.RealRooted
import scripts.DocRoles

set_option doc.verso true

/-!
# The Eulerian difference law

Write $`A(n, q)` for {forward_lean}`TauCeti.eulerianNumber n q`. The _Eulerian descent law_
$`\alpha_q` = {forward_lean}`TauCeti.eulerianDescentLaw n q` is $`A(n, q) / n!` for $`0 \le q < n`
and $`0` for every other integer $`q`: for $`n \ge 1` it is the law of the descent number of a
uniformly random permutation of {forward_lean}`Fin n`. The _Eulerian difference law_ is

  $`\beta_j` = {forward_lean}`TauCeti.eulerianDifferenceLaw n j`
  $`= \sum_q \alpha_q \alpha_{q - j}`, for $`j \in \mathbb{Z}`,

the law of the difference of two independent descent numbers. Up to the factor $`N^2`, it is the
multiplicity profile of the weights of $`\operatorname{End}(V)` when the weights of $`V` are the
descent numbers with multiplicities $`d\, A(n, q)` and $`N = n!\, d`; Lawrence–Sawin and
Lawrence–Venkatesh pass to this normalized profile to compare adjoint Hodge numbers with the
dimension of a period domain.

This file proves that $`\beta` is a finitely supported probability law on $`\mathbb{Z}`, symmetric
about $`0`, that it is the self-convolution of $`\alpha` read at $`n - 1 + j` (by the symmetry of
the Eulerian rows), and that for $`n \ge 2` it has mean $`0` and second moment $`(n + 1) / 6`, twice
the variance of the descent number. For $`n \ge 1`, up to the factor $`n!^2`, the masses of $`\beta`
are the coefficients of $`G_n^2`, the square of the Eulerian polynomial
{forward_lean}`Gₙ = TauCeti.eulerianPolynomial n`; since $`G_n` has only real negative roots,
$`G_n^2` is a normal polynomial, and so $`\beta` is log-concave. The second moment and log-concavity
together bound the central mass $`\beta_0`.

## Main definitions

* {forward}`TauCeti.eulerianDescentLaw` — the normalized Eulerian row $`\alpha`, as a function on
  $`\mathbb{Z}`.
* {forward}`TauCeti.eulerianDifferenceLaw` — the Eulerian difference law $`\beta`.

## Main results

* {forward}`TauCeti.sum_range_eulerianDescentLaw` — for $`n \ge 1`, $`\sum_{q < n} \alpha_q = 1`.
* {forward}`TauCeti.eulerianDescentLaw_natCast` — for $`n \ge 1`, $`\alpha_q = A(n, q) / n!` at
  every natural $`q`.
* {forward}`TauCeti.eulerianDescentLaw_sub_one_sub` — row symmetry $`\alpha_{n - 1 - k} = \alpha_k`.
* {forward}`TauCeti.eulerianDifferenceLaw_eq_sum_filter` — $`\beta_j` is the sum of
  $`\alpha_q \alpha_r` over the pairs $`q, r < n` with $`q - r = j`.
* {forward}`TauCeti.eulerianDifferenceLaw_eq_sum_mul_sub_one_add_sub` — the convolution form
  $`\beta_j = \sum_q \alpha_q \alpha_{n - 1 + j - q}`.
* {forward}`TauCeti.eulerianDescentLaw_pos_iff` — $`\alpha_k > 0` if and only if $`0 \le k < n`.
* {forward}`TauCeti.eulerianDifferenceLaw_eq_zero_of_le_natAbs` — $`\beta_j = 0` for $`|j| \ge n`.
* {forward}`TauCeti.eulerianDifferenceLaw_pos_iff` — $`\beta_j > 0` if and only if $`|j| < n`.
* {forward}`TauCeti.eulerianDifferenceLaw_nonneg`, {forward}`TauCeti.eulerianDifferenceLaw_neg` —
  nonnegativity and the symmetry $`\beta_{-j} = \beta_j`.
* {forward}`TauCeti.sum_Ioo_mul_eulerianDifferenceLaw` — the expectation of $`f` under $`\beta` is
  the expectation of $`f(q - r)` under the product law $`\alpha \otimes \alpha`.
* {forward}`TauCeti.sum_Ioo_eulerianDifferenceLaw` — for $`n \ge 1`, $`\sum_{|j| < n} \beta_j = 1`.
* {forward}`TauCeti.eulerianDifferenceLaw_zero` — the central mass
  $`\beta_0 = \sum_q (A(n, q) / n!)^2`.
* {forward}`TauCeti.factorial_mul_sq_mul_eulerianDifferenceLaw` — $`N^2 \beta_j` is the multiplicity
  of the weight $`j` in $`\operatorname{End}(V)` for the multiplicities $`d\, A(n, q)`, where
  $`N = n!\, d`.
* {forward}`TauCeti.sum_Ioo_intCast_mul_eulerianDifferenceLaw_eq_zero` — $`\beta` has mean $`0`.
* {forward}`TauCeti.sum_Ioo_sq_mul_eulerianDifferenceLaw` — for $`n \ge 2`,
  $`\sum_j j^2 \beta_j = (n + 1) / 6`.
* {forward}`TauCeti.sum_Ioo_mul_eulerianDifferenceLaw_eq_add_two_mul` — for an even $`f`,
  $`\sum_{|j| < n} f(j) \beta_j = f(0) \beta_0 + 2 \sum_{1 \le j < n} f(j) \beta_j`.
* {forward}`TauCeti.coeff_eulerianPolynomial_sq` — for $`n \ge 1`, the coefficient of $`X^k` in
  $`G_n^2` is $`n!^2 \beta_{k + 1 - n}`.
* {forward}`TauCeti.eulerianDifferenceLaw_mul_eulerianDifferenceLaw_add_one_le`,
  {forward}`TauCeti.eulerianDifferenceLaw_mul_eulerianDifferenceLaw_add_two_le_sq` — log-concavity,
  $`\beta_i \beta_{j + 1} \le \beta_{i + 1} \beta_j` for $`i \le j` and
  $`\beta_j \beta_{j + 2} \le \beta_{j + 1}^2`.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Annals of Mathematics 202 (2025), Appendix A, Lemmas A.1–A.3.
* Brian Lawrence and Akshay Venkatesh, _Diophantine problems and p-adic period mappings_,
  Inventiones Mathematicae 221 (2020), §10.2, (10.7), (10.9) and (10.10).
-/

public section

open Finset

namespace TauCeti

/-! ### The Eulerian descent law -/

/-- The Eulerian descent law $`\alpha_k = A(n, k) / n!` for $`0 \le k < n`, extended by $`0` to
every other integer {lean}`k`. For $`n \ge 1` it is the law of the descent number of a uniformly
random permutation of {lean}`Fin n`; for $`n = 0` it is identically $`0`. -/
noncomputable def eulerianDescentLaw (n : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k < n then eulerianNumber n k.toNat / n.factorial else 0

/-- Defining equation for {name}`TauCeti.eulerianDescentLaw`. -/
theorem eulerianDescentLaw_def (n : ℕ) (k : ℤ) :
    eulerianDescentLaw n k =
      if 0 ≤ k ∧ k < n then (eulerianNumber n k.toNat : ℝ) / n.factorial else 0 := (rfl)

/-- On its support $`0 \le q < n`, the descent law is $`A(n, q) / n!`. -/
theorem eulerianDescentLaw_natCast_of_lt {n q : ℕ} (hq : q < n) :
    eulerianDescentLaw n q = eulerianNumber n q / n.factorial := by
  rw [eulerianDescentLaw_def, ite_eq_left ⟨Int.natCast_nonneg q, by exact_mod_cast hq⟩,
    Int.toNat_natCast]

/-- The descent law vanishes at negative integers. -/
theorem eulerianDescentLaw_eq_zero_of_neg {n : ℕ} {k : ℤ} (hk : k < 0) :
    eulerianDescentLaw n k = 0 := by
  rw [eulerianDescentLaw_def, ite_eq_right fun h => (h.1.trans_lt hk).false]

/-- The descent law vanishes at integers $`k \ge n`. -/
theorem eulerianDescentLaw_eq_zero_of_le {n : ℕ} {k : ℤ} (hk : n ≤ k) :
    eulerianDescentLaw n k = 0 := by
  rw [eulerianDescentLaw_def, ite_eq_right fun h => (h.2.trans_le hk).false]

/-- For $`n \ge 1` the descent law at a natural number {lean}`q` is $`A(n, q) / n!`; both sides
vanish for $`q \ge n`. -/
theorem eulerianDescentLaw_natCast {n : ℕ} (hn : 0 < n) (q : ℕ) :
    eulerianDescentLaw n q = eulerianNumber n q / n.factorial := by
  rcases lt_or_ge q n with hq | hq
  · exact eulerianDescentLaw_natCast_of_lt hq
  · rw [eulerianDescentLaw_eq_zero_of_le (by exact_mod_cast hq), eulerianNumber_eq_zero_of_le hn hq,
      Nat.cast_zero, zero_div]

/-- The descent law is nonnegative. -/
theorem eulerianDescentLaw_nonneg (n : ℕ) (k : ℤ) : 0 ≤ eulerianDescentLaw n k := by
  rw [eulerianDescentLaw_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- The descent law is positive exactly on its support $`0 \le k < n`. -/
@[simp]
theorem eulerianDescentLaw_pos_iff {n : ℕ} {k : ℤ} :
    0 < eulerianDescentLaw n k ↔ 0 ≤ k ∧ k < n := by
  rw [eulerianDescentLaw_def]
  split_ifs with hk
  · exact iff_of_true (div_pos (Nat.cast_pos.2 (eulerianNumber_pos_of_lt (by omega)))
      (by positivity)) hk
  · exact iff_of_false (lt_irrefl 0) hk

/-- The descent law vanishes exactly off its support $`0 \le k < n`. -/
@[simp]
theorem eulerianDescentLaw_eq_zero_iff {n : ℕ} {k : ℤ} :
    eulerianDescentLaw n k = 0 ↔ k < 0 ∨ n ≤ k := by
  rw [eq_comm, ← (eulerianDescentLaw_nonneg n k).not_lt_iff_eq, eulerianDescentLaw_pos_iff]
  omega

/-- For $`n \ge 1` the descent law is a probability law: $`\sum_{q < n} \alpha_q = 1`. -/
theorem sum_range_eulerianDescentLaw {n : ℕ} (hn : 0 < n) :
    ∑ q ∈ range n, eulerianDescentLaw n q = 1 := by
  rw [sum_congr rfl fun q hq => eulerianDescentLaw_natCast_of_lt (mem_range.1 hq), ← sum_div,
    ← Nat.cast_sum, sum_range_eulerianNumber_of_pos hn]
  exact div_self (by positivity)

/-- Row symmetry of the descent law: $`\alpha_{n - 1 - k} = \alpha_k` for every integer {lean}`k`.
-/
@[simp]
theorem eulerianDescentLaw_sub_one_sub (n : ℕ) (k : ℤ) :
    eulerianDescentLaw n (n - 1 - k) = eulerianDescentLaw n k := by
  by_cases hk : 0 ≤ k ∧ k < n
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk.1
    have hq : q < n := by exact_mod_cast hk.2
    have hcast : ((n : ℤ) - 1 - q) = ((n - 1 - q : ℕ) : ℤ) := by omega
    rw [hcast, eulerianDescentLaw_natCast_of_lt (by omega), eulerianDescentLaw_natCast_of_lt hq,
      eulerianNumber_symm hq]
  · rw [eulerianDescentLaw_def, eulerianDescentLaw_def, ite_eq_right hk, ite_eq_right (by omega)]

/-! ### The Eulerian difference law -/

/-- The Eulerian difference law $`\beta_j = \sum_q \alpha_q \alpha_{q - j}`, where $`\alpha` is the
Eulerian descent law {lean}`TauCeti.eulerianDescentLaw n`. For $`n \ge 1` it is the law of the
difference of two independent descent numbers of uniformly random permutations of {lean}`Fin n`. -/
noncomputable def eulerianDifferenceLaw (n : ℕ) (j : ℤ) : ℝ :=
  ∑ q ∈ range n, eulerianDescentLaw n q * eulerianDescentLaw n (q - j)

/-- Defining equation for {name}`TauCeti.eulerianDifferenceLaw`. -/
theorem eulerianDifferenceLaw_def (n : ℕ) (j : ℤ) :
    eulerianDifferenceLaw n j =
      ∑ q ∈ range n, eulerianDescentLaw n q * eulerianDescentLaw n (q - j) := (rfl)

/-- Summing $`c \alpha_r` over the $`r < n` with $`q - r = j` picks out the single term
$`r = q - j`. -/
private theorem sum_filter_sub_eq_mul_eulerianDescentLaw (n q : ℕ) (j : ℤ) (c : ℝ) :
    ∑ r ∈ range n with (q : ℤ) - (r : ℕ) = j, c * eulerianDescentLaw n r =
      c * eulerianDescentLaw n (q - j) := by
  rw [sum_filter]
  by_cases hqj : 0 ≤ (q : ℤ) - j
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hqj
    have hiff : ∀ r : ℕ, (q : ℤ) - r = j ↔ r = m := fun r => by omega
    simp_rw [hiff, hm, sum_ite_eq', mem_range]
    split_ifs with hmn
    · rfl
    · rw [eulerianDescentLaw_eq_zero_of_le (by exact_mod_cast not_lt.1 hmn), mul_zero]
  · rw [eulerianDescentLaw_eq_zero_of_neg (not_le.1 hqj), mul_zero]
    exact sum_eq_zero fun r _ => ite_eq_right (by omega)

/-- The difference law as a sum over pairs: $`\beta_j` is the sum of $`\alpha_q \alpha_r` over the
pairs $`q, r < n` with $`q - r = j`. -/
theorem eulerianDifferenceLaw_eq_sum_filter (n : ℕ) (j : ℤ) :
    eulerianDifferenceLaw n j = ∑ q ∈ range n, ∑ r ∈ range n with (q : ℤ) - (r : ℕ) = j,
      eulerianDescentLaw n q * eulerianDescentLaw n r := by
  rw [eulerianDifferenceLaw_def]
  exact sum_congr rfl fun q _ => (sum_filter_sub_eq_mul_eulerianDescentLaw n q j _).symm

/-- The central mass of the difference law is the sum of the squared masses of the descent law,
$`\beta_0 = \sum_{q < n} (A(n, q) / n!)^2`; for $`n \ge 1` this is the collision probability of the
descent number. -/
theorem eulerianDifferenceLaw_zero (n : ℕ) :
    eulerianDifferenceLaw n 0 = ∑ q ∈ range n, ((eulerianNumber n q : ℝ) / n.factorial) ^ 2 := by
  rw [eulerianDifferenceLaw_def]
  refine sum_congr rfl fun q hq => ?_
  rw [sub_zero, eulerianDescentLaw_natCast_of_lt (mem_range.1 hq), sq]

/-- The convolution form of the difference law: by row symmetry,
$`\beta_j = \sum_q \alpha_q \alpha_{n - 1 + j - q}`, the self-convolution of $`\alpha` read at
$`n - 1 + j`. -/
theorem eulerianDifferenceLaw_eq_sum_mul_sub_one_add_sub (n : ℕ) (j : ℤ) :
    eulerianDifferenceLaw n j =
      ∑ q ∈ range n, eulerianDescentLaw n q * eulerianDescentLaw n (n - 1 + j - q) := by
  rw [eulerianDifferenceLaw_def]
  refine sum_congr rfl fun q _ => ?_
  rw [← eulerianDescentLaw_sub_one_sub n (q - j)]
  congr 2
  ring

/-- The difference law is nonnegative. -/
theorem eulerianDifferenceLaw_nonneg (n : ℕ) (j : ℤ) : 0 ≤ eulerianDifferenceLaw n j :=
  sum_nonneg fun _ _ => mul_nonneg (eulerianDescentLaw_nonneg _ _) (eulerianDescentLaw_nonneg _ _)

/-- The difference law is supported on $`|j| < n`. -/
theorem eulerianDifferenceLaw_eq_zero_of_le_natAbs {n : ℕ} {j : ℤ} (hj : n ≤ j.natAbs) :
    eulerianDifferenceLaw n j = 0 := by
  rw [eulerianDifferenceLaw_eq_sum_filter]
  refine sum_eq_zero fun q hq => sum_eq_zero fun r hr => ?_
  rw [mem_filter, mem_range] at hr
  rw [mem_range] at hq
  omega

/-- The difference law is positive exactly on its support $`|j| < n`: the pair
{forward_lean}`q = max j 0`, $`r = q - j` contributes a positive term. -/
@[simp]
theorem eulerianDifferenceLaw_pos_iff {n : ℕ} {j : ℤ} :
    0 < eulerianDifferenceLaw n j ↔ j.natAbs < n := by
  refine ⟨fun h => not_le.1 fun hj => h.ne' (eulerianDifferenceLaw_eq_zero_of_le_natAbs hj),
    fun hj => ?_⟩
  rw [eulerianDifferenceLaw_def]
  refine sum_pos' (fun _ _ => mul_nonneg (eulerianDescentLaw_nonneg _ _)
    (eulerianDescentLaw_nonneg _ _)) ⟨j.toNat, mem_range.2 (by omega), ?_⟩
  exact mul_pos (eulerianDescentLaw_pos_iff.2 (by omega)) (eulerianDescentLaw_pos_iff.2 (by omega))

/-- The difference law vanishes exactly off its support $`|j| < n`. -/
@[simp]
theorem eulerianDifferenceLaw_eq_zero_iff {n : ℕ} {j : ℤ} :
    eulerianDifferenceLaw n j = 0 ↔ n ≤ j.natAbs := by
  rw [eq_comm, ← (eulerianDifferenceLaw_nonneg n j).not_lt_iff_eq, eulerianDifferenceLaw_pos_iff,
    not_lt]

/-- The difference law is symmetric: $`\beta_{-j} = \beta_j`. -/
@[simp]
theorem eulerianDifferenceLaw_neg (n : ℕ) (j : ℤ) :
    eulerianDifferenceLaw n (-j) = eulerianDifferenceLaw n j := by
  rw [eulerianDifferenceLaw_eq_sum_filter, eulerianDifferenceLaw_eq_sum_filter]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  split_ifs <;> first | omega | ring

/-- The expectation of {lean}`f` under the difference law is the expectation of $`f(q - r)` under
the product law $`\alpha \otimes \alpha`. -/
theorem sum_Ioo_mul_eulerianDifferenceLaw (n : ℕ) (f : ℤ → ℝ) :
    ∑ j ∈ Ioo (-(n : ℤ)) n, f j * eulerianDifferenceLaw n j =
      ∑ q ∈ range n, ∑ r ∈ range n,
        f (q - r) * (eulerianDescentLaw n q * eulerianDescentLaw n r) := by
  simp_rw [eulerianDifferenceLaw_eq_sum_filter, mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hq hr
  rw [sum_ite_eq, ite_eq_left (by rw [mem_Ioo]; omega)]

/-- For $`n \ge 1` the difference law is a probability law: $`\sum_{|j| < n} \beta_j = 1`. -/
theorem sum_Ioo_eulerianDifferenceLaw {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Ioo (-(n : ℤ)) n, eulerianDifferenceLaw n j = 1 := by
  simpa [← mul_sum, ← sum_mul, sum_range_eulerianDescentLaw hn] using
    sum_Ioo_mul_eulerianDifferenceLaw n fun _ => 1

/-- Up to the factor $`N^2`, the difference law is the multiplicity profile of the weights of
$`\operatorname{End}(V)`: if $`V` has the weight $`q` with multiplicity $`d\, A(n, q)` for $`q < n`,
so that $`\dim V = N = n!\, d`, then $`N^2 \beta_j` is the number of pairs of basis weights
$`(q, r)` with $`q - r = j`, counted with multiplicity. -/
theorem factorial_mul_sq_mul_eulerianDifferenceLaw (n d : ℕ) (j : ℤ) :
    ((n.factorial * d : ℕ) : ℝ) ^ 2 * eulerianDifferenceLaw n j =
      ((∑ q ∈ range n, ∑ r ∈ range n with (q : ℤ) - (r : ℕ) = j,
        d * eulerianNumber n q * (d * eulerianNumber n r) : ℕ) : ℝ) := by
  rw [eulerianDifferenceLaw_eq_sum_filter, mul_sum]
  push_cast
  refine sum_congr rfl fun q hq => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_filter, mem_range] at hr
  rw [eulerianDescentLaw_natCast_of_lt (mem_range.1 hq), eulerianDescentLaw_natCast_of_lt hr.1]
  field_simp

/-- The difference law has mean $`0`. -/
theorem sum_Ioo_intCast_mul_eulerianDifferenceLaw_eq_zero (n : ℕ) :
    ∑ j ∈ Ioo (-(n : ℤ)) n, (j : ℝ) * eulerianDifferenceLaw n j = 0 := by
  rw [sum_Ioo_mul_eulerianDifferenceLaw]
  have hswap := sum_comm (s := range n) (t := range n)
    (f := fun q r : ℕ => (((q : ℤ) - r : ℤ) : ℝ) *
      (eulerianDescentLaw n q * eulerianDescentLaw n r))
  have hneg : ∑ q ∈ range n, ∑ r ∈ range n, (((r : ℤ) - q : ℤ) : ℝ) *
      (eulerianDescentLaw n r * eulerianDescentLaw n q) =
      -∑ q ∈ range n, ∑ r ∈ range n, (((q : ℤ) - r : ℤ) : ℝ) *
        (eulerianDescentLaw n q * eulerianDescentLaw n r) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun r _ => ?_
    push_cast
    ring
  linarith

/-- For $`n \ge 2` the difference law has second moment $`\sum_j j^2 \beta_j = (n + 1) / 6`: twice
the variance $`(n + 1) / 12` of the descent number. -/
theorem sum_Ioo_sq_mul_eulerianDifferenceLaw {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Ioo (-(n : ℤ)) n, (j : ℝ) ^ 2 * eulerianDifferenceLaw n j = (n + 1) / 6 := by
  have hpos : 0 < n := by omega
  have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
  -- Centre the descent number: `y q = 2 q - (n - 1)`, so that `q - r = (y q - y r) / 2`.
  set y : ℕ → ℝ := fun q => 2 * q - (n - 1) with hy
  set α : ℕ → ℝ := fun q => eulerianDescentLaw n q with hα
  have hαsum (g : ℕ → ℝ) :
      ∑ q ∈ range n, g q * α q = (∑ q ∈ range n, g q * eulerianNumber n q) / n.factorial := by
    rw [sum_div]
    exact sum_congr rfl fun q hq => by
      simp only [hα]
      rw [eulerianDescentLaw_natCast_of_lt (mem_range.1 hq), mul_div_assoc]
  have h0 : ∑ q ∈ range n, α q = 1 := sum_range_eulerianDescentLaw hpos
  -- The centred descent number has mean `0` and second moment `(n + 1) / 3`.
  have h1 : ∑ q ∈ range n, y q * α q = 0 := by
    have hmean := two_mul_sum_range_mul_eulerianNumber (R := ℝ) hpos
    have hrow : ∑ q ∈ range n, (eulerianNumber n q : ℝ) = n.factorial := by
      rw [← Nat.cast_sum, sum_range_eulerianNumber_of_pos hpos]
    rw [hαsum, div_eq_zero_iff, hy]
    left
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hrow, hmean]
    ring
  have h2 : ∑ q ∈ range n, y q ^ 2 * α q = (n + 1) / 3 := by
    rw [hαsum, div_eq_iff hfact]
    linear_combination
      (1 / 3) * three_mul_sum_range_two_mul_sub_sub_one_sq_mul_eulerianNumber (R := ℝ) hn
  -- The second moment of `q - r = (y q - y r) / 2` under `α ⊗ α` is half the variance of `y`.
  have hexpand : ∑ q ∈ range n, ∑ r ∈ range n, (((q : ℤ) - r : ℤ) : ℝ) ^ 2 * (α q * α r) =
      (1 / 4 : ℝ) * ∑ q ∈ range n, ∑ r ∈ range n,
        (α q * α r) • (y q * y q - y q * y r - y r * y q + y r * y r) := by
    simp only [mul_sum, smul_eq_mul, hy]
    exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by push_cast; ring
  have hcross : ∑ q ∈ range n, ∑ r ∈ range n, (α q * α r) • (y q * y r) =
      (∑ q ∈ range n, y q * α q) * ∑ q ∈ range n, y q * α q := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by rw [smul_eq_mul]; ring
  have hdefect := sum_sum_mul_smul_sub_sub_add_eq (range n) h0 fun q r => y q * y r
  beta_reduce at hdefect
  rw [sum_Ioo_mul_eulerianDifferenceLaw, hexpand, hdefect, hcross, h1]
  simp only [smul_eq_mul, ← sq, mul_comm (α _), h2]
  ring

/-- A sum against the difference law of an even function folds onto the nonnegative half of the
support: $`\sum_{|j| < n} f(j) \beta_j = f(0) \beta_0 + 2 \sum_{1 \le j < n} f(j) \beta_j`. -/
theorem sum_Ioo_mul_eulerianDifferenceLaw_eq_add_two_mul (n : ℕ) {f : ℤ → ℝ}
    (hf : f.Even) :
    ∑ j ∈ Ioo (-(n : ℤ)) n, f j * eulerianDifferenceLaw n j =
      f 0 * eulerianDifferenceLaw n 0 + 2 * ∑ j ∈ Ico 1 n, f j * eulerianDifferenceLaw n j := by
  rcases n with _ | m
  · simp [eulerianDifferenceLaw_def]
  have hI : Ioo (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ) = Icc (-(m : ℤ)) m := by
    rw [← Icc_add_one_sub_one_eq_Ioo]
    push_cast
    congr 1 <;> omega
  rw [hI, sum_Icc_of_even_eq_range (fun j => by rw [hf j, eulerianDifferenceLaw_neg]) m,
    sum_range_eq_add_Ico _ (Nat.succ_pos m), two_nsmul]
  push_cast
  ring

/-! ### Log-concavity -/

/-- The difference law is read off the square of the Eulerian polynomial
$`G_n = \sum_q A(n, q) X^q`: for $`n \ge 1`, the coefficient of $`X^k` in $`G_n^2` is
$`n!^2 \beta_{k + 1 - n}`. -/
theorem coeff_eulerianPolynomial_sq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (((eulerianPolynomial n ^ 2).coeff k : ℤ) : ℝ) =
      n.factorial ^ 2 * eulerianDifferenceLaw n (k + 1 - n) := by
  have hα (q : ℕ) : (n.factorial : ℝ) * eulerianDescentLaw n q = eulerianNumber n q := by
    rw [eulerianDescentLaw_natCast hn, mul_div_cancel₀ _ (by positivity)]
  -- Both sides are the sum of `n!² α_q α_(k - q)` over `q < n + k + 1`: the terms with `q ≥ n`
  -- vanish since `α_q = 0`, and those with `q > k` since `α_(k - q) = 0`.
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (eulerianPolynomial n).coeff i * (eulerianPolynomial n).coeff j),
    eulerianDifferenceLaw_eq_sum_mul_sub_one_add_sub, mul_sum]
  push_cast
  simp only [coeff_eulerianPolynomial, Int.cast_natCast]
  -- Both sides are sums of `n!² α_q α_(k - q)`: the terms with `q > k` on the right vanish since
  -- `α_(k - q) = 0`, and those with `q ≥ n` on the left since `A(n, q) = 0`.
  refine sum_congr_of_eq_on_inter (fun q _ hqn => ?_) (fun q _ hqk => ?_) fun q hq _ => ?_
  · rw [mem_range, not_lt] at hqn
    rw [eulerianNumber_eq_zero_of_le hn hqn, Nat.cast_zero, zero_mul]
  · rw [mem_range, not_lt] at hqk
    rw [eulerianDescentLaw_eq_zero_of_neg (k := (n : ℤ) - 1 + (k + 1 - n) - q) (by omega), mul_zero,
      mul_zero]
  · have hqk : (n : ℤ) - 1 + ((k : ℤ) + 1 - n) - q = ((k - q : ℕ) : ℤ) := by
      rw [mem_range] at hq
      omega
    rw [hqk, ← hα, ← hα]
    ring

/-- *Log-concavity of the difference law*, in the form
$`\beta_i \beta_{j + 1} \le \beta_{i + 1} \beta_j` for $`i \le j`: the ratios
$`\beta_{j + 1} / \beta_j` decrease on the support. It follows from the normality of $`G_n^2`, a
product of the normal polynomial $`G_n` with itself. -/
theorem eulerianDifferenceLaw_mul_eulerianDifferenceLaw_add_one_le (n : ℕ) {i j : ℤ}
    (hij : i ≤ j) :
    eulerianDifferenceLaw n i * eulerianDifferenceLaw n (j + 1) ≤
      eulerianDifferenceLaw n (i + 1) * eulerianDifferenceLaw n j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eulerianDifferenceLaw_def]
  -- Below the support the left side vanishes.
  rcases lt_or_ge (i + n - 1) 0 with hi | hi
  · rw [eulerianDifferenceLaw_eq_zero_of_le_natAbs (j := i) (by omega), zero_mul]
    exact mul_nonneg (eulerianDifferenceLaw_nonneg _ _) (eulerianDifferenceLaw_nonneg _ _)
  -- Write `i = a + 1 - n` and `j = b + 1 - n` with `a ≤ b`, and use the coefficients of `Gₙ²`.
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j + n - 1 by omega)
  have hab : a ≤ b := by omega
  have h := ((isNormal_eulerianPolynomial n).pow 2).coeff_mul_coeff_succ_le hab
  have hc (m : ℕ) (x : ℤ) (hx : x = (m : ℤ) + 1 - n) :
      (((eulerianPolynomial n ^ 2).coeff m : ℤ) : ℝ) =
        n.factorial ^ 2 * eulerianDifferenceLaw n x := by
    rw [hx, coeff_eulerianPolynomial_sq hn]
  have h' := (Int.cast_le (R := ℝ)).2 h
  push_cast at h'
  rw [hc a i (by omega), hc (b + 1) (j + 1) (by push_cast; omega), hc (a + 1) (i + 1)
    (by push_cast; omega), hc b j (by omega)] at h'
  have hf : (0 : ℝ) < (n.factorial : ℝ) ^ 2 * (n.factorial : ℝ) ^ 2 := by positivity
  nlinarith

/-- *Log-concavity of the difference law*: $`\beta_j \beta_{j + 2} \le \beta_{j + 1}^2` for every
integer {lean}`j`. Together with the positivity of $`\beta` exactly on $`|j| < n`, this says that
the masses of $`\beta` form a log-concave sequence on its contiguous support. -/
theorem eulerianDifferenceLaw_mul_eulerianDifferenceLaw_add_two_le_sq (n : ℕ) (j : ℤ) :
    eulerianDifferenceLaw n j * eulerianDifferenceLaw n (j + 2) ≤
      eulerianDifferenceLaw n (j + 1) ^ 2 := by
  rw [sq, show j + 2 = j + 1 + 1 by ring]
  exact eulerianDifferenceLaw_mul_eulerianDifferenceLaw_add_one_le n (by omega)

end TauCeti
