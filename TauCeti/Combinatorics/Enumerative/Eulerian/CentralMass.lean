/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Eulerian.DifferenceLaw
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Finset.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# The central mass of the Eulerian difference law

Write $`A(n, q) =` {forward_lean}`TauCeti.eulerianNumber n q` and
{forward_lean}`β = TauCeti.eulerianDifferenceLaw n` for the law of the difference of two independent
descent numbers of uniformly random permutations of {forward_lean}`Fin n`. This file proves that for
every $`n \ge 2` the central mass of $`\beta` is at most one half:
$`\beta_0 = \sum_q (A(n, q) / n!)^2 \le 1 / 2`, equivalently $`2 \sum_{q < n} A(n, q)^2 \le n!^2`.
Equality holds for $`n = 2` and $`n = 3`, and the bound fails for $`n = 1`, where $`\beta_0 = 1`.

In the comparison of adjoint Hodge numbers with the dimension of a period domain, $`n!^2 \beta_0`
counts the weight-zero part of $`\operatorname{End}(V)` for the Eulerian multiplicities $`A(n, q)`,
and the bound says that it is at most half of $`\dim \operatorname{End}(V) = n!^2`.

## Main results

* {forward}`TauCeti.eulerianDifferenceLaw_zero_le_one_div_two` — $`\beta_0 \le 1 / 2` for
  $`n \ge 2`.
* {forward}`TauCeti.two_mul_sum_range_eulerianNumber_sq_le_factorial_sq` — the same bound with
  denominators cleared, $`2 \sum_{q < n} A(n, q)^2 \le n!^2`.

## Implementation notes

For $`2 \le n \le 7` the bound is checked on the rows computed by {name}`TauCeti.eulerianRow`. For
$`n \ge 8` suppose $`\beta_0 > 1 / 2`, and compare $`\beta_j` for $`j \ge 0` with the reference
masses $`r_j = 3^{-j} / 2`, whose tails are $`R_k = \sum_{j \ge k} r_j = 3 \cdot 3^{-k} / 4`.

* _The comparison changes sign once._ If $`\beta_i \le r_i` for some $`i \ge 1`, take the least such
  $`i`; then $`\beta_{i - 1} > r_{i - 1} = 3 r_i \ge 3 \beta_i`, and log-concavity of $`\beta`
  propagates $`3 \beta_{j + 1} \le \beta_j` to every $`j \ge i - 1`, so $`\beta_j \le r_j` for every
  $`j \ge i`.
* _Every tail is below the reference._ By symmetry and total mass one,
  $`\sum_{j \ge 1} \beta_j = (1 - \beta_0) / 2 < 1 / 4 = R_1`. If $`\beta_j \le r_j` for all
  $`j \ge k` then $`\sum_{j \ge k} \beta_j \le R_k`; otherwise $`\beta_i > r_i` for all
  $`1 \le i < k`, and subtracting these from the first tail again gives
  $`\sum_{j \ge k} \beta_j < R_k`.
* _Summation by tails._ Then
  $`\sum_j j^2 \beta_j = 2 \sum_{k \ge 1} (2k - 1) \sum_{j \ge k} \beta_j < 2 \sum_{k \ge 1} (2k - 1) R_k = 3 / 2`,
  contradicting the second moment $`(n + 1) / 6 \ge 3 / 2`.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Annals of Mathematics 202 (2025), Appendix A, Lemmas A.4–A.6. The argument above
  follows their proof, with the bound propagated to an index $`i` being $`3^{-i} / 2` and the tail
  comparison strict.
-/

public section

open Finset

namespace TauCeti

/-- Once the difference law drops by a factor $`3` at a step $`i \ge 0`, log-concavity keeps it
dropping by at least that factor at every later step: $`3 \beta_{i + 1} \le \beta_i` implies
$`3 \beta_{j + 1} \le \beta_j` for $`j \ge i`. -/
private theorem three_mul_eulerianDifferenceLaw_add_one_le {n i j : ℕ} (hij : i ≤ j)
    (h : 3 * eulerianDifferenceLaw n (i + 1 : ℕ) ≤ eulerianDifferenceLaw n i) :
    3 * eulerianDifferenceLaw n (j + 1 : ℕ) ≤ eulerianDifferenceLaw n j := by
  rcases (eulerianDifferenceLaw_nonneg n (i + 1 : ℕ)).eq_or_lt with h0 | hpos
  · -- `β_(i + 1) = 0` means `i + 1 ≥ n`, and then `β_(j + 1) = 0` too.
    rw [eq_comm, eulerianDifferenceLaw_eq_zero_iff] at h0
    rw [eulerianDifferenceLaw_eq_zero_of_le_natAbs (j := ((j + 1 : ℕ) : ℤ)) (by omega), mul_zero]
    exact eulerianDifferenceLaw_nonneg _ _
  · have hlc := eulerianDifferenceLaw_mul_eulerianDifferenceLaw_add_one_le n
      (i := (i : ℤ)) (j := (j : ℤ)) (by omega)
    push_cast at h hlc hpos ⊢
    have h1 := mul_le_mul_of_nonneg_right h (eulerianDifferenceLaw_nonneg n ((j : ℤ) + 1))
    refine le_of_mul_le_mul_left ?_ hpos
    linarith

/-- If $`\beta` drops by a factor $`3` at step {lean}`i` and $`\beta_{i + 1}` lies below the
reference mass $`3^{-(i+1)} / 2`, then $`\beta_j \le 3^{-j} / 2` for every $`j \ge i + 1`. -/
private theorem eulerianDifferenceLaw_le_of_three_mul_le {n i : ℕ}
    (h : 3 * eulerianDifferenceLaw n (i + 1 : ℕ) ≤ eulerianDifferenceLaw n i)
    (hi : eulerianDifferenceLaw n (i + 1 : ℕ) ≤ (3 : ℝ)⁻¹ ^ (i + 1) / 2) {j : ℕ} (hj : i + 1 ≤ j) :
    eulerianDifferenceLaw n j ≤ (3 : ℝ)⁻¹ ^ j / 2 := by
  induction j, hj using Nat.le_induction with
  | base => exact hi
  | succ j hj ih =>
    have := three_mul_eulerianDifferenceLaw_add_one_le (by omega : i ≤ j) h
    rw [pow_succ]
    linarith

/-- If $`\beta_0 > 1 / 2`, the comparison of $`\beta` with the reference masses $`3^{-j} / 2`
changes sign at most once on $`j \ge 0`: once $`\beta_{i + 1} \le 3^{-(i+1)} / 2`, also
$`\beta_j \le 3^{-j} / 2` for all $`j \ge i + 1`. -/
private theorem eulerianDifferenceLaw_le_of_le {n : ℕ} (h0 : 1 / 2 < eulerianDifferenceLaw n 0)
    (i : ℕ) (hi : eulerianDifferenceLaw n (i + 1 : ℕ) ≤ (3 : ℝ)⁻¹ ^ (i + 1) / 2) {j : ℕ}
    (hj : i + 1 ≤ j) : eulerianDifferenceLaw n j ≤ (3 : ℝ)⁻¹ ^ j / 2 := by
  induction i generalizing j with
  | zero =>
    refine eulerianDifferenceLaw_le_of_three_mul_le ?_ hi hj
    norm_num at hi h0 ⊢
    linarith
  | succ i ih =>
    by_cases hc : eulerianDifferenceLaw n (i + 1 : ℕ) ≤ (3 : ℝ)⁻¹ ^ (i + 1) / 2
    · exact ih hc (by omega)
    · refine eulerianDifferenceLaw_le_of_three_mul_le ?_ hi hj
      rw [pow_succ] at hi
      linarith

/-- If $`\beta_0 > 1 / 2`, every tail $`\sum_{k \le j < n} \beta_j` with $`k \ge 1` is at most the
reference tail $`\sum_{j \ge k} 3^{-j} / 2 = 3 \cdot 3^{-k} / 4`. -/
private theorem sum_Ico_eulerianDifferenceLaw_le {n : ℕ} (h0 : 1 / 2 < eulerianDifferenceLaw n 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Ico k n, eulerianDifferenceLaw n j ≤ 3 / 4 * (3 : ℝ)⁻¹ ^ k := by
  -- The reference tails: `∑_{a ≤ j < b} 3⁻ʲ / 2 = 3 · 3⁻ᵃ / 4 - 3 · 3⁻ᵇ / 4`.
  have hgeom {a b : ℕ} (hab : a ≤ b) :
      ∑ j ∈ Ico a b, (3 : ℝ)⁻¹ ^ j / 2 = 3 / 4 * (3 : ℝ)⁻¹ ^ a - 3 / 4 * (3 : ℝ)⁻¹ ^ b := by
    rw [← sum_div, geom_sum_Ico (by norm_num) hab]
    ring
  -- The first tail is `(1 - β_0) / 2 < 1 / 4`.
  have hT1 : ∑ j ∈ Ico 1 n, eulerianDifferenceLaw n j < 1 / 4 := by
    have hn : 0 < n := by
      simpa using eulerianDifferenceLaw_pos_iff.1 ((one_half_pos (α := ℝ)).trans h0)
    have hmass := sum_Ioo_eulerianDifferenceLaw hn
    have := sum_Ioo_mul_eulerianDifferenceLaw_eq_add_two_mul n (f := fun _ => 1) fun _ => rfl
    simp only [one_mul] at this
    linarith
  by_cases H : ∀ j ∈ Ico k n, eulerianDifferenceLaw n j ≤ (3 : ℝ)⁻¹ ^ j / 2
  · refine (sum_le_sum H).trans ?_
    rw [← sum_div]
    have := geom_sum_Ico_le_of_lt_one (x := (3 : ℝ)⁻¹) (m := k) (n := n) (by norm_num)
      (by norm_num)
    have h3 : (3 : ℝ)⁻¹ ^ k / (1 - 3⁻¹) = 3 / 2 * (3 : ℝ)⁻¹ ^ k := by ring
    linarith
  · -- Some `β_j` with `k ≤ j < n` exceeds its reference mass, hence so does every `β_i` with
    -- `1 ≤ i < k`, and the tail from `k` is the first tail minus these.
    push Not at H
    obtain ⟨j, hj, hlt⟩ := H
    rw [mem_Ico] at hj
    have hbelow : ∑ i ∈ Ico 1 k, (3 : ℝ)⁻¹ ^ i / 2 ≤ ∑ i ∈ Ico 1 k, eulerianDifferenceLaw n i := by
      refine sum_le_sum fun i hi => ?_
      rw [mem_Ico] at hi
      by_contra! hle
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact hlt.not_ge (eulerianDifferenceLaw_le_of_le h0 i hle.le (by omega))
    rw [hgeom hk, pow_one] at hbelow
    have hsplit := sum_Ico_consecutive (fun j : ℕ => eulerianDifferenceLaw n j) hk
      (show k ≤ n by omega)
    linarith

/-- For $`n \ge 8` the central mass of the difference law is at most $`1 / 2`. -/
private theorem eulerianDifferenceLaw_zero_le_one_div_two_of_le {n : ℕ} (hn : 8 ≤ n) :
    eulerianDifferenceLaw n 0 ≤ 1 / 2 := by
  by_contra! h0
  -- The second moment `(n + 1) / 6`, folded onto `j ≥ 0`.
  have hmom := sum_Ioo_sq_mul_eulerianDifferenceLaw (n := n) (by omega)
  rw [sum_Ioo_mul_eulerianDifferenceLaw_eq_add_two_mul n
    (f := fun j => (j : ℝ) ^ 2) fun j => by push_cast; ring] at hmom
  have hrange : ∑ j ∈ Ico 1 n, ((j : ℤ) : ℝ) ^ 2 * eulerianDifferenceLaw n j =
      ∑ j ∈ range n, (j : ℝ) ^ 2 * eulerianDifferenceLaw n j := by
    symm
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    simp
  -- Summation by tails: `∑_{j < n} j² β_j = ∑_{i < n} (2i + 1) ∑_{i < j < n} β_j`.
  have htail : ∑ j ∈ range n, (j : ℝ) ^ 2 * eulerianDifferenceLaw n j =
      ∑ i ∈ range n, (2 * (i : ℝ) + 1) * ∑ j ∈ Ico (i + 1) n, eulerianDifferenceLaw n j := by
    have hodd (j : ℕ) : ∑ i ∈ range j, (2 * (i : ℝ) + 1) = (j : ℝ) ^ 2 := by
      have h := sum_range_add_two_mul 0 j
      simp only [zero_add] at h
      exact_mod_cast h.trans (sq j).symm
    simp_rw [mul_sum, ← hodd, sum_mul]
    simp only [range_eq_Ico]
    exact (sum_Ico_Ico_comm' 0 n fun i j => (2 * (i : ℝ) + 1) * eulerianDifferenceLaw n j).symm
  have hbound : ∑ i ∈ range n, (2 * (i : ℝ) + 1) * ∑ j ∈ Ico (i + 1) n, eulerianDifferenceLaw n j ≤
      ∑ i ∈ range n, (2 * (i : ℝ) + 1) * (3 / 4 * (3 : ℝ)⁻¹ ^ (i + 1)) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_Ico_eulerianDifferenceLaw_le h0 (by omega)) (by positivity)
  -- Telescoping with `f i = 3 (i + 1) 3⁻ⁱ`, since `(2i + 1) 3⁻ⁱ = f i - f (i + 1)`.
  have hgeom : ∑ i ∈ range n, (2 * (i : ℝ) + 1) * (3 : ℝ)⁻¹ ^ i =
      3 - 3 * (n + 1) * (3 : ℝ)⁻¹ ^ n := by
    calc _ = ∑ i ∈ range n, ((fun i : ℕ => 3 * ((i : ℝ) + 1) * (3 : ℝ)⁻¹ ^ i) i -
          (fun i : ℕ => 3 * ((i : ℝ) + 1) * (3 : ℝ)⁻¹ ^ i) (i + 1)) :=
          sum_congr rfl fun i _ => by push_cast; ring
      _ = _ := by rw [sum_range_sub']; simp
  have hrw : ∑ i ∈ range n, (2 * (i : ℝ) + 1) * (3 / 4 * (3 : ℝ)⁻¹ ^ (i + 1)) =
      1 / 4 * ∑ i ∈ range n, (2 * (i : ℝ) + 1) * (3 : ℝ)⁻¹ ^ i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hpos : 0 < 3 * ((n : ℝ) + 1) * (3 : ℝ)⁻¹ ^ n := by positivity
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hrange, htail] at hmom
  linarith

/-- The bound $`2 \sum_{q < n} A(n, q)^2 \le n!^2`, checked for $`n \le 7` on the rows computed by
{name}`TauCeti.eulerianRow`. -/
private theorem two_mul_sum_range_getD_eulerianRow_sq_le : ∀ n < 8, 2 ≤ n →
    2 * ∑ q ∈ range n, (eulerianRow n).getD q 0 ^ 2 ≤ n.factorial ^ 2 := by
  decide +kernel

/-- With denominators cleared, the central mass is the sum of the squares of an Eulerian row:
$`n!^2 \beta_0 = \sum_{q < n} A(n, q)^2`. -/
private theorem sq_factorial_mul_eulerianDifferenceLaw_zero (n : ℕ) :
    (n.factorial : ℝ) ^ 2 * eulerianDifferenceLaw n 0 =
      ((∑ q ∈ range n, eulerianNumber n q ^ 2 : ℕ) : ℝ) := by
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [eulerianDifferenceLaw_zero, mul_sum]
  push_cast
  exact sum_congr rfl fun q _ => by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hf)]

/-- *The central Eulerian convolution mass is at most one half*, with denominators cleared: for
$`n \ge 2`, $`2 \sum_{q < n} A(n, q)^2 \le n!^2`. Equality holds for $`n = 2, 3`; for $`n = 1` the
left side is $`2`. -/
theorem two_mul_sum_range_eulerianNumber_sq_le_factorial_sq {n : ℕ} (hn : 2 ≤ n) :
    2 * ∑ q ∈ range n, eulerianNumber n q ^ 2 ≤ n.factorial ^ 2 := by
  rcases lt_or_ge n 8 with h8 | h8
  · simpa only [getD_eulerianRow] using two_mul_sum_range_getD_eulerianRow_sq_le n h8 hn
  · have h := eulerianDifferenceLaw_zero_le_one_div_two_of_le h8
    have he := sq_factorial_mul_eulerianDifferenceLaw_zero n
    have hf : (0 : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by positivity
    have hr : (2 : ℝ) * ((∑ q ∈ range n, eulerianNumber n q ^ 2 : ℕ) : ℝ) ≤
        (n.factorial : ℝ) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left h hf]
    exact_mod_cast hr

/-- *The central Eulerian convolution mass is at most one half*: for $`n \ge 2`, the difference of
two independent descent numbers of uniformly random permutations of {lean}`Fin n` vanishes with
probability $`\beta_0 \le 1 / 2`. Equality holds for $`n = 2, 3`; for $`n = 1`, $`\beta_0 = 1`. -/
theorem eulerianDifferenceLaw_zero_le_one_div_two {n : ℕ} (hn : 2 ≤ n) :
    eulerianDifferenceLaw n 0 ≤ 1 / 2 := by
  have h : (2 : ℝ) * ((∑ q ∈ range n, eulerianNumber n q ^ 2 : ℕ) : ℝ) ≤
      (n.factorial : ℝ) ^ 2 := by
    exact_mod_cast two_mul_sum_range_eulerianNumber_sq_le_factorial_sq hn
  rw [← sq_factorial_mul_eulerianDifferenceLaw_zero] at h
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (n.factorial : ℝ) ^ 2)
  linarith

end TauCeti
