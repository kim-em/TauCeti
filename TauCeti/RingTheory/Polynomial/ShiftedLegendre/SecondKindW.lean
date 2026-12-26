/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues
import scripts.DocRoles

set_option doc.verso true

/-!
# The polynomial $`W_n` of the Legendre functions of the second kind

For $`n : \mathbb{N}` the polynomial of degree $`n` of DLMF 14.7.3,
$`W_n(z) = \sum_{k=0}^{\lfloor n/2\rfloor} (2n - 4k + 1)/((2k + 1)(n - k + 1)) P_{n-2k}(z)`, enters
the Legendre functions of the second kind of integer degree as $`Q_{n+1} = P_{n+1} Q_0 - W_n` (DLMF
14.7.2 and its analogue on $`(1, \infty)`). Here $`P_m(z)` is the Legendre polynomial, Mathlib's
shifted Legendre polynomial $`\operatorname{shiftedLegendre}(m)` evaluated at $`(1 - z)/2`. This
file defines $`W_n` over any field, with its index as in DLMF, and proves its algebraic identities;
the identity for $`Q_{n+1}` is in
{module -checked}`TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.LegendreW`.

$`W_n` satisfies Bonnet's recurrence $`(n + 3) W_{n+2} = (2n + 5) z W_{n+1} - (n + 2) W_n` with
$`W_0 = 1`, $`W_1 = 3z/2`. For the recurrence, $`W_n` is rewritten as a sum over all $`j \le n`,
$`W_n = \sum_{j\le n} (1 - (-1)^{n+1-j}) (2j + 1)/((n + 1 - j)(n + j + 2)) P_j`, and the
coefficients of the $`P_j` are compared using Bonnet's recurrence
$`(2j + 1) z P_j = (j + 1) P_{j+1} + j P_{j-1}` for the $`P_j` ({name}`TauCeti.legP_succ_succ`).

## Main definitions

* {forward}`TauCeti.legendreW` $`n` $`z`: the polynomial $`W_n(z)` of DLMF 14.7.3, evaluated at $`z`
  in a field $`K`.

## Main results

* {forward}`TauCeti.legendreW_eq_sum_range`: $`W_n` as a sum over all $`j \le n` when $`2 \ne 0`.
* {forward}`TauCeti.legendreW_succ_succ`: Bonnet's recurrence for $`W`, in characteristic zero.

## References

* NIST Digital Library of Mathematical Functions, 14.7.2–14.7.3, {url}`https://dlmf.nist.gov/14.7`.
* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., 1927, §15·31, p. 317.
-/

public section

noncomputable section

open Polynomial Finset

namespace TauCeti

variable {K : Type*} [Field K]

/-- The polynomial
$`W_n(z) = \sum_{k=0}^{\lfloor n/2\rfloor} (2n - 4k + 1)/((2k + 1)(n - k + 1)) P_{n-2k}(z)` of DLMF
14.7.3, for which $`Q_{n+1} = P_{n+1} Q_0 - W_n`, evaluated at {lean}`z` in a field {lean}`K`; the
formula is the one of DLMF when {lean}`K` has characteristic zero. Here $`P_m(z)` is the Legendre
polynomial, written as Mathlib's shifted Legendre polynomial {forward_lean}`shiftedLegendre m`
evaluated at $`(1 - z)/2`. -/
def legendreW (n : ℕ) (z : K) : K :=
  ∑ k ∈ range (n / 2 + 1), (2 * n - 4 * k + 1 : K) / ((2 * k + 1) * (n - k + 1)) *
    ((shiftedLegendre (n - 2 * k)).map (Int.castRingHom K)).eval ((1 - z) / 2)

theorem legendreW_def (n : ℕ) (z : K) :
    legendreW n z = ∑ k ∈ range (n / 2 + 1), (2 * n - 4 * k + 1 : K) / ((2 * k + 1) * (n - k + 1)) *
      ((shiftedLegendre (n - 2 * k)).map (Int.castRingHom K)).eval ((1 - z) / 2) := (rfl)

/-- $`W_0 = 1`. -/
@[simp]
theorem legendreW_zero (z : K) : legendreW 0 z = 1 := by
  simp [legendreW_def, shiftedLegendre_zero]

/-- $`W_1(z) = 3z/2`. -/
@[simp]
theorem legendreW_one (z : K) : legendreW 1 z = 3 / 2 * z := by
  conv_lhs => norm_num [legendreW_def, -shiftedLegendre_one]
  rcases eq_or_ne (2 : K) 0 with h2 | h2
  · rw [h2]
    simp
  · have : NeZero (2 : K) := ⟨h2⟩
    rw [Polynomial.legP_one]

/-- $`W_n` as a sum over all $`j \le n`: the terms with $`n + 1 - j` even vanish, and for
$`n + 1 - j` odd the coefficient of $`P_j` is $`2 (2j + 1)/((n + 1 - j)(n + j + 2))`. -/
theorem legendreW_eq_sum_range [NeZero (2 : K)] (n : ℕ) (z : K) :
    legendreW n z = ∑ j ∈ range (n + 1),
      (1 - (-1) ^ (n + 1 - j)) * (2 * j + 1) / ((n + 1 - j) * (n + j + 2)) *
        ((shiftedLegendre j).map (Int.castRingHom K)).eval ((1 - z) / 2) := by
  -- only the `j = n - 2k` with `n + 1 - j` odd contribute
  rw [legendreW_def]
  conv_rhs => rw [← sum_filter_of_ne (p := fun j => Odd (n + 1 - j)) fun j _ hj => by
    contrapose! hj
    rw [hj.neg_one_pow, sub_self, zero_mul, zero_div, zero_mul]]
  · refine sum_nbij' (fun k => n - 2 * k) (fun j => (n - j) / 2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_range, Nat.odd_iff] at hk ⊢
      omega
    · intro j hj
      simp only [mem_filter, mem_range, Nat.odd_iff] at hj ⊢
      omega
    · intro k hk
      simp only [mem_range] at hk
      omega
    · intro j hj
      simp only [mem_filter, mem_range, Nat.odd_iff] at hj
      omega
    · intro k hk
      simp only [mem_range] at hk
      have hkn : 2 * k ≤ n := by omega
      -- for `j = n - 2k`, `n + 1 - j = 2k + 1` is odd and `n + j + 2 = 2 (n - k + 1)`
      have hnj : n + 1 - (n - 2 * k) = 2 * k + 1 := by omega
      rw [hnj, (odd_two_mul_add_one k).neg_one_pow]
      push_cast [hkn]
      have hd : ((n : K) + 1 - (n - 2 * k)) * (n + (n - 2 * k) + 2) =
          (2 * k + 1) * (2 * (n - k + 1)) := by ring
      rw [hd, sub_neg_eq_add, one_add_one_eq_two, mul_left_comm (2 * k + 1 : K) 2,
        mul_div_mul_left _ _ (NeZero.ne (2 : K))]
      ring

/-- The coefficient $`c_n(j) = (1 - (-1)^{n+1-j})/((n + 1 - j)(n + j + 2))` of $`(2j + 1) P_j` in
$`W_n = \sum_{j\le n} c_n(j) (2j + 1) P_j`. -/
private def legendreWCoeff (n j : ℕ) : K :=
  (1 - (-1) ^ (n + 1 - j)) / ((n + 1 - j) * (n + j + 2))

/-- $`c_n(j) = 0` when the truncated difference $`n + 1 - j` is even, in particular for $`n < j`. -/
private theorem legendreWCoeff_of_even {n j : ℕ} (h : Even (n + 1 - j)) :
    legendreWCoeff (K := K) n j = 0 := by
  rw [legendreWCoeff, h.neg_one_pow, sub_self, zero_div]

/-- $`c_n(j) = 2/(r (2j + r + 1))` when $`n + 1 - j = r` is odd. -/
private theorem legendreWCoeff_of_odd {n j r : ℕ} (hn : n + 1 = j + r) (hr : Odd r) :
    legendreWCoeff n j = 2 / ((r * (2 * j + r + 1) : ℕ) : K) := by
  have hn' : (n : K) + 1 = j + r := by exact_mod_cast congrArg (Nat.cast : ℕ → K) hn
  have h1 : (n : K) + 1 - j = r := by rw [hn', add_sub_cancel_left]
  have h2 : (n : K) + j + 2 = 2 * j + r + 1 := by linear_combination hn'
  rw [legendreWCoeff, hn, Nat.add_sub_cancel_left, hr.neg_one_pow, h1, h2, sub_neg_eq_add,
    one_add_one_eq_two]
  push_cast
  ring

/-- $`W_n = \sum_{j<N} c_n(j) (2j + 1) P_j` for every $`N > n`: the terms with $`j > n` vanish. -/
private theorem legendreW_eq_sum_legendreWCoeff [NeZero (2 : K)] {n N : ℕ} (hn : n < N) (z : K) :
    legendreW n z = ∑ j ∈ range N, legendreWCoeff n j * (2 * j + 1) *
      ((shiftedLegendre j).map (Int.castRingHom K)).eval ((1 - z) / 2) := by
  rw [legendreW_eq_sum_range]
  refine sum_subset_zero_on_sdiff (range_subset_range.2 hn) (fun j hj => ?_) (fun j _ => ?_)
  · simp only [mem_sdiff, mem_range, not_lt] at hj
    simp [legendreWCoeff_of_even, Nat.sub_eq_zero_of_le hj.2]
  · rw [legendreWCoeff]
    ring

/-- The coefficients $`c_n(j)` of $`W_n = \sum_{j\le n} c_n(j) (2j + 1) P_j` satisfy the recurrence
matching Bonnet's recurrence under $`(2j + 1) z P_j = (j + 1) P_{j+1} + j P_{j-1}`. -/
private theorem legendreWCoeff_rec [CharZero K] (n i : ℕ) :
    ((n : K) + 3) * (legendreWCoeff (n + 2) i * (2 * i + 1)) =
      (2 * n + 5) * (legendreWCoeff (n + 1) (i - 1) * i +
          legendreWCoeff (n + 1) (i + 1) * (i + 1)) -
        ((n : K) + 2) * (legendreWCoeff n i * (2 * i + 1)) := by
  have he (m j : ℕ) (h : (m + 1 - j) % 2 = 0) : legendreWCoeff (K := K) m j = 0 :=
    legendreWCoeff_of_even (Nat.even_iff.2 h)
  have hc1 (m j r : ℕ) (hm : m + 1 = j + r) (hr : r % 2 = 1) :
      legendreWCoeff m j = 2 / ((r * (2 * j + r + 1) : ℕ) : K) :=
    legendreWCoeff_of_odd hm (Nat.odd_iff.2 hr)
  obtain hge | rfl | rfl | hlt : n + 3 ≤ i ∨ i = n + 2 ∨ i = n + 1 ∨ i ≤ n := by omega
  · rw [he _ _ (by omega), he _ _ (by omega), he _ _ (by omega), he _ _ (by omega)]
    simp
  · rw [Nat.add_succ_sub_one, hc1 (n + 2) (n + 2) 1 rfl rfl, hc1 (n + 1) (n + 1) 1 rfl rfl,
      he _ _ (by omega), he _ _ (by omega)]
    field_simp
    push_cast
    ring
  · rw [he _ _ (by omega), he _ _ (by omega), he _ _ (by omega), he _ _ (by omega)]
    simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd
    · rw [hc1 _ i (d + 3) (by omega) (by omega), hc1 _ (i + 1) (d + 1) (by omega) (by omega),
        hc1 _ i (d + 1) (by omega) (by omega)]
      rcases i with _ | i
      · field_simp
        push_cast
        ring
      · rw [Nat.add_sub_cancel, hc1 _ i (d + 3) (by omega) (by omega)]
        field_simp
        push_cast
        ring
    · rw [he (i + d + 2) i (by omega), he (i + d + 1) (i + 1) (by omega), he (i + d) i (by omega)]
      rcases i with _ | i
      · simp
      · rw [he _ (i + 1 - 1) (by omega)]
        simp

/-- *Bonnet's recurrence for $`W`*: $`(n + 3) W_{n+2} = (2n + 5) z W_{n+1} - (n + 2) W_n`. -/
theorem legendreW_succ_succ [CharZero K] (n : ℕ) (z : K) :
    ((n : K) + 3) * legendreW (n + 2) z =
      (2 * n + 5) * z * legendreW (n + 1) z - ((n : K) + 2) * legendreW n z := by
  set p : ℕ → K := fun j => ((shiftedLegendre j).map (Int.castRingHom K)).eval ((1 - z) / 2)
    with hp
  -- `(2j + 1) z Pⱼ = (j + 1) P_{j+1} + j P_{j-1}`, Bonnet's recurrence for `j ≥ 1`
  have hz (j : ℕ) : (2 * j + 1) * z * p j = (j + 1) * p (j + 1) + j * p (j - 1) := by
    rcases j with _ | m
    · simp [hp, legP_one]
    · simp only [hp, Nat.add_sub_cancel]
      push_cast
      linear_combination -legP_succ_succ m z
  have hcm (k : ℕ) (hk : n + 2 ≤ k) : legendreWCoeff (K := K) (n + 1) k = 0 :=
    legendreWCoeff_of_even (by simp [Nat.sub_eq_zero_of_le hk])
  -- `z W_{n+1}` in terms of the `Pⱼ`, shifting the index in the two parts
  have hA : ∑ i ∈ range (n + 3), legendreWCoeff (n + 1) (i - 1) * i * p i =
      ∑ j ∈ range (n + 3), legendreWCoeff (n + 1) j * (j + 1) * p (j + 1) := by
    rw [sum_range_succ']
    conv_rhs => rw [sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      hcm (n + 2) le_rfl, Nat.cast_succ]
  have hB : ∑ j ∈ range (n + 3), legendreWCoeff (n + 1) j * j * p (j - 1) =
      ∑ i ∈ range (n + 3), legendreWCoeff (n + 1) (i + 1) * (i + 1) * p i := by
    rw [sum_range_succ']
    conv_rhs => rw [sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      hcm (n + 2 + 1) (by omega), Nat.cast_succ]
  have hzW : z * legendreW (n + 1) z = ∑ i ∈ range (n + 3),
      (legendreWCoeff (n + 1) (i - 1) * i + legendreWCoeff (n + 1) (i + 1) * (i + 1)) * p i := by
    simp only [add_mul, sum_add_distrib]
    rw [hA, ← hB, ← sum_add_distrib,
      legendreW_eq_sum_legendreWCoeff (Nat.lt_add_of_pos_right two_pos), mul_sum]
    exact sum_congr rfl fun j _ => by linear_combination legendreWCoeff (n + 1) j * hz j
  rw [legendreW_eq_sum_legendreWCoeff (Nat.lt_succ_self (n + 2)),
    legendreW_eq_sum_legendreWCoeff (by omega : n < n + 3), mul_assoc _ z, hzW, mul_sum, mul_sum,
    mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by linear_combination p i * legendreWCoeff_rec (K := K) n i

end TauCeti
