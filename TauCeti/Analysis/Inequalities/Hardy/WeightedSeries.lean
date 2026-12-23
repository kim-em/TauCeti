/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalities
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.SpecialFunctions.Pow.Absorb
import scripts.DocRoles

set_option doc.verso true

/-!
# Hardy's inequality for series with weights

For $`p > 1` and weights $`w_n \ge 0`, the weighted means
$`\alpha_n = (\sum_{k \le n} w k a k) / W_n` with $`W_n = \sum_{k \le n} w k` satisfy

$`\sum_n w_n \alpha_n^p \le (p / (p - 1))^p \sum_n w_n a_n^p`.

The finite sections are stated for real $`w_n, a_n \ge 0`, and the series for arbitrary sequences in
$`\mathbb{R}\ge0\infty`, where weights $`0` and $`\infty` are allowed. A mean with vanishing total
weight is the junk value $`0` (as is $`0 / 0` in $`\mathbb{R}` and in $`\mathbb{R}\ge0\infty`);
since it is multiplied by $`w_n = 0`, it does not enter. Taking $`w_n = 1` gives Hardy's inequality
for finite sections
({name (scope := "TauCeti.Analysis.Inequalities.Hardy.Basic")}`TauCeti.sum_range_hardy_le`,
{name (scope := "TauCeti.Analysis.Inequalities.Hardy.Basic")}`TauCeti.sum_range_hardy_rpow_le_mul_sum`).

## Main results

* {forward}`TauCeti.sum_range_hardy_weighted_rpow_le_mul_sum`: Elliott's telescoped inequality with
  weights, $`(p - 1) \sum_{n < N} w_n \alpha_n^p \le p \sum_{n < N} w_n a_n \alpha_n^{p - 1}` for
  $`p \ge 0`.
* {forward}`TauCeti.sum_range_hardy_weighted_le`: the weighted inequality for finite sections.
* {forward}`TauCeti.tsum_hardy_weighted_le`: the weighted inequality for series in
  $`\mathbb{R}\ge0\infty`.

## Proof route

Elliott's proof with weights (Hardy–Littlewood–Pólya, p. 247). With
$`w_n a_n = W_n \alpha_n - W_{n-1} \alpha_{n-1}` and Young's inequality
$`p \alpha_n^{p - 1} \alpha_{n-1} \le (p - 1) \alpha_n^p + \alpha_{n-1}^p`,
$`(p - 1) w_n \alpha_n^p - p w_n a_n \alpha_n^{p - 1} \le W_{n-1} \alpha_{n-1}^p - W_n \alpha_n^p`,
which telescopes. Hölder's inequality for the factors $`w_n^{1 / p} a_n` and
$`w_n^{1 - 1 / p} \alpha_n^{p - 1}` and absorption of $`(\sum w_n \alpha_n^p)^{1 - 1 / p}` give the
finite sections. For the series in $`\mathbb{R}\ge0\infty`, when $`\sum w_n a_n^p` is finite every
product $`w_n a_n` is finite, the means up to the first infinite weight are those of the real parts,
and the later means vanish.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, _Inequalities_, Cambridge University Press, 1934,
  Theorem 332, p. 247.
-/

public section

open Finset
open scoped ENNReal

namespace TauCeti

/-- Elliott's step with weights. With $`W_n = \sum_{k < n} w k`,
$`\beta_n = (\sum_{k < n} w k a k) / W_n`, $`p \ge 1`, nonnegative weights and nonnegative $`a(k)`
for $`k \le n`,
$`(p - 1) w_n \beta_{n+1}^p - p w_n a_n \beta_{n+1}^{p - 1} \le W_n \beta_n^p - W_{n+1} \beta_{n+1}^p`.
-/
private theorem weighted_hardy_step {p : ℝ} (hp : 1 ≤ p) {w a : ℕ → ℝ} {n : ℕ}
    (hw : ∀ k ≤ n, 0 ≤ w k) (ha : ∀ k ≤ n, 0 ≤ a k) :
    (p - 1) * (w n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p) -
        p * (w n * a n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ (p - 1))
      ≤ (∑ k ∈ range n, w k) * ((∑ k ∈ range n, w k * a k) / ∑ k ∈ range n, w k) ^ p -
        (∑ k ∈ range (n + 1), w k) *
          ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p := by
  have hw' : ∀ k ∈ range (n + 1), 0 ≤ w k := fun k hk ↦ hw k (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have hV : 0 ≤ ∑ k ∈ range n, w k := sum_nonneg fun k hk ↦ hw' k (range_mono n.le_succ hk)
  have hx0 : 0 ≤ (∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k :=
    sum_mul_div_sum_nonneg hw' fun k hk ↦ ha k (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have hy0 : 0 ≤ (∑ k ∈ range n, w k * a k) / ∑ k ∈ range n, w k :=
    sum_mul_div_sum_nonneg (fun k hk ↦ hw k (mem_range.1 hk).le)
      fun k hk ↦ ha k (mem_range.1 hk).le
  -- `Wₘ βₘ = ∑_{k < m} w k a k` for `m ≤ n + 1`, also when `Wₘ = 0`.
  have hW : ∀ m ≤ n + 1, (∑ k ∈ range m, w k) * ((∑ k ∈ range m, w k * a k) /
      ∑ k ∈ range m, w k) = ∑ k ∈ range m, w k * a k := fun m hm ↦
    mul_div_cancel_of_imp' fun h ↦ sum_eq_zero fun k hk ↦ by
      rw [(sum_eq_zero_iff_of_nonneg fun i hi ↦ hw' i
        (mem_range.2 ((mem_range.1 hi).trans_le hm))).1 h k hk, zero_mul]
  -- `wₙ aₙ = Wₙ₊₁ βₙ₊₁ - Wₙ βₙ`.
  have hdiff := congrArg₂ (· - ·) (hW (n + 1) le_rfl) (hW n n.le_succ)
  generalize (∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k = x at hx0 hdiff ⊢
  generalize (∑ k ∈ range n, w k * a k) / ∑ k ∈ range n, w k = y at hy0 hdiff ⊢
  simp only [sum_range_succ _ n, add_sub_cancel_left] at hdiff ⊢
  generalize ∑ k ∈ range n, w k = V at hV hdiff ⊢
  -- For `p = 1` both sides are `-wₙ aₙ`.
  rcases hp.eq_or_lt with rfl | hp
  · simp only [sub_self, zero_mul, one_mul, Real.rpow_one, Real.rpow_zero, mul_one]
    linarith
  -- Young's inequality `p x ^ (p - 1) y ≤ (p - 1) x ^ p + y ^ p`.
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hyoung := Real.young_inequality_of_nonneg hy0 (Real.rpow_nonneg hx0 (p - 1)) hpq
  rw [← Real.rpow_mul hx0, hpq.sub_one_mul_conj] at hyoung
  have hsplit : x ^ p = x ^ (p - 1) * x := by
    rw [← Real.rpow_add_one' hx0 (by linarith), sub_add_cancel]
  have hp0 : 0 < p := by linarith
  have hyoung' : p * (y * x ^ (p - 1)) ≤ (p - 1) * x ^ p + y ^ p := by
    have h := mul_le_mul_of_nonneg_left hyoung hp0.le
    have e : p * (y ^ p / p + x ^ p / (p / (p - 1))) = (p - 1) * x ^ p + y ^ p := by
      field_simp; ring
    linarith
  have key : (p - 1) * (w n * x ^ p) - p * (w n * a n * x ^ (p - 1)) =
      (p - 1) * (w n * x ^ p) - p * ((V + w n) * x ^ p) + p * (V * (y * x ^ (p - 1))) := by
    rw [← hdiff, hsplit]; ring
  rw [key]
  nlinarith [mul_le_mul_of_nonneg_left hyoung' hV]

/-- *Elliott's telescoped inequality with weights.* For $`p \ge 0`, every {lean}`N` and real numbers
$`w_n, a_n \ge 0` for $`n < N`, the weighted means
$`\alpha_n = (\sum_{k \le n} w k a k) / \sum_{k \le n} w k` satisfy
$`(p - 1) \sum_{n < N} w_n \alpha_n^p \le p \sum_{n < N} w_n a_n \alpha_n^{p - 1}`. A mean with
vanishing total weight is $`0`. -/
theorem sum_range_hardy_weighted_rpow_le_mul_sum {p : ℝ} (hp : 0 ≤ p) {w a : ℕ → ℝ} {N : ℕ}
    (hw : ∀ n ∈ range N, 0 ≤ w n) (ha : ∀ n ∈ range N, 0 ≤ a n) :
    (p - 1) * ∑ n ∈ range N,
        w n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p ≤
      p * ∑ n ∈ range N,
        w n * a n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ (p - 1) := by
  have hα0 : ∀ n ∈ range N,
      0 ≤ (∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k := fun n hn ↦
    sum_mul_div_sum_nonneg (fun k hk ↦ hw k (range_mono (mem_range.1 hn) hk))
      fun k hk ↦ ha k (range_mono (mem_range.1 hn) hk)
  -- For `p ≤ 1` the left side is `≤ 0` and the right side is `≥ 0`.
  rcases le_or_gt p 1 with hp1 | hp
  · have hL := sum_nonneg fun n hn ↦ mul_nonneg (hw n hn) (Real.rpow_nonneg (hα0 n hn) p)
    have hR := sum_nonneg fun n hn ↦
      mul_nonneg (mul_nonneg (hw n hn) (ha n hn)) (Real.rpow_nonneg (hα0 n hn) (p - 1))
    nlinarith
  have hsum := sum_le_sum fun n (hn : n ∈ range N) ↦ weighted_hardy_step hp.le (n := n)
    (fun k hk ↦ hw k (mem_range.2 (hk.trans_lt (mem_range.1 hn))))
    (fun k hk ↦ ha k (mem_range.2 (hk.trans_lt (mem_range.1 hn))))
  -- The right sides telescope to `-W_N β_N ^ p ≤ 0`.
  rw [sum_range_sub' (fun n ↦ (∑ k ∈ range n, w k) *
    ((∑ k ∈ range n, w k * a k) / ∑ k ∈ range n, w k) ^ p) N] at hsum
  have hrem : 0 ≤ (∑ k ∈ range N, w k) * ((∑ k ∈ range N, w k * a k) / ∑ k ∈ range N, w k) ^ p :=
    mul_nonneg (sum_nonneg hw) (Real.rpow_nonneg (sum_mul_div_sum_nonneg hw ha) p)
  simp only [sum_range_zero, zero_mul, zero_sub] at hsum
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  linarith

/-- *Hardy's inequality for weighted finite sections.* For $`p > 1`, every {lean}`N` and real
numbers $`w_n, a_n \ge 0` for $`n < N`, the weighted means
$`\alpha_n = (\sum_{k \le n} w k a k) / \sum_{k \le n} w k` satisfy
$`\sum_{n < N} w_n \alpha_n^p \le (p / (p - 1))^p \sum_{n < N} w_n a_n^p`. A mean with vanishing
total weight is $`0`. -/
theorem sum_range_hardy_weighted_le {p : ℝ} (hp : 1 < p) {w a : ℕ → ℝ} {N : ℕ}
    (hw : ∀ n ∈ range N, 0 ≤ w n) (ha : ∀ n ∈ range N, 0 ≤ a n) :
    ∑ n ∈ range N, w n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p ≤
      (p / (p - 1)) ^ p * ∑ n ∈ range N, w n * a n ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hα0 : ∀ n ∈ range N,
      0 ≤ (∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k := fun n hn ↦
    sum_mul_div_sum_nonneg (fun k hk ↦ hw k (range_mono (mem_range.1 hn) hk))
      fun k hk ↦ ha k (range_mono (mem_range.1 hn) hk)
  have htel := sum_range_hardy_weighted_rpow_le_mul_sum hp0.le hw ha
  -- Hölder's inequality with the exponents `p` and `p / (p - 1)`, for the factors
  -- `wₙ ^ (1 / p) aₙ` and `wₙ ^ (1 - 1 / p) αₙ ^ (p - 1)`.
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (range N) hpq
    (f := fun n ↦ w n ^ p⁻¹ * a n)
    (g := fun n ↦ w n ^ (1 - p⁻¹) *
      ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ (p - 1))
    (fun n hn ↦ mul_nonneg (Real.rpow_nonneg (hw n hn) _) (ha n hn))
    (fun n hn ↦ mul_nonneg (Real.rpow_nonneg (hw n hn) _) (Real.rpow_nonneg (hα0 n hn) _))
  have hfg : ∀ n ∈ range N, w n ^ p⁻¹ * a n * (w n ^ (1 - p⁻¹) *
      ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ (p - 1)) =
      w n * a n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ (p - 1) :=
    fun n hn ↦ by
      rw [mul_mul_mul_comm, ← Real.rpow_add' (hw n hn) (by simp), add_sub_cancel,
        Real.rpow_one, ← mul_assoc]
  have hf : ∀ n ∈ range N, (w n ^ p⁻¹ * a n) ^ p = w n * a n ^ p := fun n hn ↦ by
    rw [Real.mul_rpow (Real.rpow_nonneg (hw n hn) _) (ha n hn),
      Real.rpow_inv_rpow (hw n hn) hp0.ne']
  have hg : ∀ n ∈ range N, (w n ^ (1 - p⁻¹) *
      ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ (p - 1)) ^ (p / (p - 1)) =
      w n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p := fun n hn ↦ by
    rw [Real.mul_rpow (Real.rpow_nonneg (hw n hn) _) (Real.rpow_nonneg (hα0 n hn) _),
      ← Real.rpow_mul (hw n hn), ← Real.rpow_mul (hα0 n hn),
      hpq.one_sub_inv, inv_mul_cancel₀ hpq.symm.ne_zero, Real.rpow_one, hpq.sub_one_mul_conj]
  rw [sum_congr rfl hfg, sum_congr rfl hf, sum_congr rfl hg,
    one_div, one_div, ← hpq.one_sub_inv] at hhold
  -- Divide by `p - 1`, then absorb the factor `(∑ wₙ αₙ ^ p) ^ (1 - 1 / p)`.
  refine Real.le_rpow_mul_of_le_mul_rpow_mul_rpow hp0 (by positivity)
    (sum_nonneg fun n hn ↦ mul_nonneg (hw n hn) (Real.rpow_nonneg (ha n hn) p)) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hp1]
  linarith [htel.trans (mul_le_mul_of_nonneg_left hhold hp0.le)]

/-- One term of the weighted Hardy series in $`\mathbb{R}\ge0\infty` is at most the corresponding
real term for the real parts {lean}`fun k => (w k).toReal`, {lean}`fun k => (a k).toReal`, when
every product $`w(k) \cdot a(k)` with $`k \le n` is finite. An infinite weight among
$`w 0, \ldots, w n` makes the weighted mean $`0`. -/
private theorem weighted_hardy_term_le {p : ℝ} (hp : 0 < p) {w a : ℕ → ℝ≥0∞} {n : ℕ}
    (hwa : ∀ k ∈ range (n + 1), w k * a k ≠ ⊤) :
    w n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p ≤
      ENNReal.ofReal ((w n).toReal * ((∑ k ∈ range (n + 1), (w k).toReal * (a k).toReal) /
        ∑ k ∈ range (n + 1), (w k).toReal) ^ p) := by
  have hA : ∑ k ∈ range (n + 1), w k * a k =
      ENNReal.ofReal (∑ k ∈ range (n + 1), (w k).toReal * (a k).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
    exact sum_congr rfl fun k hk ↦ by rw [← ENNReal.toReal_mul, ENNReal.ofReal_toReal (hwa k hk)]
  rcases eq_or_ne (∑ k ∈ range (n + 1), w k) ⊤ with hW | hW
  · rw [hW, ENNReal.div_top, ENNReal.zero_rpow_of_pos hp, mul_zero]
    exact zero_le
  have hw : ∀ k ∈ range (n + 1), w k ≠ ⊤ := fun k hk ↦ ENNReal.sum_ne_top.1 hW k hk
  have hW' : ∑ k ∈ range (n + 1), w k = ENNReal.ofReal (∑ k ∈ range (n + 1), (w k).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ENNReal.toReal_nonneg]
    exact sum_congr rfl fun k hk ↦ (ENNReal.ofReal_toReal (hw k hk)).symm
  have hdiv : (∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k =
      ENNReal.ofReal ((∑ k ∈ range (n + 1), (w k).toReal * (a k).toReal) /
        ∑ k ∈ range (n + 1), (w k).toReal) := by
    rcases (sum_nonneg fun k (_ : k ∈ range (n + 1)) ↦ (w k).toReal_nonneg).eq_or_lt with h0 | h0
    · have hv := (sum_eq_zero_iff_of_nonneg fun k _ ↦ ENNReal.toReal_nonneg).1 h0.symm
      rw [hA, hW', ← h0, sum_eq_zero fun k hk ↦ by rw [hv k hk, zero_mul]]
      simp
    · rw [hA, hW', ENNReal.ofReal_div_of_pos h0]
  rw [hdiv, ← ENNReal.ofReal_toReal (hw n (self_mem_range_succ n)),
    ENNReal.ofReal_rpow_of_nonneg (sum_mul_div_sum_nonneg (fun k _ ↦ ENNReal.toReal_nonneg)
      fun k _ ↦ ENNReal.toReal_nonneg) hp.le,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- *Hardy's inequality for weighted series.* For $`p > 1` and all sequences {lean}`w`, {lean}`a` in
$`\mathbb{R}\ge0\infty`, the weighted means
$`\alpha_n = (\sum_{k \le n} w k a k) / \sum_{k \le n} w k` satisfy
$`\sum_n w_n \alpha_n^p \le (p / (p - 1))^p \sum_n w_n a_n^p`. A mean with vanishing total weight is
$`0`, one with infinite total weight is $`0` when the weighted sum is finite, and weights $`0` or
$`\infty` are allowed. -/
theorem tsum_hardy_weighted_le {p : ℝ} (hp : 1 < p) (w a : ℕ → ℝ≥0∞) :
    ∑' n, w n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' n, w n * a n ^ p := by
  have hp0 : 0 < p := by linarith
  have hC : 0 < (p / (p - 1)) ^ p := Real.rpow_pos_of_pos (div_pos hp0 (sub_pos.2 hp)) p
  rcases eq_or_ne (∑' n, w n * a n ^ p) ⊤ with h | h
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
    exact le_top
  have hfin : ∀ n, w n * a n ^ p ≠ ⊤ := ne_top_of_tsum_ne_top h
  -- A finite term `w n * a n ^ p` forces a finite product `w n * a n`.
  have hwa : ∀ n, w n * a n ≠ ⊤ := fun n hn ↦ by
    rcases ENNReal.mul_eq_top.1 hn with ⟨h0, ht⟩ | ⟨ht, h0⟩
    · exact hfin n (by rw [ht, ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top h0])
    · exact hfin n (by
        rw [ht, ENNReal.top_mul (by simp [ENNReal.rpow_eq_zero_iff, h0, hp0, hp0.le])])
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  have hreal := sum_range_hardy_weighted_le hp (N := N) (w := fun n ↦ (w n).toReal)
    (a := fun n ↦ (a n).toReal) (fun n _ ↦ ENNReal.toReal_nonneg) (fun n _ ↦ ENNReal.toReal_nonneg)
  calc _ ≤ ∑ n ∈ range N, ENNReal.ofReal ((w n).toReal *
        ((∑ k ∈ range (n + 1), (w k).toReal * (a k).toReal) /
          ∑ k ∈ range (n + 1), (w k).toReal) ^ p) :=
        sum_le_sum fun n _ ↦ weighted_hardy_term_le hp0 fun k _ ↦ hwa k
    _ ≤ ENNReal.ofReal ((p / (p - 1)) ^ p * ∑ n ∈ range N, (w n).toReal * (a n).toReal ^ p) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (sum_mul_div_sum_nonneg (fun k _ ↦ ENNReal.toReal_nonneg)
            fun k _ ↦ ENNReal.toReal_nonneg) p)]
        exact ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑ n ∈ range N, w n * a n ^ p := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
        congr 1
        exact sum_congr rfl fun n _ ↦ by
          rw [ENNReal.toReal_rpow, ← ENNReal.toReal_mul, ENNReal.ofReal_toReal (hfin n)]
    _ ≤ _ := by gcongr; exact sum_le_tsum _

end TauCeti
