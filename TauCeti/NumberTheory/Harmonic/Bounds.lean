/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds on harmonic-type sums

From Mathlib's harmonic-number bound $`\operatorname{harmonic}(n) \le 1 + \log n`
({name}`harmonic_le_one_add_log`), the tail sum
{forward_lean}`∑ k ∈ Finset.Ioc 1 (n : ℕ), (k : ℝ)⁻¹` is at most $`\log n`, so bounding
$`\log k \le \log n` yields $`\sum_{k=1}^n (\log k) / k \le (\log n)^2` for every natural number
$`n`.

Near the line $`\sigma = 1`, for any $`c \ge 0` and $`\sigma \ge 1 - c / \log n`, each term
satisfies $`k^{-\sigma} \le k^{-1} \cdot n^{c / \log n} = \exp c / k`, giving
$`\sum_{k=1}^n (\log k) k^{-\sigma} \le \exp c \cdot (\log n)^2` for every $`n : \mathbb{N}` (the
cases $`n = 0, 1` reduce to $`0 \le 0`). These bounds control the finite initial Dirichlet
polynomial of $`L'(\sigma, \chi)` after partial summation up to the level $`N`.

Differences of harmonic numbers are logarithms up to the end terms: for $`a \le b`,
$`\log ((b + 1) / (a + 1)) \le H_b - H_a`, and $`H_b - H_a \le \log (b / a)` when moreover
$`a \ne 0`. Both come from the monotonicity of Mathlib's two sequences converging to the
Euler–Mascheroni constant, $`H_n - \log (n + 1)` increasing and $`H_n - \log n` decreasing.

The same Mathlib bound controls any sum of reciprocals $`\sum_{i \in s} (d i)^{-1}` whose positive
denominators are distinct elements of $`[1, m]`: those reciprocals form a subfamily of the harmonic
sum $`\sum_{j=1}^m 1/j`.

In the other direction, $`\log (1 + t) \le t` telescopes along an arithmetic progression: for
$`a > 0` and $`d \ge 0`, $`\log (a + n d) - \log a \le d \sum_{i < n} 1/(a + i d)`. For $`a = 1`,
$`d = 2` this is $`\log (2 n + 1) \le 2 \sum_{i < n} 1/(2 i + 1)`, the odd-denominator analogue of
Mathlib's {name}`log_add_one_le_harmonic`.

## Main results

* {forward}`Nat.sum_Icc_log_div_le_log_sq`:
  {forward_lean}`∑ k ∈ Finset.Icc 1 (n : ℕ), Real.log k / k ≤ (Real.log n) ^ 2` for all
  $`n : \mathbb{N}`.
* {forward}`Nat.sum_Icc_log_mul_rpow_neg_le_exp_mul_log_sq`:
  {forward_lean}`∑ k ∈ Finset.Icc 1 (n : ℕ), Real.log k * (k : ℝ) ^ (-σ : ℝ) ≤ Real.exp c * (Real.log n) ^ 2`
  for all $`n : \mathbb{N}`, $`0 \le c`, and {forward_lean}`1 - c / Real.log n ≤ σ`.
* {forward}`Finset.sum_inv_le_one_add_log_of_injOn`: if $`d i \le m` on a finite set $`s` and $`d`
  is injective on the points of $`s` where it is positive, then
  $`\sum_{i \in s} (d i)^{-1} \le 1 + \log m`.
* {forward}`Finset.sum_inv_tsub_add_tsub_le_two_mul_harmonic`: reciprocal distances from an interval
  contribute at most one harmonic sum on each side.
* {forward}`TauCeti.log_add_one_div_add_one_le_harmonic_sub_harmonic` and
  {forward}`TauCeti.harmonic_sub_harmonic_le_log_div`: the two logarithmic bounds on $`H_b - H_a`.
* {forward}`TauCeti.log_add_mul_sub_log_le_mul_sum_range_inv`: for $`a > 0` and $`d \ge 0`,
  $`\log (a + n d) - \log a \le d \sum_{i < n} 1/(a + i d)`.
* {forward}`TauCeti.cast_tsub_add_tsub_le_abs_sub_of_mem_Icc`: the natural distance to an interval
  is a lower bound on the distance to any real point of that interval.
-/

public section

open Finset

namespace Nat

/-- For every natural number {lean}`n`, $`\sum_{k=1}^n (\log k) / k \le (\log n)^2`. -/
theorem sum_Icc_log_div_le_log_sq (n : ℕ) :
    ∑ k ∈ Icc 1 n, Real.log k / (k : ℝ) ≤ Real.log n ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (1 : ℝ) ≤ n := mod_cast hn
  have hsplit : ∑ k ∈ Icc 1 n, Real.log k / (k : ℝ) =
      ∑ k ∈ Ioc 1 n, Real.log k * (k : ℝ)⁻¹ := by
    rw [← sum_erase_add (Icc 1 n) _ (left_mem_Icc.mpr hn), Nat.cast_one, Real.log_one,
      zero_div, add_zero, Icc_erase_left]
    refine sum_congr rfl fun k _ ↦ div_eq_mul_inv _ _
  have hharm : ∑ k ∈ Ioc 1 n, (k : ℝ)⁻¹ ≤ Real.log n := by
    have hh := harmonic_le_one_add_log n
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
    rw [← sum_erase_add (Icc 1 n) _ (left_mem_Icc.mpr hn), Nat.cast_one, inv_one,
      Icc_erase_left] at hh
    linarith
  rw [hsplit]
  calc
    ∑ k ∈ Ioc 1 n, Real.log k * (k : ℝ)⁻¹
      ≤ ∑ k ∈ Ioc 1 n, Real.log n * (k : ℝ)⁻¹ := by
        refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hk' := mem_Ioc.mp hk
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
          (by exact_mod_cast hk'.2)
    _ = Real.log n * ∑ k ∈ Ioc 1 n, (k : ℝ)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ Real.log n * Real.log n := mul_le_mul_of_nonneg_left hharm (Real.log_nonneg hn')
    _ = Real.log n ^ 2 := (sq _).symm

/-- For every $`n : \mathbb{N}`, $`0 \le c`, and $`\sigma \ge 1 - c / \log n`,
$`\sum_{k=1}^n (\log k) k^{-\sigma} \le \exp c \cdot (\log n)^2`. -/
theorem sum_Icc_log_mul_rpow_neg_le_exp_mul_log_sq (n : ℕ) {c σ : ℝ} (hc : 0 ≤ c)
    (hσ : 1 - c / Real.log n ≤ σ) :
    ∑ k ∈ Icc 1 n, Real.log k * (k : ℝ) ^ (-σ) ≤ Real.exp c * Real.log n ^ 2 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hn_pow : (n : ℝ) ^ (c / Real.log n) = Real.exp c := by
    rw [Real.rpow_def_of_pos hn0, mul_div_cancel₀ _ hlog_pos.ne']
  calc
    ∑ k ∈ Icc 1 n, Real.log k * (k : ℝ) ^ (-σ)
      ≤ ∑ k ∈ Icc 1 n, Real.exp c * (Real.log k / k) := by
        refine sum_le_sum fun k hk ↦ ?_
        have hk1 : (1 : ℝ) ≤ k := mod_cast (mem_Icc.mp hk).1
        have hkn : (k : ℝ) ≤ n := mod_cast (mem_Icc.mp hk).2
        have hk0 : (0 : ℝ) < k := zero_lt_one.trans_le hk1
        have hrpow : (k : ℝ) ^ (-σ) ≤ Real.exp c / k := by
          calc
            (k : ℝ) ^ (-σ) ≤ (k : ℝ) ^ (-1 + c / Real.log n) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
            _ = (k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ (c / Real.log n) := Real.rpow_add hk0 _ _
            _ ≤ (k : ℝ)⁻¹ * (n : ℝ) ^ (c / Real.log n) := by
              rw [Real.rpow_neg_one]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hk0.le hkn (div_nonneg hc hlog_pos.le)) (by positivity)
            _ = Real.exp c / k := by rw [hn_pow, div_eq_mul_inv, mul_comm]
        calc
          Real.log k * (k : ℝ) ^ (-σ) ≤ Real.log k * (Real.exp c / k) :=
            mul_le_mul_of_nonneg_left hrpow (Real.log_nonneg hk1)
          _ = Real.exp c * (Real.log k / k) := by ring
    _ = Real.exp c * ∑ k ∈ Icc 1 n, Real.log k / (k : ℝ) := (mul_sum _ _ _).symm
    _ ≤ Real.exp c * Real.log n ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_Icc_log_div_le_log_sq n) (Real.exp_nonneg c)

end Nat

namespace TauCeti

/-- For $`a \le b`, the harmonic difference $`H_b - H_a = 1/(a + 1) + \cdots + 1/b` is at least
$`\log ((b + 1) / (a + 1))`. -/
theorem log_add_one_div_add_one_le_harmonic_sub_harmonic {a b : ℕ} (hab : a ≤ b) :
    Real.log ((b + 1) / (a + 1)) ≤ (harmonic b : ℝ) - harmonic a := by
  have h := Real.strictMono_eulerMascheroniSeq.monotone hab
  rw [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq] at h
  rw [Real.log_div (by positivity) (by positivity)]
  linarith

/-- For $`0 < a \le b`, the harmonic difference $`H_b - H_a = 1/(a + 1) + \cdots + 1/b` is at most
$`\log (b / a)`. -/
theorem harmonic_sub_harmonic_le_log_div {a b : ℕ} (ha : a ≠ 0) (hab : a ≤ b) :
    (harmonic b : ℝ) - harmonic a ≤ Real.log (b / a) := by
  have hb : b ≠ 0 := by omega
  have h := Real.strictAnti_eulerMascheroniSeq'.antitone hab
  simp only [Real.eulerMascheroniSeq', ha, hb, ↓reduceIte] at h
  rw [Real.log_div (by exact_mod_cast hb) (by exact_mod_cast ha)]
  linarith

/-- The reciprocals of an arithmetic progression $`a, a + d, \ldots, a + (n - 1) d` with $`a > 0`
and $`d \ge 0` bound a logarithm from above (equivalently, their sum is at least a logarithm):
$`\log (a + n d) - \log a \le d \sum_{i < n} 1/(a + i d)`. -/
theorem log_add_mul_sub_log_le_mul_sum_range_inv {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (n : ℕ) :
    Real.log (a + n * d) - Real.log a ≤ d * ∑ i ∈ range n, (a + i * d)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Each step is `log (1 + t) ≤ t` with `t = d / (a + n d)`.
    have hpos : 0 < a + n * d := by positivity
    have hstep : Real.log (a + (n + 1 : ℕ) * d) - Real.log (a + n * d) ≤ d * (a + n * d)⁻¹ := by
      rw [← Real.log_div (by positivity) hpos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
      push_cast
      field_simp
      ring
    rw [sum_range_succ, mul_add]
    linarith

/-- The natural distance from {lean}`n` to $`[a, b]` is no larger than its real distance to any
point $`x \in [a, b]`. -/
theorem cast_tsub_add_tsub_le_abs_sub_of_mem_Icc {a b n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) b) :
    ((a - n : ℕ) + (n - b : ℕ) : ℝ) ≤ |x - n| := by
  have hab : a ≤ b := Nat.cast_le.mp (hx.1.trans hx.2)
  rcases le_or_gt n a with h | h
  · rw [Nat.sub_eq_zero_of_le (h.trans hab), Nat.cast_zero, add_zero, Nat.cast_sub h]
    exact (sub_le_sub_right hx.1 _).trans (le_abs_self _)
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, zero_add]
    rcases le_or_gt b n with hbn | hbn
    · rw [Nat.cast_sub hbn, abs_sub_comm]
      exact (sub_le_sub_left hx.2 _).trans (le_abs_self _)
    · rw [Nat.sub_eq_zero_of_le hbn.le, Nat.cast_zero]
      exact abs_nonneg _

end TauCeti

namespace Finset

/-- A map {lean}`d` into $`[0, m]` that is injective where it is positive has
{lean}`∑ i ∈ s, (d i : ℝ)⁻¹ ≤ 1 + Real.log m` over any finite set {lean}`s`: its positive values are
distinct elements of $`[1, m]`. -/
theorem sum_inv_le_one_add_log_of_injOn {ι : Type*} (s : Finset ι) (m : ℕ) (d : ι → ℕ)
    (hd : ∀ i ∈ s, d i ≤ m) (hi : Set.InjOn d ↑(s.filter (fun i ↦ 0 < d i))) :
    (∑ i ∈ s, (d i : ℝ)⁻¹) ≤ 1 + Real.log m := by
  rw [← sum_filter_add_sum_filter_not _ (fun i ↦ 0 < d i)]
  have hz : (∑ i ∈ s.filter (fun i ↦ ¬0 < d i), (d i : ℝ)⁻¹) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [Nat.eq_zero_of_not_pos (mem_filter.mp hi).2]
  rw [hz, add_zero, ← sum_image (f := fun j : ℕ ↦ (j : ℝ)⁻¹) hi]
  refine (sum_le_sum_of_subset_of_nonneg (t := Icc 1 m) ?_ (fun n _ _ ↦ by positivity)).trans ?_
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨(mem_filter.mp hi).2, hd i (mem_filter.mp hi).1⟩
  · simpa only [harmonic_eq_sum_Icc (n := m), Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log m

/-- If all distances from a natural interval $`[a, b]` to points of {lean}`s` are at most {lean}`N`,
the reciprocal distances sum to at most {lean}`2 * harmonic N`: each positive distance occurs at
most once on each side. Points in the interval contribute zero. -/
theorem sum_inv_tsub_add_tsub_le_two_mul_harmonic (s : Finset ℕ) {a b N : ℕ} (hab : a ≤ b)
    (hs : ∀ n ∈ s, (a - n) + (n - b) ≤ N) :
    (∑ n ∈ s, ((a - n : ℕ) + (n - b : ℕ) : ℝ)⁻¹) ≤ 2 * (harmonic N : ℝ) := by
  rw [← sum_filter_add_sum_filter_not s (· < a)]
  have hright :
      (∑ n ∈ s.filter (fun n ↦ ¬ n < a), ((a - n : ℕ) + (n - b : ℕ) : ℝ)⁻¹) =
        ∑ n ∈ s.filter (b < ·), ((a - n : ℕ) + (n - b : ℕ) : ℝ)⁻¹ := by
    symm
    apply sum_subset
    · intro n hn
      obtain ⟨hns, hn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hns, by omega⟩
    · intro n hn hnb
      obtain ⟨hns, hn⟩ := mem_filter.mp hn
      have hbn : n ≤ b := by simpa [hns] using hnb
      simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hn), Nat.sub_eq_zero_of_le hbn]
  rw [hright, harmonic_eq_sum_Icc, Rat.cast_sum, two_mul]
  push_cast
  refine add_le_add (sum_le_sum_of_injOn (a - ·) ?_ ?_ ?_ (fun _ _ _ ↦ by positivity))
    (sum_le_sum_of_injOn (· - b) ?_ ?_ ?_ (fun _ _ _ ↦ by positivity))
  · intro i hi j hj heq
    simp only [mem_coe, mem_filter] at hi hj
    dsimp at heq
    omega
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    obtain ⟨hns, hn⟩ := mem_filter.mp hn
    have hd := hs n hns
    exact mem_Icc.mpr (by omega)
  · intro n hn
    have hnb : n ≤ b := (mem_filter.mp hn).2.le.trans hab
    simp [Nat.sub_eq_zero_of_le hnb]
  · intro i hi j hj heq
    simp only [mem_coe, mem_filter] at hi hj
    dsimp at heq
    omega
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    obtain ⟨hns, hn⟩ := mem_filter.mp hn
    have hd := hs n hns
    exact mem_Icc.mpr (by omega)
  · intro n hn
    have han : a ≤ n := hab.trans (mem_filter.mp hn).2.le
    simp [Nat.sub_eq_zero_of_le han]

end Finset
