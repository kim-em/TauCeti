/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev

import TauCeti.NumberTheory.AbelSummation
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import scripts.DocRoles

set_option doc.verso true

/-!
# Riemann's weighted prime count

Riemann's prime-power counting function is $`\pi\cdot(x) = \sum_{n \le x} \Lambda(n) / \log n`.
Since $`\Lambda(p^k) / \log (p^k) = 1 / k`, it counts each prime power $`p^k \le x` with weight
$`1 / k`, so that $`\pi\cdot(x) = \sum_{k \ge 1} \pi(x^{1 / k}) / k` for $`x \ge 0`, a sum with
finitely many nonzero terms. It is the prime count to which the explicit formula for $`\psi`
transfers with no $`\psi - \theta` correction: Abel summation against $`\psi` gives
$`\pi^*(x) = \psi(x) / \log x + \int_2^x \psi(t) / (t \log^2 t) \, dt` for every real $`x`, the
analogue of {name}`Chebyshev.primeCounting_eq_theta_div_log_add_integral` for $`\pi` and $`\theta`.

## Main results

* {forward}`TauCeti.riemannPrimeCount`: the function $`\pi^*`.
* {forward}`TauCeti.riemannPrimeCount_eq_sum_primeCounting`:
  $`\pi\cdot(x) = \sum_{1 \le k \le \log x / \log 2} \pi(x^{1/k}) / k` for $`x \ge 0`, and
  {forward}`TauCeti.riemannPrimeCount_eq_tsum` the same sum over all $`k \ge 1`.
* {forward}`TauCeti.riemannPrimeCount_eq_psi_div_log_add_integral`: the Abel summation identity
  above.

## References

* B. Riemann, _Über die Anzahl der Primzahlen unter einer gegebenen Grösse_ (1859). Riemann's
  $`f(x)` is the half-weight version $`\pi^*_0`
  ({name (scope := "TauCeti.NumberTheory.Chebyshev.HalfWeight")}`TauCeti.riemannPrimeCountHalf`),
  which takes the average of the left and right limits at a jump; $`\pi^*` is its right-continuous
  counterpart.
* The grouping by exponent uses Mathlib's {name}`Chebyshev.sum_PrimePow_eq_sum_sum`, and the Abel
  summation is the instance $`c = \Lambda` of {name}`TauCeti.sum_Icc_div_log_eq`.
-/

public section

open Finset Real
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace TauCeti

/-- *Riemann's prime-power counting function* $`\pi\cdot(x) = \sum_{n \le x} \Lambda(n) / \log n`:
each prime power $`p^k \le x` is counted with weight $`1 / k`. It vanishes for $`x < 2`. -/
noncomputable def riemannPrimeCount (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / log n

theorem riemannPrimeCount_def (x : ℝ) :
    riemannPrimeCount x = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / log n := (rfl)

theorem riemannPrimeCount_nonneg (x : ℝ) : 0 ≤ riemannPrimeCount x :=
  sum_nonneg fun n _ ↦ ArithmeticFunction.vonMangoldt.div_log_nonneg n

theorem riemannPrimeCount_mono : Monotone riemannPrimeCount := fun _ _ hxy ↦
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.floor_mono hxy))
    fun n _ _ ↦ ArithmeticFunction.vonMangoldt.div_log_nonneg n

theorem riemannPrimeCount_eq_riemannPrimeCount_coe_floor (x : ℝ) :
    riemannPrimeCount x = riemannPrimeCount ⌊x⌋₊ := by
  simp [riemannPrimeCount_def]

theorem riemannPrimeCount_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : riemannPrimeCount x = 0 := by
  refine sum_eq_zero fun n hn ↦ ?_
  have h2 := Nat.floor_lt' (n := 2) two_ne_zero |>.mpr (by exact_mod_cast hx)
  obtain rfl | rfl : n = 0 ∨ n = 1 := by have := (mem_Ioc.mp hn).2; omega
  · rw [ArithmeticFunction.map_zero, zero_div]
  · rw [ArithmeticFunction.vonMangoldt_apply_one, zero_div]

/-- $`\pi\cdot(x) = \sum_{1 \le k \le N} \pi(x^{1/k}) / k` for $`x \ge 0` and any
{lean}`N ≥ ⌊log x / log 2⌋₊`. -/
theorem riemannPrimeCount_eq_sum_primeCounting' {x : ℝ} (hx : 0 ≤ x) {N : ℕ}
    (hN : ⌊log x / log 2⌋₊ ≤ N) :
    riemannPrimeCount x = ∑ k ∈ Icc 1 N, (Nat.primeCounting ⌊x ^ ((1 : ℝ) / k)⌋₊ : ℝ) / k := by
  have hΛ : ∀ n, Λ n / log n = if IsPrimePow n then Λ n / log n else 0 := fun n ↦ by
    split_ifs with h
    · rfl
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, zero_div]
  rw [riemannPrimeCount_def, sum_congr rfl fun n _ ↦ hΛ n, ← sum_filter,
    Chebyshev.sum_PrimePow_eq_sum_sum' _ hx hN]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_congr rfl fun p hp ↦ ArithmeticFunction.vonMangoldt.div_log_prime_pow
      (mem_filter.mp hp).2 k, sum_const, nsmul_eq_mul, ← Nat.primesLE_eq_filter_Ioc_zero,
    Nat.primesLE_card_eq_primeCounting, mul_one_div]

/-- *Riemann's weighted count as a sum of prime counts*:
$`\pi\cdot(x) = \sum_{1 \le k \le \log x / \log 2} \pi(x^{1/k}) / k` for $`x \ge 0`. -/
theorem riemannPrimeCount_eq_sum_primeCounting {x : ℝ} (hx : 0 ≤ x) :
    riemannPrimeCount x =
      ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, (Nat.primeCounting ⌊x ^ ((1 : ℝ) / k)⌋₊ : ℝ) / k :=
  riemannPrimeCount_eq_sum_primeCounting' hx le_rfl

/-- $`\pi\cdot(x) = \sum_{k \ge 1} \pi(x^{1/k}) / k` for $`x \ge 0`, the terms with $`x^{1/k} < 2`
being zero. -/
theorem riemannPrimeCount_eq_tsum {x : ℝ} (hx : 0 ≤ x) :
    riemannPrimeCount x =
      ∑' k : ℕ, (Nat.primeCounting ⌊x ^ ((1 : ℝ) / (k + 1))⌋₊ : ℝ) / (k + 1) := by
  set K := ⌊log x / log 2⌋₊
  set g : ℕ → ℝ := fun k ↦ (Nat.primeCounting ⌊x ^ ((1 : ℝ) / (k + 1))⌋₊ : ℝ) / (k + 1)
  -- Every term beyond the `K`-th is the difference of two equal groupings of `π*(x)`.
  have hg : ∀ k ∉ range K, g k = 0 := fun k hk ↦ by
    have hK : K ≤ k := by simpa using hk
    have h := (riemannPrimeCount_eq_sum_primeCounting' hx (N := k + 1) (by omega)).symm.trans
      (riemannPrimeCount_eq_sum_primeCounting' hx (N := k) hK)
    rw [sum_Icc_succ_top (by omega), add_eq_left] at h
    simpa [g] using h
  rw [tsum_eq_sum hg, riemannPrimeCount_eq_sum_primeCounting hx, ← Ico_add_one_right_eq_Icc,
    range_eq_Ico, ← sum_Ico_add' (a := 0) (c := 1)]
  simp [g, K]

/-- *Abel summation for Riemann's weighted count*: for every real {lean}`x`,
$`\pi^*(x) = \psi(x) / \log x + \int_2^x \psi(t) / (t \log^2 t) \, dt`. For $`x < 2` all three terms
vanish. -/
theorem riemannPrimeCount_eq_psi_div_log_add_integral (x : ℝ) :
    riemannPrimeCount x = ψ x / log x + ∫ t in 2..x, ψ t / (t * log t ^ 2) := by
  have hψ (t : ℝ) : ∑ k ∈ Icc 2 ⌊t⌋₊, Λ k = ψ t := by
    rw [Chebyshev.psi_eq_sum_Icc]
    refine sum_subset (Icc_subset_Icc_left (by norm_num)) fun k hk hk2 ↦ ?_
    obtain rfl | rfl : k = 0 ∨ k = 1 := by simp only [mem_Icc] at hk hk2; omega
    all_goals simp
  have hsum : riemannPrimeCount x = ∑ k ∈ Icc 2 ⌊x⌋₊, Λ k / log k := by
    rw [riemannPrimeCount_def]
    refine (sum_subset (fun k hk ↦ ?_) fun k hk hk2 ↦ ?_).symm
    · simp only [mem_Icc, mem_Ioc] at hk ⊢; omega
    · obtain rfl : k = 1 := by simp only [mem_Icc, mem_Ioc] at hk hk2; omega
      simp
  -- For `x < 2` the oriented integral sees `ψ` only below `2` (up to the null set `{2}`).
  have hint : ∫ t in Set.Ioc 2 x, ψ t * (t⁻¹ / log t ^ 2) =
      ∫ t in 2..x, ψ t / (t * log t ^ 2) := by
    rcases le_or_gt 2 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
    · rw [Set.Ioc_eq_empty_of_le hx.le, MeasureTheory.setIntegral_empty,
        intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
      filter_upwards [MeasureTheory.volume.ae_ne 2] with t ht htI
      rw [Set.uIoc_of_ge hx.le] at htI
      rw [Chebyshev.psi_eq_zero_of_lt_two (lt_of_le_of_ne htI.2 ht), zero_div]
  rw [hsum, sum_Icc_div_log_eq Λ x]
  simp_rw [hψ]
  rw [hint]

end TauCeti
