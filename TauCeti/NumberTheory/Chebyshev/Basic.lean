/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Real.Sqrt
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.LcmUpto
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic helpers for Chebyshev's $`\theta` and $`\psi`

This file records elementary consequences of linear upper bounds $`\theta(y) \le c \cdot y` and
$`\psi(y) \le c \cdot y` on $`[2, \infty)` for Mathlib's Chebyshev functions {name}`Chebyshev.theta`
and {name}`Chebyshev.psi`. Since $`0 < \theta 2 \le \psi 2`, any such bound forces $`0 < c`, and
since both $`\theta` and $`\psi` vanish below $`2`, the linear bound extends automatically from
$`[2, \infty)` to $`[0, \infty)`.

The two summatory functions $`\sum_{n \le x} \Lambda(n) \log n` and
$`\sum_{n \le x} (\Lambda \cdot \Lambda)(n)` are written through $`\psi`: the first by Abel
summation, the second by Dirichlet's hyperbola method split at $`\sqrt{x}`. Together they reduce
Selberg's sum $`\sum_{n \le x} ((\Lambda \cdot \Lambda)(n) - \Lambda(n) \log n)` to values of
$`\psi`.

It also records the differences $`\psi(x) - \psi(y)` and $`\theta(x) - \theta(y)` for $`y \le x` as
sums over the integers, respectively the primes, of the interval $`(y, x]`.

## Main results

* {forward}`Chebyshev.pos_of_theta_le`, {forward}`Chebyshev.pos_of_psi_le`: positivity of $`c` from
  a linear upper bound on $`\theta` or $`\psi` on $`[2, \infty)`.
* {forward}`Chebyshev.theta_le_mul_of_nonneg`, {forward}`Chebyshev.psi_le_mul_of_nonneg`: extension
  of a linear upper bound on $`\theta` or $`\psi` from $`[2, \infty)` to $`[0, \infty)`.
* {forward}`Chebyshev.psi_sub_psi_eq_sum_Ioc`, {forward}`Chebyshev.theta_sub_theta_eq_sum_Ioc`: for
  $`y \le x`, the differences $`\psi(x) - \psi(y)` and $`\theta(x) - \theta(y)` as sums over the
  integers and primes of $`(y, x]`.
* {forward}`Chebyshev.theta_eq_sum_Ioc_ite`: $`\theta(x)` as a sum over all positive integers
  $`n \le x` of the prime indicator times $`\log n`.
* {forward}`Chebyshev.theta_ten`: $`\theta(10) = \log 210`.
* {forward}`Chebyshev.psi_le_mul_log_four`: the unconditional bound $`\psi x \le x \log 4` for
  $`x \ge 0`. It follows Mathlib's {name}`Chebyshev.theta_le_log4_mul_x`, with
  {name}`Nat.lcmUpto_le_four_pow` in place of {name}`primorial_le_four_pow`.
* {forward}`Chebyshev.sum_vonMangoldt_mul_log_eq_psi_mul_log_sub_integral`: Abel summation,
  $`\sum_{n \le x} \Lambda(n) \log n = \psi(x) \log x - \int_1^x \psi(t) dt / t`.
* {forward}`Chebyshev.sum_vonMangoldt_mul_vonMangoldt_eq_two_mul_sum_sub_sq`: Dirichlet's hyperbola
  method for $`\Lambda \cdot \Lambda`,
  $`\sum_{n \le x} (\Lambda \cdot \Lambda)(n) = 2 \sum_{a \le \sqrt{x}} \Lambda(a) \psi(x / a) - \psi(\sqrt{x})^2`.
* {forward}`Chebyshev.psi_natCast_eq_sum_Icc`: $`\psi(N) = \sum_{n=1}^N \Lambda(n)` for natural
  $`N`, and {forward}`Chebyshev.sum_Icc_vonMangoldt_sq_le`: the second moment
  $`\sum_{n=1}^N \Lambda(n)^2 \le \psi(N) \log N`.
-/

public section

open Finset Real
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace Chebyshev

/-- Any linear upper bound {forward_lean}`θ y ≤ c * y` on $`[2, \infty)` forces $`0 < c`. -/
theorem pos_of_theta_le {c : ℝ} (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) : 0 < c :=
  pos_of_mul_pos_left ((theta_pos le_rfl).trans_le (hθ 2 le_rfl)) zero_le_two

/-- Any linear upper bound {forward_lean}`ψ y ≤ c * y` on $`[2, \infty)` forces $`0 < c`. -/
theorem pos_of_psi_le {c : ℝ} (hψ : ∀ y, 2 ≤ y → ψ y ≤ c * y) : 0 < c :=
  pos_of_theta_le fun y hy ↦ (theta_le_psi y).trans (hψ y hy)

/-- Extending a linear upper bound {forward_lean}`θ t ≤ c * t` from $`[2, \infty)` to
$`[0, \infty)`. -/
theorem theta_le_mul_of_nonneg {c y : ℝ} (hy : 0 ≤ y)
    (hθ : ∀ t, 2 ≤ t → θ t ≤ c * t) : θ y ≤ c * y := by
  rcases lt_or_ge y 2 with hy2 | hy2
  · rw [theta_eq_zero_of_lt_two hy2]
    exact mul_nonneg (pos_of_theta_le hθ).le hy
  · exact hθ y hy2

/-- Extending a linear upper bound {forward_lean}`ψ t ≤ c * t` from $`[2, \infty)` to
$`[0, \infty)`. -/
theorem psi_le_mul_of_nonneg {c y : ℝ} (hy : 0 ≤ y) (hψ : ∀ t, 2 ≤ t → ψ t ≤ c * t) :
    ψ y ≤ c * y := by
  rcases lt_or_ge y 2 with hy2 | hy2
  · rw [psi_eq_zero_of_lt_two hy2]
    exact mul_nonneg (pos_of_psi_le hψ).le hy
  · exact hψ y hy2

/-- At a natural cutoff, $`\psi(N)` is the sum of $`\Lambda(n)` over $`1 \le n \le N`. -/
theorem psi_natCast_eq_sum_Icc (N : ℕ) : ψ N = ∑ n ∈ Icc 1 N, Λ n := by
  rw [psi, Nat.floor_natCast, ← Icc_add_one_left_eq_Ioc, zero_add]

/-- The second moment of the von Mangoldt function: $`\sum_{n=1}^N \Lambda(n)^2 \le \psi(N) \log N`,
since $`\Lambda(n) \le \log n \le \log N` for $`n \le N`. -/
theorem sum_Icc_vonMangoldt_sq_le (N : ℕ) : ∑ n ∈ Icc 1 N, Λ n ^ 2 ≤ ψ N * log N := by
  rw [psi_natCast_eq_sum_Icc, sum_mul]
  gcongr with n hn
  rw [sq]
  gcongr
  have hn := mem_Icc.1 hn
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2))

/-! ### Differences over an interval -/

/-- For $`y \le x`, $`\psi(x) - \psi(y)` is the sum of $`\Lambda(n)` over the integers
$`y < n \le x`. -/
theorem psi_sub_psi_eq_sum_Ioc {y x : ℝ} (hyx : y ≤ x) :
    ψ x - ψ y = ∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, Λ n := by
  rw [psi, psi, ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hyx), add_sub_cancel_left]

/-- $`\theta(x)` as a sum over the positive integers $`n \le x` of $`\log n` on primes and $`0`
elsewhere. -/
theorem theta_eq_sum_Ioc_ite (x : ℝ) :
    θ x = ∑ n ∈ Ioc 0 ⌊x⌋₊, if n.Prime then log n else 0 := by
  rw [theta, sum_filter]

/-- For $`y \le x`, $`\theta(x) - \theta(y)` is the sum of $`\log p` over the primes $`y < p \le x`.
-/
theorem theta_sub_theta_eq_sum_Ioc {y x : ℝ} (hyx : y ≤ x) :
    θ x - θ y = ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, log p := by
  rw [theta, theta, sum_filter, sum_filter, sum_filter,
    ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hyx), add_sub_cancel_left]

/-- $`\theta(10) = \log 210`, the logarithm of the primorial $`2 \cdot 3 \cdot 5 \cdot 7`. -/
theorem theta_ten : θ 10 = log 210 := by
  rw [theta_eq_log_primorial, show ⌊(10 : ℝ)⌋₊ = 10 by norm_num,
    show primorial 10 = 210 by decide]
  norm_num

/-- Chebyshev's bound for the second Chebyshev function: $`\psi x \le x \log 4` for every real
cutoff $`x \ge 0`. -/
theorem psi_le_mul_log_four {x : ℝ} (hx : 0 ≤ x) : ψ x ≤ x * Real.log 4 := by
  rw [psi_eq_psi_coe_floor, psi_eq_log_lcmUpto]
  calc
    _ ≤ Real.log ((4 : ℝ) ^ ⌊x⌋₊) := Real.log_le_log
      (Nat.cast_pos.mpr (Nat.lcmUpto_pos _)) (by exact_mod_cast Nat.lcmUpto_le_four_pow ⌊x⌋₊)
    _ = (⌊x⌋₊ : ℝ) * Real.log 4 := Real.log_pow ..
    _ ≤ x * Real.log 4 := mul_le_mul_of_nonneg_right (Nat.floor_le hx)
      (Real.log_nonneg (by norm_num))

/-! ### Summatory functions of $`\Lambda \log` and $`\Lambda \cdot \Lambda` -/

/-- *Abel summation for $`\Lambda \log`*: for every real {lean}`x`,
$`\sum_{n \le x} \Lambda(n) \log n = \psi(x) \log x - \int_1^x \psi(t) dt / t`. For $`x < 1` both
sides vanish, since $`\psi` vanishes on $`[x, 1]`. -/
theorem sum_vonMangoldt_mul_log_eq_psi_mul_log_sub_integral (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * log n = ψ x * log x - ∫ t in (1 : ℝ)..x, ψ t / t := by
  rcases lt_or_ge x 1 with hx | hx
  · have hI : ∫ t in (1 : ℝ)..x, ψ t / t = ∫ _ in (1 : ℝ)..x, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_ge hx.le] at ht
        rw [psi_eq_zero_of_le_one ht.2, zero_div]
    simp [hI, Nat.floor_eq_zero.2 hx, psi_eq_zero_of_le_one hx.le]
  have hint : MeasureTheory.IntegrableOn (deriv log) (Set.Icc 1 x) := by
    rw [deriv_log']
    exact (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc 1 x) ↦
      (one_pos.trans_le ht.1).ne').integrableOn_Icc
  have h := sum_mul_eq_sub_sub_integral_mul Λ zero_le_one hx
    (fun t ht ↦ differentiableAt_log (one_pos.trans_le ht.1).ne') hint
  rw [Nat.floor_one, log_one, zero_mul, sub_zero, ← psi_eq_sum_Icc,
    ← intervalIntegral.integral_of_le hx, deriv_log'] at h
  simp_rw [← psi_eq_sum_Icc, inv_mul_eq_div] at h
  -- The term `n = 1` of the sum over `Ioc 0 ⌊x⌋₊` vanishes, as `log 1 = 0`.
  have hsub : ∑ n ∈ Ioc 1 ⌊x⌋₊, Λ n * log n = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * log n := by
    refine sum_subset (Ioc_subset_Ioc_left zero_le_one) fun n hn hn1 ↦ ?_
    have : n = 1 := by simp only [mem_Ioc] at hn hn1; omega
    simp [this]
  rw [← hsub, mul_comm (ψ x)]
  simp_rw [mul_comm (Λ _)]
  exact h

/-- *Dirichlet's hyperbola method for $`\Lambda \cdot \Lambda`*: for every real {lean}`x`,
$`\sum_{n \le x} (\Lambda \cdot \Lambda)(n) = 2 \sum_{a \le \sqrt{x}} \Lambda(a) \psi(x / a) - \psi(\sqrt{x})^2`.
-/
theorem sum_vonMangoldt_mul_vonMangoldt_eq_two_mul_sum_sub_sq (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ * Λ) n = 2 * ∑ a ∈ Ioc 0 ⌊√x⌋₊, Λ a * ψ (x / a) - ψ √x ^ 2 := by
  have h := ArithmeticFunction.sum_Ioc_mul_add_mul_eq_sum_sum_add_sum_sum Λ Λ
    (Nat.sqrt_le ⌊x⌋₊) (Nat.lt_succ_sqrt ⌊x⌋₊)
  have hψ (a : ℕ) : ψ (x / a) = ∑ b ∈ Ioc 0 (⌊x⌋₊ / a), Λ b := by
    rw [psi, Nat.floor_div_natCast]
  have hcomm : ∑ b ∈ Ioc 0 ⌊x⌋₊.sqrt, (∑ a ∈ Ioc 0 (⌊x⌋₊ / b), Λ a) * Λ b =
      ∑ b ∈ Ioc 0 ⌊x⌋₊.sqrt, Λ b * ∑ a ∈ Ioc 0 (⌊x⌋₊ / b), Λ a :=
    sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt_floor, psi, Real.nat_floor_real_sqrt_eq_nat_sqrt_floor]
  simp_rw [hψ]
  linear_combination h + hcomm

end Chebyshev
