/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import TauCeti.Analysis.SpecialFunctions.Integrals.AbsSin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral of {lean}`|Real.sinc|` over periods of the sine

Over the period $`[k\pi, (k + 1)\pi]`, where $`\int |\sin| = 2`
({name}`TauCeti.integral_abs_sin_add_pi`), the function $`|\operatorname{sinc}(u)| = |\sin(u)| / u`
integrates to between $`2 / ((k + 1)\pi)` and, for $`k \ge 1`, $`2 / (k\pi)`. Summed over the
periods, with $`H_n` Mathlib's harmonic number {forward_lean}`harmonic n`,

$`(2 / \pi) H_n \le \int_0^{n\pi} |\operatorname{sinc}|` and
$`\int_0^{(n + 1)\pi} |\operatorname{sinc}| \le \pi + (2 / \pi) H_n`,

so $`\int_0^{x} |\operatorname{sinc}|` grows like $`(2 / \pi) \log x`. These estimates give the
logarithmic growth of the $`L^1` norm of the Dirichlet kernel, whose modulus is close to a scaled
{lean}`|Real.sinc|`.

## Main results

* {forward}`TauCeti.integral_abs_sinc_le`, {forward}`TauCeti.two_div_le_integral_abs_sinc`: the
  bounds over one period.
* {forward}`TauCeti.two_div_pi_mul_harmonic_le_integral_abs_sinc`,
  {forward}`TauCeti.integral_abs_sinc_le_pi_add_two_div_pi_mul_harmonic`: the harmonic bounds.
-/

public section

open Real

namespace TauCeti

/-- For $`k \ge 1`, the integral of {lean}`|sinc|` over $`[k\pi, (k + 1)\pi]` is at most
$`2 / (k\pi)`. -/
theorem integral_abs_sinc_le {k : ℕ} (hk : k ≠ 0) :
    ∫ u in k * π..(k + 1) * π, |sinc u| ≤ 2 / (k * π) := by
  have hkπ : 0 < (k : ℝ) * π := by positivity
  have h2 := integral_abs_sin_add_pi (k * π)
  rw [← add_one_mul] at h2
  rw [← h2, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_mono_on (by nlinarith [pi_pos])
    (continuous_sinc.abs.intervalIntegrable _ _)
    ((continuous_sin.abs.div_const _).intervalIntegrable _ _) fun u hu ↦ ?_
  have hu₀ : 0 < u := hkπ.trans_le hu.1
  rw [sinc_of_ne_zero hu₀.ne', abs_div, abs_of_pos hu₀]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hkπ hu.1

/-- The integral of {lean}`|sinc|` over $`[k\pi, (k + 1)\pi]` is at least $`2 / ((k + 1)\pi)`. -/
theorem two_div_le_integral_abs_sinc (k : ℕ) :
    2 / ((k + 1) * π) ≤ ∫ u in k * π..(k + 1) * π, |sinc u| := by
  have h2 := integral_abs_sin_add_pi (k * π)
  rw [← add_one_mul] at h2
  rw [← h2, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_mono_on (by nlinarith [pi_pos])
    ((continuous_sin.abs.div_const _).intervalIntegrable _ _)
    (continuous_sinc.abs.intervalIntegrable _ _) fun u hu ↦ ?_
  have hu₀ : 0 ≤ u := (by positivity : (0 : ℝ) ≤ k * π).trans hu.1
  rcases hu₀.eq_or_lt with rfl | hu₀
  · simp
  rw [sinc_of_ne_zero hu₀.ne', abs_div, abs_of_pos hu₀]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hu₀ hu.2

/-- The integral of {lean}`|sinc|` over $`[0, n\pi]` is at least $`(2 / \pi) H_n`, with $`H_n` the
{lean}`n`-th harmonic number. -/
theorem two_div_pi_mul_harmonic_le_integral_abs_sinc (n : ℕ) :
    2 / π * harmonic n ≤ ∫ u in 0..n * π, |sinc u| := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := fun u ↦ |sinc u|)
    (μ := MeasureTheory.volume) (a := fun k : ℕ ↦ k * π) (n := n)
    fun _ _ ↦ continuous_sinc.abs.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] at h
  rw [← h, harmonic, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc 2 / π * ((((k + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) = 2 / ((k + 1) * π) := by
        push_cast
        field_simp
    _ ≤ _ := two_div_le_integral_abs_sinc k

/-- The integral of {lean}`|sinc|` over $`[0, (n + 1)\pi]` is at most $`\pi + (2 / \pi) H_n`, with
$`H_n` the {lean}`n`-th harmonic number: {lean}`|sinc| ≤ 1` on $`[0, \pi]`, and
$`|\operatorname{sinc}(u)| \le |\sin(u)| / (k\pi)` on $`[k\pi, (k + 1)\pi]`. -/
theorem integral_abs_sinc_le_pi_add_two_div_pi_mul_harmonic (n : ℕ) :
    ∫ u in 0..(n + 1) * π, |sinc u| ≤ π + 2 / π * harmonic n := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := fun u ↦ |sinc u|)
    (μ := MeasureTheory.volume) (a := fun k : ℕ ↦ k * π) (n := n + 1)
    fun _ _ ↦ continuous_sinc.abs.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] at h
  rw [← h, Finset.sum_range_succ', harmonic, Rat.cast_sum, Finset.mul_sum, add_comm π]
  gcongr with k
  · calc ∫ u in (k + 1 : ℕ) * π..((k + 1 : ℕ) + 1) * π, |sinc u| ≤ 2 / ((k + 1 : ℕ) * π) := by
          have := integral_abs_sinc_le (k := k + 1) (Nat.succ_ne_zero k)
          push_cast at this ⊢
          exact this
      _ = 2 / π * ((((k + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by
          push_cast
          field_simp
  · simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
    calc ∫ u in (0 : ℝ)..π, |sinc u| ≤ ∫ _ in (0 : ℝ)..π, (1 : ℝ) :=
          intervalIntegral.integral_mono_on pi_pos.le
            (continuous_sinc.abs.intervalIntegrable _ _) intervalIntegrable_const
            fun u _ ↦ abs_sinc_le_one u
      _ = π := by simp

end TauCeti
