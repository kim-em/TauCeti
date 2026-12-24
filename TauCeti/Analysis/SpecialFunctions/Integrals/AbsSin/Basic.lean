/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral of $`|\sin|` over a period

The rectified sine $`|\sin|` is $`\pi`-periodic and equals $`\sin` on $`[0, \pi]`, so its integral
over any interval of length $`\pi` is $`\int_0^{\pi} \sin = 2`, and over any interval of length
$`2\pi` it is $`4`. Shifting by $`\pi/2` gives the same value
$`\int_0^{\pi} |\cos \theta| \, d\theta = 2` for the rectified cosine, and periodicity gives
$`\int_0^{\pi} |\cos (k\theta)| \, d\theta = 2` for every natural $`k \ne 0`.

Since $`|\sin|` is $`1`-Lipschitz, it varies by at most $`2\pi/n` on each cell of the uniform
subdivision of a period into $`n` cells, so the general left-endpoint error bound
{name}`TauCeti.intervalIntegral.norm_riemannSum_sub_integral_le` shows that the Riemann sum of
$`|\sin|` at the $`n` equally spaced points $`\varphi + 2\pi j/n`, $`j < n`, exceeds this integral
by at most $`(2\pi)^2 / n`. This is the form in which the integral bounds sums
$`\sum_j |\sin (\varphi + 2\pi j/n)|` uniformly in the phase $`\varphi`.

## Main declarations

* {forward}`TauCeti.integral_abs_sin_add_pi`: $`\int_a^{a + \pi} |\sin \theta| \, d\theta = 2`;
* {forward}`TauCeti.integral_abs_sin_add_two_pi`: $`\int_a^{a + 2\pi} |\sin \theta| \, d\theta = 4`;
* {forward}`TauCeti.integral_abs_cos`, {forward}`TauCeti.integral_abs_cos_natCast_mul`:
  $`\int_0^{\pi} |\cos \theta| \, d\theta = 2` and $`\int_0^{\pi} |\cos (k\theta)| \, d\theta = 2`
  for $`k \ne 0`;
* {forward}`TauCeti.mul_sum_abs_sin_add_le`: the equally spaced Riemann sum of $`|\sin|` over a
  period is at most $`4 + (2\pi)^2 / n`.
-/

public section

open Real Set

namespace TauCeti

/-- *The integral of $`|\sin|` over a period.* For every real {lean}`a`,
$`\int_a^{a + \pi} |\sin \theta| \, d\theta = 2`: $`|\sin|` is $`\pi`-periodic, and on $`[0, \pi]`
it is {name}`sin`. -/
theorem integral_abs_sin_add_pi (a : ℝ) : ∫ θ in a..a + π, |sin θ| = 2 := by
  have hper : Function.Periodic (fun θ ↦ |sin θ|) π := fun θ ↦ by simp [sin_add_pi]
  rw [hper.intervalIntegral_add_eq a 0, zero_add,
    intervalIntegral.integral_congr fun θ hθ ↦ abs_of_nonneg
      (sin_nonneg_of_nonneg_of_le_pi (uIcc_of_le pi_pos.le ▸ hθ).1 (uIcc_of_le pi_pos.le ▸ hθ).2)]
  simp [integral_sin]
  norm_num

/-- For every real {lean}`a`, $`\int_a^{a + 2\pi} |\sin \theta| \, d\theta = 4`, two periods of
$`|\sin|`. -/
theorem integral_abs_sin_add_two_pi (a : ℝ) : ∫ θ in a..a + 2 * π, |sin θ| = 4 := by
  have hint (b c : ℝ) : IntervalIntegrable (fun θ ↦ |sin θ|) MeasureTheory.volume b c :=
    (continuous_abs.comp continuous_sin).intervalIntegrable b c
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a (a + π)) (hint _ _),
    integral_abs_sin_add_pi, show a + 2 * π = a + π + π by ring, integral_abs_sin_add_pi]
  norm_num

/-- $`\int_0^{\pi} |\cos \theta| \, d\theta = 2`, the shift of
{name}`TauCeti.integral_abs_sin_add_pi` by $`\pi/2`. -/
theorem integral_abs_cos : ∫ θ in (0 : ℝ)..π, |cos θ| = 2 := by
  have h : ∫ θ in (0 : ℝ)..π, |cos θ| = ∫ θ in (0 : ℝ)..π, |sin (θ + π / 2)| := by
    simp [sin_add_pi_div_two]
  rw [h, intervalIntegral.integral_comp_add_right (fun θ ↦ |sin θ|), zero_add,
    add_comm π (π / 2), integral_abs_sin_add_pi]

/-- $`\int_0^{\pi} |\cos(k\theta)| \, d\theta = 2` for every natural number $`k \ne 0`, by
periodicity of $`|\cos|`. -/
theorem integral_abs_cos_natCast_mul {k : ℕ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..π, |cos (k * θ)| = 2 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hper : Function.Periodic (fun θ ↦ |cos θ|) π := fun θ ↦ by simp [cos_add_pi]
  rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ |cos θ|) hk', mul_zero]
  have := hper.intervalIntegral_add_zsmul_eq (k : ℤ) 0 fun _ _ ↦
    (by fun_prop : Continuous fun θ ↦ |cos θ|).intervalIntegrable _ _
  simp only [zero_add, natCast_zsmul, nsmul_eq_mul] at this
  rw [this, integral_abs_cos, smul_eq_mul]
  field_simp

/-- *Riemann sums of $`|\sin|` over a period.* For every phase {lean}`φ`, the Riemann sum of
$`|\sin|` at the {lean}`n` equally spaced points $`\varphi + j (2\pi / n)`, $`j < n`, is at most the
integral $`4` plus $`(2\pi)^2 / n`. -/
theorem mul_sum_abs_sin_add_le (n : ℕ) (φ : ℝ) :
    2 * π / n * ∑ j ∈ Finset.range n, |sin (φ + j * (2 * π / n))| ≤ 4 + (2 * π) ^ 2 / n := by
  obtain _ | N := n
  · simp
  have hN : (0 : ℝ) < N + 1 := Nat.cast_add_one_pos N
  -- the left endpoints of the uniform subdivision of `[φ, φ + 2π]` into `N + 1` cells
  have hpt (k : ℕ) : AffineMap.lineMap φ (φ + 2 * π) ((k : ℝ) / (N + 1 : ℝ)) =
      φ + k * (2 * π / (N + 1)) := by
    rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    ring
  -- on each cell `|sin|` stays within the cell length `2π / (N + 1)` of its left endpoint value
  have hosc : ∀ k < N + 1, ∀ t ∈ uIoc (AffineMap.lineMap φ (φ + 2 * π) ((k : ℝ) / (N + 1 : ℝ)))
      (AffineMap.lineMap φ (φ + 2 * π) (((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ))),
      ‖|sin (AffineMap.lineMap φ (φ + 2 * π) ((k : ℝ) / (N + 1 : ℝ)))| - |sin t|‖ ≤
        2 * π / (N + 1) := fun k _ t ht ↦ by
    rw [hpt, hpt, uIoc_of_le (by push_cast; nlinarith [pi_pos, div_pos two_pi_pos hN])] at ht
    push_cast at ht
    rw [Real.norm_eq_abs]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ((abs_sin_sub_sin_le _ _).trans ?_)
    rw [hpt, abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  have h := intervalIntegral.norm_riemannSum_sub_integral_le
    ((continuous_abs.comp continuous_sin).intervalIntegrable φ (φ + 2 * π)) N hosc
  simp only [Function.comp_apply, hpt, add_sub_cancel_left, smul_eq_mul,
    integral_abs_sin_add_two_pi, Real.norm_eq_abs, abs_of_pos two_pi_pos] at h
  push_cast
  calc 2 * π / (N + 1) * ∑ j ∈ Finset.range (N + 1), |sin (φ + j * (2 * π / (N + 1)))|
      ≤ 4 + 2 * π / (N + 1) * (2 * π) := by linarith [(abs_sub_le_iff.1 h).1]
    _ = 4 + (2 * π) ^ 2 / (N + 1) := by ring

end TauCeti
