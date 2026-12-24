/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
public import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.ODE.PerturbedOscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Order.Filter.AtTopBot.Parity
import scripts.DocRoles

set_option doc.verso true

/-!
# Hermite functions near the centre

This file studies the Hermite functions $`\psi_n` ({name}`TauCeti.hermiteFunction`) near the origin,
the centre of the bulk of the oscillation region $`|x| < \sqrt{2n + 1}`.

* *Values at the origin.* The odd Hermite functions vanish at $`0`, the derivative at $`0` is
  $`\psi_n'(0) = \sqrt{2n} \psi_{n-1}(0)`, and the values satisfy the two-step recurrence
  $`\sqrt{2(n + 1)} \psi_{n+1}(0) = -\sqrt{2n} \psi_{n-1}(0)`. Comparing with Wallis' product gives
  the exact identity $`\pi W_k (2k + 1) \psi_{2k}(0)^4 = 1`, where
  {forward_lean}`Wₖ = Real.Wallis.W k` is the $`k`th partial Wallis product; since
  $`W_k \to \pi / 2`, $`\sqrt{2(n+1)} (\psi_{n+1}(0)^2 + \psi_n(0)^2) \to 2 / \pi`.
* *Comparison with trigonometric functions.* Rescaled by $`s \ne 0`, $`t \mapsto \psi_k(t / s)`
  solves $`u'' = -(1 + \varepsilon) u` with $`\varepsilon(t) = (2k + 1) / s^2 - 1 - t^2 / s^4`
  ({name}`TauCeti.hasDerivAt_deriv_hermiteFunction_div`). The comparison with the harmonic
  oscillator ({name}`TauCeti.abs_sub_cos_sin_le_of_hasDerivAt`) bounds the distance of
  $`\psi_k(t / s)` from $`\psi_k(0) \cos t + (\sqrt{2k} / s) \psi_{k-1}(0) \sin t`, and of its
  derivative from the derivative of that function, uniformly for $`|t| \le T`. For $`s^2 = 2n` and
  $`k = n` or $`k = n - 1` the coefficient $`\varepsilon` is $`O(1/n)` on $`[-T, T]`: this is the
  bulk (Plancherel–Rotach) asymptotics at the centre, the input of the sine-kernel limit of the GUE.

## Main results

* {forward}`TauCeti.hermiteFunction_apply_zero_of_odd`,
  {forward}`TauCeti.deriv_hermiteFunction_apply_zero`,
  {forward}`TauCeti.sqrt_mul_hermiteFunction_succ_apply_zero`: values at the origin.
* {forward}`TauCeti.pi_mul_wallisW_mul_hermiteFunction_apply_zero_pow_four`: the Wallis identity.
* {forward}`TauCeti.tendsto_sqrt_mul_hermiteFunction_apply_zero_sq_add_sq`: the normalization limit.
* {forward}`TauCeti.abs_hermiteFunction_div_sub_le`,
  {forward}`TauCeti.abs_deriv_hermiteFunction_div_sub_le`: the comparison bounds near the centre.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_,
  Cambridge University Press (2010), §3.5.
* G. Szegő, _Orthogonal Polynomials_, AMS (1975), Theorem 8.22.6 (Plancherel–Rotach).
-/

public section

open Real Filter Topology Set

namespace TauCeti

/-! ### Values at the origin -/

/-- The odd Hermite functions vanish at the origin. -/
theorem hermiteFunction_apply_zero_of_odd {n : ℕ} (hn : Odd n) : hermiteFunction n 0 = 0 := by
  have h := hermiteFunction_neg n 0
  rw [neg_zero, hn.neg_one_pow] at h
  linarith

/-- The derivative of a Hermite function at the origin: $`\psi_n'(0) = \sqrt{2n} \psi_{n-1}(0)`. -/
theorem deriv_hermiteFunction_apply_zero (n : ℕ) :
    deriv (hermiteFunction n) 0 = √(2 * n) * hermiteFunction (n - 1) 0 := by
  simpa using mul_add_deriv_hermiteFunction n 0

/-- The *two-step recurrence at the origin*:
$`\sqrt{2(n + 1)} \psi_{n+1}(0) = -\sqrt{2n} \psi_{n-1}(0)`. -/
theorem sqrt_mul_hermiteFunction_succ_apply_zero (n : ℕ) :
    √(2 * ((n : ℝ) + 1)) * hermiteFunction (n + 1) 0 = -(√(2 * n) * hermiteFunction (n - 1) 0) := by
  rw [← mul_sub_deriv_hermiteFunction, deriv_hermiteFunction_apply_zero, zero_mul, zero_sub]

/-- The squared two-step recurrence at the even points:
$`\psi_{2k+2}(0)^2 = (2k + 1) / (2k + 2) \cdot \psi_{2k}(0)^2`. -/
private theorem hermiteFunction_two_mul_add_two_apply_zero_sq (k : ℕ) :
    hermiteFunction (2 * k + 2) 0 ^ 2 =
      (2 * k + 1) / (2 * k + 2) * hermiteFunction (2 * k) 0 ^ 2 := by
  have h := congrArg (· ^ 2) (sqrt_mul_hermiteFunction_succ_apply_zero (2 * k + 1))
  simp only [mul_pow, neg_sq, Nat.add_sub_cancel] at h
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)] at h
  push_cast at h
  field_simp
  linarith

/-- *The Wallis identity for the Hermite functions at the origin*:
$`\pi W_k (2k + 1) \psi_{2k}(0)^4 = 1`, where $`W_k` is the partial Wallis product
{lean}`Real.Wallis.W k`. -/
theorem pi_mul_wallisW_mul_hermiteFunction_apply_zero_pow_four (k : ℕ) :
    π * Wallis.W k * (2 * k + 1) * hermiteFunction (2 * k) 0 ^ 4 = 1 := by
  induction k with
  | zero =>
    have hπ : (√(√π)) ^ 4 = π := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt pi_pos.le]
    simp [Wallis.W, hermiteFunction_zero, hπ, pi_ne_zero]
  | succ k ih =>
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul] at ih ⊢
    calc _ = π * Wallis.W k * (2 * k + 1) * (hermiteFunction (2 * k) 0 ^ 2) ^ 2 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, hermiteFunction_two_mul_add_two_apply_zero_sq,
            Wallis.W_succ]
          push_cast
          field_simp
          ring
      _ = 1 := ih

/-- $`\psi_{2k}(0)^2` in terms of the partial Wallis product:
$`(2k + 1) \psi_{2k}(0)^4 = (\pi W_k)^{-1}`. -/
private theorem mul_hermiteFunction_apply_zero_pow_four (k : ℕ) :
    (2 * k + 1) * hermiteFunction (2 * k) 0 ^ 4 = (π * Wallis.W k)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  linear_combination pi_mul_wallisW_mul_hermiteFunction_apply_zero_pow_four k

/-- The squared normalization: $`2(n + 1) (\psi_{n+1}(0)^2 + \psi_n(0)^2)^2 \to 4 / \pi^2`, treated
separately along even and odd $`n`. -/
private theorem tendsto_two_mul_hermiteFunction_apply_zero_sq_add_sq_sq :
    Tendsto (fun n : ℕ ↦ 2 * ((n + 1 : ℕ) : ℝ) *
      (hermiteFunction (n + 1) 0 ^ 2 + hermiteFunction n 0 ^ 2) ^ 2) atTop (𝓝 (4 / π ^ 2)) := by
  -- the squares of the terms are `2 / (π Wₖ)` at `n = 2k` and `2 / (π Wₖ₊₁) · (2k+2)/(2k+3)` at
  -- `n = 2k + 1`; both tend to `4 / π²`
  have hW : Tendsto (fun k : ℕ ↦ 2 * (π * Wallis.W k)⁻¹) atTop (𝓝 (4 / π ^ 2)) := by
    have := ((Wallis.tendsto_W_nhds_pi_div_two.const_mul π).inv₀ (by positivity)).const_mul 2
    convert this using 2
    field_simp
    ring
  have hr : Tendsto (fun k : ℕ ↦ ((2 * k + 2 : ℝ)) / (2 * k + 3)) atTop (𝓝 1) := by
    have h := (tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 / 2 : ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have heven : Tendsto (fun k : ℕ ↦ 2 * ((2 * k + 1 : ℕ) : ℝ) *
      (hermiteFunction (2 * k + 1) 0 ^ 2 + hermiteFunction (2 * k) 0 ^ 2) ^ 2) atTop
      (𝓝 (4 / π ^ 2)) := by
    refine hW.congr fun k ↦ ?_
    rw [hermiteFunction_apply_zero_of_odd (odd_two_mul_add_one k),
      ← mul_hermiteFunction_apply_zero_pow_four]
    push_cast
    ring
  have hodd : Tendsto (fun k : ℕ ↦ 2 * ((2 * k + 1 + 1 : ℕ) : ℝ) *
      (hermiteFunction (2 * k + 1 + 1) 0 ^ 2 + hermiteFunction (2 * k + 1) 0 ^ 2) ^ 2) atTop
      (𝓝 (4 / π ^ 2)) := by
    have := (hW.comp (tendsto_add_atTop_nat 1)).mul hr
    rw [mul_one] at this
    refine this.congr fun k ↦ ?_
    have h := mul_hermiteFunction_apply_zero_pow_four (k + 1)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at h
    rw [hermiteFunction_apply_zero_of_odd (odd_two_mul_add_one k)]
    simp only [Function.comp_apply, ← h]
    push_cast
    field_simp
    ring
  exact tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one heven hodd

/-- *Normalization of the Hermite functions at the origin*:
$`\sqrt{2(n + 1)} (\psi_{n+1}(0)^2 + \psi_n(0)^2) \to 2 / \pi`. -/
theorem tendsto_sqrt_mul_hermiteFunction_apply_zero_sq_add_sq :
    Tendsto (fun n : ℕ ↦ √(2 * ((n : ℝ) + 1)) *
      (hermiteFunction (n + 1) 0 ^ 2 + hermiteFunction n 0 ^ 2)) atTop (𝓝 (2 / π)) := by
  have h4 : √(4 / π ^ 2) = 2 / π := by
    rw [sqrt_div' _ (by positivity), sqrt_sq pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq zero_le_two]
  rw [← h4]
  refine (continuous_sqrt.tendsto _).comp tendsto_two_mul_hermiteFunction_apply_zero_sq_add_sq_sq
    |>.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [sqrt_mul' _ (by positivity), sqrt_sq (by positivity), Nat.cast_add_one]

/-! ### Comparison with trigonometric functions near the centre -/

variable {k : ℕ} {s T t : ℝ}

/-- The coefficient $`\varepsilon` of the rescaled Hermite equation is at most
$`|(2k + 1) / s^2 - 1| + T^2 / s^4` on $`[-T, T]`. -/
private theorem abs_coeff_le (ht : t ∈ Icc (-T) T) :
    |(2 * k + 1) / s ^ 2 - 1 - t ^ 2 / s ^ 4| ≤ |(2 * k + 1) / s ^ 2 - 1| + T ^ 2 / s ^ 4 := by
  have ht2 : t ^ 2 ≤ T ^ 2 := sq_le_sq' ht.1 ht.2
  calc |(2 * k + 1) / s ^ 2 - 1 - t ^ 2 / s ^ 4| ≤ |(2 * k + 1) / s ^ 2 - 1| + |t ^ 2 / s ^ 4| :=
        abs_sub _ _
    _ ≤ |(2 * k + 1) / s ^ 2 - 1| + T ^ 2 / s ^ 4 := by
        rw [abs_of_nonneg (a := t ^ 2 / s ^ 4) (by positivity)]
        gcongr

/-- *Hermite functions near the centre.* For $`|t| \le T`, the rescaled Hermite function
$`\psi_k(t / s)` differs from $`\psi_k(0) \cos t + (\sqrt{2k} / s) \psi_{k-1}(0) \sin t` by at most
$`\delta (|\psi_k(0)| + |\sqrt{2k} / s \cdot \psi_{k-1}(0)|) \exp ((1 + \delta) |t|)`, where
$`\delta = |(2k + 1) / s^2 - 1| + T^2 / s^4`. -/
theorem abs_hermiteFunction_div_sub_le (ht : t ∈ Icc (-T) T) :
    |hermiteFunction k (t / s) - (hermiteFunction k 0 * cos t +
        √(2 * k) * hermiteFunction (k - 1) 0 / s * sin t)| ≤
      (|(2 * k + 1) / s ^ 2 - 1| + T ^ 2 / s ^ 4) *
        (|hermiteFunction k 0| + |√(2 * k) * hermiteFunction (k - 1) 0 / s|) *
          exp ((1 + (|(2 * k + 1) / s ^ 2 - 1| + T ^ 2 / s ^ 4)) * |t|) := by
  have h := abs_sub_cos_sin_le_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_hermiteFunction_div k s t)
    (fun t _ ↦ hasDerivAt_deriv_hermiteFunction_div k s t) (fun _ ht ↦ abs_coeff_le ht) ht
  simpa only [zero_div, deriv_hermiteFunction_apply_zero] using h

/-- *Derivatives of Hermite functions near the centre.* For $`|t| \le T`, the
derivative $`\psi_k'(t / s) / s` of $`t \mapsto \psi_k(t / s)` differs from
$`(\sqrt{2k} / s) \psi_{k-1}(0) \cos t - \psi_k(0) \sin t` by at most
$`\delta (|\psi_k(0)| + |\sqrt{2k} / s \cdot \psi_{k-1}(0)|) \exp ((1 + \delta) |t|)`, where
$`\delta = |(2k + 1) / s^2 - 1| + T^2 / s^4`. -/
theorem abs_deriv_hermiteFunction_div_sub_le (ht : t ∈ Icc (-T) T) :
    |deriv (hermiteFunction k) (t / s) / s - (√(2 * k) * hermiteFunction (k - 1) 0 / s * cos t -
        hermiteFunction k 0 * sin t)| ≤
      (|(2 * k + 1) / s ^ 2 - 1| + T ^ 2 / s ^ 4) *
        (|hermiteFunction k 0| + |√(2 * k) * hermiteFunction (k - 1) 0 / s|) *
          exp ((1 + (|(2 * k + 1) / s ^ 2 - 1| + T ^ 2 / s ^ 4)) * |t|) := by
  have h := abs_deriv_sub_cos_sin_le_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_hermiteFunction_div k s t)
    (fun t _ ↦ hasDerivAt_deriv_hermiteFunction_div k s t) (fun _ ht ↦ abs_coeff_le ht) ht
  simpa only [zero_div, deriv_hermiteFunction_apply_zero] using h

end TauCeti
