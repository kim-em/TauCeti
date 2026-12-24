/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.Gamma.Polygamma
public import TauCeti.NumberTheory.LSeries.ComplexHurwitz.Series
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Values of digamma and polygamma at integers and half-integers

Mathlib gives the values $`\psi(1) = -\gamma`, $`\psi(1/2) = -\gamma - 2 \log 2` and
$`\psi(n + 1) = H_n - \gamma` of the complex digamma function {forward_lean}`ψ = Complex.digamma`.
This file adds its values at the half-integers $`n + 1/2`, the polygamma functions $`\psi^{(n)}` =
{forward_lean}`Complex.polygamma n`, $`n \ge 1`, as Hurwitz series and their values at $`1` and
$`1/2` in terms of the Riemann zeta function, and the values of the trigamma function $`\psi'` at
the half-integers $`n - 1/2`.

## Main results

* {forward}`Complex.digamma_nat_add_half`:
  $`\psi(n + 1/2) = -\gamma - 2 \log 2 + 2 \sum_{k < n} 1 / (2k + 1)`.
* {forward}`Complex.polygamma_eq_complexHurwitzSeries`: for $`n \ge 1`,
  $`\psi^{(n)}(z) = (-1)^{n+1} n! \zeta_H(n + 1, z)` with $`\zeta_H` =
  {name}`TauCeti.complexHurwitzSeries`.
* {forward}`Complex.polygamma_apply_one`: for $`n \ge 1`,
  $`\psi^{(n)}(1) = (-1)^{n+1} n! \zeta(n + 1)`.
* {forward}`Complex.polygamma_apply_one_half`: for $`n \ge 1`,
  $`\psi^{(n)}(1/2) = (-1)^{n+1} n! (2^{n+1} - 1) \zeta(n + 1)`.
* {forward}`Complex.deriv_digamma_one` and {forward}`Real.deriv_digamma_one`:
  $`\psi'(1) = \pi^2 / 6`.
* {forward}`Real.abs_digamma_add_sub_digamma_add_le`: for $`x \ge 1` and $`a, b \ge 0`,
  $`|\psi(x + a) - \psi(x + b)| \le 2 |a - b|`.
* {forward}`Complex.deriv_digamma_one_half`: $`\psi'(1/2) = \pi^2 / 2`.
* {forward}`Complex.deriv_digamma_nat_sub_half`: for $`n \ge 1`,
  $`\psi'(n - 1/2) = \pi^2 / 2 - 4 \sum_{k = 1}^{n - 1} 1 / (2k - 1)^2`.

The series $`\psi^{(n)}(s) = (-1)^{n+1} n! \sum_k (s + k)^{-n-1}` ({name}`Complex.hasSum_polygamma`)
is $`(-1)^{n+1} n!` times the Hurwitz series $`\zeta_H(n + 1, s)`, so the values of $`\psi^{(n)}` at
$`1` and $`1/2` are read off $`\zeta_H(s, 1) = \zeta(s)` and $`\zeta_H(s, 1/2) = (2^s - 1) \zeta(s)`
({name}`TauCeti.complexHurwitzSeries_one`, {name}`TauCeti.complexHurwitzSeries_one_half`). The
values of $`\psi' = \psi^{(1)}` at $`1` and $`1/2` are the case $`n = 1`, with
$`\zeta(2) = \pi^2 / 6`. Removing the first $`n - 1` terms of Gauss' series
$`\psi'(s) = \sum_k 1 / (s + k)^2` at $`1/2` gives the value at $`n - 1/2`.

## References

* [NIST DLMF, equations 5.4.12, 5.4.13 and 5.4.15](https://dlmf.nist.gov/5.4).
* [NIST DLMF, equations 5.15.2, 5.15.3 and 5.15.4](https://dlmf.nist.gov/5.15).
* [NIST DLMF, equation 25.11.12](https://dlmf.nist.gov/25.11.E12).
* N. N. Lebedev, _Special Functions and Their Applications_, §1.3, (1.3.9).
-/

public section

open Finset Real
open scoped Nat

namespace Complex

/-- $`1/2 + k = (2k + 1) / 2`, the form in which the half-integer terms are compared. -/
private theorem half_add_natCast (k : ℕ) : 1 / 2 + (k : ℂ) = (2 * k + 1) / 2 := by
  ring

/-- The value of digamma at a half-integer:
$`\psi(n + 1/2) = -\gamma - 2 \log 2 + 2 \sum_{k < n} 1 / (2k + 1)` (DLMF 5.4.15). -/
theorem digamma_nat_add_half (n : ℕ) :
    digamma (n + 1 / 2) =
      -(eulerMascheroniConstant : ℂ) - 2 * log 2 + 2 * ∑ k ∈ range n, 1 / (2 * (k : ℂ) + 1) := by
  rw [add_comm, digamma_apply_add_nat (ne_neg_natCast_of_re_pos (by norm_num)), digamma_one_half,
    mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [half_add_natCast, inv_div]
    ring

/-- The terms of Gauss' series for $`\psi'` at $`1/2`: $`1 / (1/2 + k)^2 = 4 / (2k + 1)^2`. -/
private theorem one_div_half_add_natCast_sq (k : ℕ) :
    1 / (1 / 2 + (k : ℂ)) ^ 2 = 4 * (1 / (2 * (k : ℂ) + 1) ^ 2) := by
  rw [half_add_natCast, div_pow, one_div_div]
  ring

/-- *The polygamma functions as a Hurwitz series*: for $`n \ge 1` and {lean}`z` not a nonpositive
integer, $`\psi^{(n)}(z) = (-1)^{n+1} n! \zeta_H(n + 1, z)` (DLMF 25.11.12). -/
theorem polygamma_eq_complexHurwitzSeries {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    polygamma n z = (-1) ^ (n + 1) * n ! * TauCeti.complexHurwitzSeries (n + 1) z := by
  rw [← (hasSum_polygamma hn hz).tsum_eq, TauCeti.complexHurwitzSeries_eq_tsum_cpow _ hz,
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [cpow_neg, ← Nat.cast_add_one, cpow_natCast, div_eq_mul_inv]

/-- *The polygamma functions at $`1`*: for $`n \ge 1`, $`\psi^{(n)}(1) = (-1)^{n+1} n! \zeta(n + 1)`
(DLMF 5.15.2). -/
theorem polygamma_apply_one {n : ℕ} (hn : 1 ≤ n) :
    polygamma n 1 = (-1) ^ (n + 1) * n ! * riemannZeta (n + 1) := by
  rw [polygamma_eq_complexHurwitzSeries hn (ne_neg_natCast_of_re_pos (by norm_num)),
    TauCeti.complexHurwitzSeries_one (by simp; omega)]

/-- *The polygamma functions at $`1/2`*: for $`n \ge 1`,
$`\psi^{(n)}(1/2) = (-1)^{n+1} n! (2^{n+1} - 1) \zeta(n + 1)` (DLMF 5.15.3). -/
theorem polygamma_apply_one_half {n : ℕ} (hn : 1 ≤ n) :
    polygamma n (1 / 2) = (-1) ^ (n + 1) * n ! * (2 ^ (n + 1) - 1) * riemannZeta (n + 1) := by
  rw [polygamma_eq_complexHurwitzSeries hn (ne_neg_natCast_of_re_pos (by norm_num)),
    TauCeti.complexHurwitzSeries_one_half (by simp; omega), ← Nat.cast_add_one, cpow_natCast]
  ring

/-- The derivative of digamma at $`1`: $`\psi'(1) = \zeta(2) = \pi^2 / 6` (DLMF 5.4.12). -/
theorem deriv_digamma_one : deriv digamma 1 = π ^ 2 / 6 := by
  rw [← polygamma_one, polygamma_apply_one le_rfl]
  norm_num [riemannZeta_two]

/-- The derivative of digamma at $`1/2`: $`\psi'(1/2) = 3 \zeta(2) = \pi^2 / 2` (DLMF 5.4.13). -/
theorem deriv_digamma_one_half : deriv digamma (1 / 2) = π ^ 2 / 2 := by
  rw [← polygamma_one, polygamma_apply_one_half le_rfl]
  norm_num [riemannZeta_two]
  ring

/-- The derivative of digamma at a half-integer: for $`n \ge 1`,
$`\psi'(n - 1/2) = \pi^2 / 2 - 4 \sum_{k = 1}^{n - 1} 1 / (2k - 1)^2` (DLMF 5.15.4). -/
theorem deriv_digamma_nat_sub_half {n : ℕ} (hn : 1 ≤ n) :
    deriv digamma (n - 1 / 2) =
      π ^ 2 / 2 - 4 * ∑ k ∈ Icc 1 (n - 1), 1 / (2 * (k : ℂ) - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hhalf := hasSum_deriv_digamma (s := 1 / 2) (ne_neg_natCast_of_re_pos (by norm_num))
  -- Gauss' series at `m + 1/2` is the tail of the series at `1/2` after its first `m` terms.
  have htail := hasSum_deriv_digamma (s := ((m + 1 : ℕ) : ℂ) - 1 / 2)
    (ne_neg_natCast_of_re_pos (by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
  rw [show (fun k : ℕ ↦ 1 / (((m + 1 : ℕ) : ℂ) - 1 / 2 + k) ^ 2) =
      fun k ↦ 1 / ((1 / 2 : ℂ) + ↑(k + m)) ^ 2 by ext k; push_cast; ring,
    hasSum_nat_add_iff (f := fun k : ℕ ↦ 1 / ((1 / 2 : ℂ) + k) ^ 2)] at htail
  have h := hhalf.unique htail
  rw [deriv_digamma_one_half] at h
  have hS : ∑ k ∈ range m, 1 / (1 / 2 + (k : ℂ)) ^ 2 =
      4 * ∑ k ∈ Icc 1 m, 1 / (2 * (k : ℂ) - 1) ^ 2 := by
    rw [mul_sum, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [one_div_half_add_natCast_sq]
    push_cast
    ring
  rw [Nat.add_sub_cancel, ← hS]
  linear_combination -h

end Complex

namespace Real

/-- The derivative of real digamma at $`1`: $`\psi'(1) = \zeta(2) = \pi^2 / 6` (DLMF 5.4.12). -/
theorem deriv_digamma_one : deriv digamma 1 = π ^ 2 / 6 := by
  have h := TauCeti.iteratedDeriv_digamma_ofReal 1 (ne_neg_natCast_of_pos one_pos)
  rw [iteratedDeriv_one, iteratedDeriv_one, Complex.ofReal_one, Complex.deriv_digamma_one] at h
  exact_mod_cast h.symm

/-- Real digamma is $`2`-Lipschitz to the right of $`1`: for $`x \ge 1` and $`a, b \ge 0`,
$`|\psi(x + a) - \psi(x + b)| \le 2 |a - b|`, since $`\psi'(1) = \pi^2 / 6 \le 2`. -/
theorem abs_digamma_add_sub_digamma_add_le {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 1 ≤ x) : |digamma (x + a) - digamma (x + b)| ≤ 2 * |a - b| := by
  have h := abs_digamma_sub_digamma_le one_pos (by linarith : (1 : ℝ) ≤ x + a)
    (by linarith : (1 : ℝ) ≤ x + b)
  rw [deriv_digamma_one, add_sub_add_left_eq_sub] at h
  have hpi : π ^ 2 / 6 ≤ 2 := by nlinarith [pi_pos, pi_lt_d2]
  exact h.trans (mul_le_mul_of_nonneg_right hpi (abs_nonneg _))

end Real
