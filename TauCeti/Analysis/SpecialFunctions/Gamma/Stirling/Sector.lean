/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Envelope

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.SpecialFunctions.Integrals.Periodic.Bernoulli
import TauCeti.NumberTheory.ZetaValues
import scripts.DocRoles

set_option doc.verso true

/-!
# Stieltjes' sharp sector bounds for Stirling's series

Combining the constant-sign remainder integral with the half-angle inequality
$`\cos (\arg z / 2) \cdot (\|z\| + u) \le \|u + z\|` compares the slit-plane remainder directly to
its real-axis value at $`\|z\|`, giving Stieltjes' sharp sector bound
$`\|r_n(z)\| < \|T_n(z)\| / \cos (\arg z / 2)^{2 \cdot n}`, its $`n = 1` specialization in Ramaré's
sector form $`\|r_1(z)\| < 1 / (12 \cdot \sin (\delta / 2)^2 \cdot \|z\|)`, the sharp $`1 / 12`
derivative bounds for $`r_1^{(k)}(z)` on the slit plane and on closed sectors, and the resulting
$`1 / 12` sector bound for $`\log \|\Gamma s\|`.

## Main declarations

* {forward}`TauCeti.norm_iteratedDeriv_stirlingSeriesRemainder_le_abs_iteratedDeriv_real_div_cos_half_arg`:
  slit-plane derivative comparison against the positive real axis at $`\|z\|`.
* {forward}`TauCeti.norm_iteratedDeriv_stirlingSeriesRemainder_lt`,
  {forward}`TauCeti.norm_stirlingSeriesRemainder_lt`,
  {forward}`TauCeti.norm_iteratedDeriv_stirlingRemainder_lt`,
  {forward}`TauCeti.norm_stirlingRemainder_lt`,
  {forward}`TauCeti.norm_iteratedDeriv_stirlingSeriesRemainder_lt_of_abs_arg_le`,
  {forward}`TauCeti.norm_stirlingSeriesRemainder_lt_of_abs_arg_le`,
  {forward}`TauCeti.norm_iteratedDeriv_stirlingRemainder_lt_of_abs_arg_le`,
  {forward}`TauCeti.norm_stirlingRemainder_lt_of_abs_arg_le`,
  {forward}`TauCeti.abs_log_norm_Gamma_sub_stirling_lt`: Stieltjes' sharp slit-plane and
  closed-sector bounds and the $`1 / 12` bound for $`\log \|\Gamma s\|`.
* {forward}`TauCeti.norm_stirlingSeriesRemainder_lt_two_pow_mul_norm_stirlingTerm_of_re_nonneg`,
  {forward}`TauCeti.norm_stirlingRemainder_lt_of_re_nonneg`,
  {forward}`TauCeti.norm_stirlingSeriesRemainder_two_lt_of_re_nonneg`: specializations of Stieltjes'
  sector bound to the closed right half-plane.

## References

* F. W. J. Olver, _Asymptotics and Special Functions_, Chapter 8, §4, eq. (8.4.06).
* O. Ramaré, _Excursions in Multiplicative Number Theory_, §20.2.
* T. J. Stieltjes, _Sur le développement de $`\log \Gamma(a)`_, J. Math. Pures Appl. (4) 5 (1889),
  425–444.
-/

public section

open Complex Real Filter Set Topology MeasureTheory
open scoped ContDiff Nat

namespace TauCeti

private theorem sin_half_pos_le_cos_half_arg {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hz : |z.arg| ≤ π - δ) :
    0 < Real.sin (δ / 2) ∧ Real.sin (δ / 2) ≤ Real.cos (z.arg / 2) :=
  ⟨sin_half_pos_of_abs_arg_le hδ hz, Complex.sin_half_le_cos_half_arg_of_abs_arg_le hδ.le hz⟩

/-- Comparison of the slit-plane derivative $`\|r_n^{(k)}(z)\|` to its positive real-axis value at
$`\|z\|`: for $`n \ge 1`, $`k : \mathbb{N}`, and {lean}`z ∈ slitPlane`,
$`\|r_n^{(k)}(z)\| \le |r_n^{(k)}(\|z\|)| / \cos (\arg z / 2)^{2n + k}`. -/
theorem norm_iteratedDeriv_stirlingSeriesRemainder_le_abs_iteratedDeriv_real_div_cos_half_arg
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    ‖iteratedDeriv k (stirlingSeriesRemainder n) z‖ ≤
      |iteratedDeriv k (realStirlingSeriesRemainder n) ‖z‖| /
        Real.cos (z.arg / 2) ^ (2 * n + k) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
  have hpos : 0 < (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1) *
      iteratedDeriv k (realStirlingSeriesRemainder n) ‖z‖ := by
    simpa only [iteratedDeriv_const_mul_field, mul_assoc] using
      neg_one_pow_mul_iteratedDeriv_neg_one_pow_succ_mul_realStirlingSeriesRemainder_pos
        hn k hz_pos
  have habs_r : |iteratedDeriv k (realStirlingSeriesRemainder n) ‖z‖| =
      (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1) *
        iteratedDeriv k (realStirlingSeriesRemainder n) ‖z‖ := by
    simpa [abs_mul] using abs_of_pos hpos
  rw [habs_r, iteratedDeriv_stirlingSeriesRemainder hn k hz,
    neg_one_pow_mul_neg_one_pow_succ_mul_iteratedDeriv_realStirlingSeriesRemainder_eq_integral
      hn k hz_pos]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_eq_mul_inv, mul_comm _ (Real.cos (z.arg / 2) ^ (2 * n + k))⁻¹]
  exact norm_integral_bernoulli_sub_bernoulliFun_div_pow_le n (by omega) hz

/-- *Stieltjes' sharp sector bound* for all derivatives on the slit plane: for every $`n \ge 1`,
$`k : \mathbb{N}`, and {lean}`z ∈ slitPlane`,
$`\|r_n^{(k)}(z)\| < |T_n^{(k)}(\|z\|)| / \cos (\arg z / 2)^{2n + k}`. -/
theorem norm_iteratedDeriv_stirlingSeriesRemainder_lt {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    ‖iteratedDeriv k (stirlingSeriesRemainder n) z‖ <
      |iteratedDeriv k (stirlingTerm n) ‖z‖| / Real.cos (z.arg / 2) ^ (2 * n + k) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
  have hcos_pos : 0 < Real.cos (z.arg / 2) := Complex.cos_half_arg_pos hz
  exact lt_of_le_of_lt
    (norm_iteratedDeriv_stirlingSeriesRemainder_le_abs_iteratedDeriv_real_div_cos_half_arg
      hn k hz)
    (div_lt_div_of_pos_right
      (abs_iteratedDeriv_realStirlingSeriesRemainder_lt_abs_iteratedDeriv_stirlingTerm hn k hz_pos)
      (pow_pos hcos_pos _))

/-- *Stieltjes' sharp sector bound* on the slit plane: for every $`n \ge 1` and
{lean}`z ∈ slitPlane`, $`\|r_n(z)\| < \|T_n(z)\| / \cos (\arg z / 2)^{2n}`. -/
theorem norm_stirlingSeriesRemainder_lt {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ slitPlane) :
    ‖stirlingSeriesRemainder n z‖ < ‖stirlingTerm n z‖ / Real.cos (z.arg / 2) ^ (2 * n) := by
  simpa only [iteratedDeriv_zero, add_zero, ← norm_stirlingTerm_eq_abs_norm] using
    norm_iteratedDeriv_stirlingSeriesRemainder_lt hn 0 hz

/-- Sharp $`1 / 12` half-angle bound for all derivatives of {name}`TauCeti.stirlingRemainder` on the
slit plane: for every $`k : \mathbb{N}` and {lean}`z ∈ slitPlane`,
{lean}`‖iteratedDeriv k stirlingRemainder z‖ < (k ! : ℝ) / (12 * Real.cos (arg z / 2) ^ (k + 2) * ‖z‖ ^ (k + 1))`.
-/
theorem norm_iteratedDeriv_stirlingRemainder_lt (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    ‖iteratedDeriv k stirlingRemainder z‖ <
      (k ! : ℝ) / (12 * Real.cos (z.arg / 2) ^ (k + 2) * ‖z‖ ^ (k + 1)) := by
  have h := norm_iteratedDeriv_stirlingSeriesRemainder_lt le_rfl k hz
  have hT1 : |iteratedDeriv k (stirlingTerm 1) ‖z‖| = (k ! : ℝ) / (12 * ‖z‖ ^ (k + 1)) := by
    have heq : (stirlingTerm 1 : ℝ → ℝ) = fun t ↦ (12⁻¹ : ℝ) / t := by
      ext t; rw [stirlingTerm_one]; ring
    rw [heq, TauCeti.iteratedDeriv_const_div]
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 12⁻¹), abs_inv, abs_norm, div_eq_mul_inv, mul_inv]
    ring
  rw [stirlingSeriesRemainder_one, hT1] at h
  have hidx : 2 * 1 + k = k + 2 := by omega
  rw [hidx] at h
  exact h.trans_eq (by simp only [div_eq_mul_inv, mul_inv]; ring)

/-- Uniform sector form of Stieltjes' bound for all derivatives: for $`n \ge 1`, $`k : \mathbb{N}`,
$`0 < \delta`, {lean}`|arg z| ≤ π - δ`, and $`z \ne 0`,
$`\|r_n^{(k)}(z)\| < |T_n^{(k)}(\|z\|)| / \sin (\delta / 2)^{2n + k}`. -/
theorem norm_iteratedDeriv_stirlingSeriesRemainder_lt_of_abs_arg_le {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hz : |z.arg| ≤ π - δ) (hz0 : z ≠ 0) :
    ‖iteratedDeriv k (stirlingSeriesRemainder n) z‖ <
      |iteratedDeriv k (stirlingTerm n) ‖z‖| / Real.sin (δ / 2) ^ (2 * n + k) := by
  have hslit : z ∈ slitPlane := Complex.mem_slitPlane_of_abs_arg_le hδ hz hz0
  obtain ⟨hsin_pos, hsin_le⟩ := sin_half_pos_le_cos_half_arg hδ hz
  exact lt_of_lt_of_le (norm_iteratedDeriv_stirlingSeriesRemainder_lt hn k hslit)
    (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hsin_pos _)
      (pow_le_pow_left₀ hsin_pos.le hsin_le _))

/-- Uniform sector form of Stieltjes' bound: for $`0 < \delta`, {lean}`|arg z| ≤ π - δ`, $`z \ne 0`,
and $`n \ge 1`, $`\|r_n(z)\| < \|T_n(z)\| / \sin (\delta / 2)^{2n}`. -/
theorem norm_stirlingSeriesRemainder_lt_of_abs_arg_le {n : ℕ} (hn : 1 ≤ n) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hz : |z.arg| ≤ π - δ) (hz0 : z ≠ 0) :
    ‖stirlingSeriesRemainder n z‖ < ‖stirlingTerm n z‖ / Real.sin (δ / 2) ^ (2 * n) := by
  simpa only [iteratedDeriv_zero, add_zero, ← norm_stirlingTerm_eq_abs_norm] using
    norm_iteratedDeriv_stirlingSeriesRemainder_lt_of_abs_arg_le hn 0 hδ hz hz0

/-- Sharp $`1 / 12` closed-sector bound for all derivatives of {name}`TauCeti.stirlingRemainder`:
for $`0 < \delta`, nonzero {lean}`z` with {lean}`|arg z| ≤ π - δ`, and every $`k : \mathbb{N}`,
{lean}`‖iteratedDeriv k stirlingRemainder z‖ < (k ! : ℝ) / (12 * Real.sin (δ / 2) ^ (k + 2) * ‖z‖ ^ (k + 1))`.
-/
theorem norm_iteratedDeriv_stirlingRemainder_lt_of_abs_arg_le (k : ℕ) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hz : |z.arg| ≤ π - δ) (hz0 : z ≠ 0) :
    ‖iteratedDeriv k stirlingRemainder z‖ <
      (k ! : ℝ) / (12 * Real.sin (δ / 2) ^ (k + 2) * ‖z‖ ^ (k + 1)) := by
  have hslit : z ∈ slitPlane := Complex.mem_slitPlane_of_abs_arg_le hδ hz hz0
  obtain ⟨hsin_pos, hsin_le⟩ := sin_half_pos_le_cos_half_arg hδ hz
  have : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  exact lt_of_lt_of_le (norm_iteratedDeriv_stirlingRemainder_lt k hslit) (by gcongr)

/-- Stieltjes' sharp $`1 / 12` slit-plane bound for {name}`TauCeti.stirlingRemainder`:
{lean}`‖stirlingRemainder z‖ < 1 / (12 * Real.cos (arg z / 2) ^ 2 * ‖z‖)` for {lean}`z ∈ slitPlane`.
-/
theorem norm_stirlingRemainder_lt {z : ℂ} (hz : z ∈ slitPlane) :
    ‖stirlingRemainder z‖ < 1 / (12 * Real.cos (z.arg / 2) ^ 2 * ‖z‖) := by
  simpa [iteratedDeriv_zero] using norm_iteratedDeriv_stirlingRemainder_lt 0 hz

/-- Ramaré's sector form of Stieltjes' $`n = 1` bound for {name}`TauCeti.stirlingRemainder`:
for $`0 < \delta`, {lean}`|arg z| ≤ π - δ`, and $`z \ne 0`,
{lean}`‖stirlingRemainder z‖ < 1 / (12 * Real.sin (δ / 2) ^ 2 * ‖z‖)`. -/
theorem norm_stirlingRemainder_lt_of_abs_arg_le {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hz : |z.arg| ≤ π - δ) (hz0 : z ≠ 0) :
    ‖stirlingRemainder z‖ < 1 / (12 * Real.sin (δ / 2) ^ 2 * ‖z‖) := by
  simpa [iteratedDeriv_zero] using norm_iteratedDeriv_stirlingRemainder_lt_of_abs_arg_le 0 hδ hz hz0

/-- Stieltjes' sector estimate with $`\delta = \pi / 2` bounds the order-{lean}`n` remainder by
$`2^n` times the norm of the {lean}`n`-th term for $`n \ge 1` and nonzero {lean}`z` in the closed
right half-plane. -/
theorem norm_stirlingSeriesRemainder_lt_two_pow_mul_norm_stirlingTerm_of_re_nonneg
    {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ‖stirlingSeriesRemainder n z‖ < 2 ^ n * ‖stirlingTerm n z‖ := by
  have hdiv : π / 2 / 2 = π / 4 := by ring
  have hsin : Real.sin (π / 2 / 2) ^ 2 = 1 / 2 := by
    rw [hdiv, Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have harg : |z.arg| ≤ π - π / 2 := by
    rw [sub_half]
    exact abs_arg_le_pi_div_two_iff.mpr hz
  have h := norm_stirlingSeriesRemainder_lt_of_abs_arg_le hn (by positivity) harg hz0
  rw [pow_mul, hsin] at h
  simpa only [one_div, inv_pow, div_inv_eq_mul, mul_comm] using h

/-- Stieltjes' $`1 / 6` bound on the closed right half-plane:
{lean}`‖stirlingRemainder z‖ < 1 / (6 * ‖z‖)` for nonzero {lean}`z` with {lean}`0 ≤ re z`. This is
the closed-sector bound at $`\delta = \pi / 2`. -/
theorem norm_stirlingRemainder_lt_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ‖stirlingRemainder z‖ < 1 / (6 * ‖z‖) := by
  have h := norm_stirlingSeriesRemainder_lt_two_pow_mul_norm_stirlingTerm_of_re_nonneg le_rfl hz hz0
  rw [stirlingSeriesRemainder_one, pow_one, norm_stirlingTerm_eq_abs_norm, stirlingTerm_one,
    abs_of_nonneg (by positivity)] at h
  exact h.trans_eq (by ring)

/-- Stieltjes' order-two bound {lean}`‖stirlingSeriesRemainder 2 z‖ < 1 / (90 * ‖z‖ ^ 3)`
for nonzero {lean}`z` in the closed right half-plane. -/
theorem norm_stirlingSeriesRemainder_two_lt_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ‖stirlingSeriesRemainder 2 z‖ < 1 / (90 * ‖z‖ ^ 3) := by
  have h := norm_stirlingSeriesRemainder_lt_two_pow_mul_norm_stirlingTerm_of_re_nonneg
    (by lia : 1 ≤ 2) hz hz0
  rw [norm_stirlingTerm_eq_abs_norm, stirlingTerm_two, abs_neg, abs_of_nonneg (by positivity)] at h
  exact h.trans_eq (by ring)

/-- Sharp $`1 / 12` closed-sector Stirling bound for $`\log \|\Gamma s\|`: for $`0 < \delta` and
nonzero {lean}`s` with {lean}`|arg s| ≤ π - δ`,
$`\left|\log \|\Gamma(s)\| - \left((\operatorname{re}(s) - 1/2) \log \|s\| - \operatorname{im}(s) \cdot \operatorname{arg}(s) - \operatorname{re}(s) + \log(2\pi) / 2\right)\right| < \frac{1}{12 \sin(\delta / 2)^2 \|s\|}`.
-/
theorem abs_log_norm_Gamma_sub_stirling_lt {s : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hs : |s.arg| ≤ π - δ) (hs0 : s ≠ 0) :
    |Real.log ‖Complex.Gamma s‖ - ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re +
      Real.log (2 * π) / 2)| < 1 / (12 * Real.sin (δ / 2) ^ 2 * ‖s‖) := by
  rw [← stirlingRemainder_re (Complex.mem_slitPlane_of_abs_arg_le hδ hs hs0)]
  exact (abs_re_le_norm _).trans_lt (norm_stirlingRemainder_lt_of_abs_arg_le hδ hs hs0)

end TauCeti
