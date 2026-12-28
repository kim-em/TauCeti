/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.BernoulliCoeff
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.BlochWigner
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Boundary
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Conj
import scripts.DocRoles

set_option doc.verso true

/-!
# Zagier's single-valued polylogarithms

For a weight $`n \ge 2`, Zagier's real single-valued polylogarithm is

$$`L_n(z) = \pi_n \Big(\sum_{k < n} c_k \operatorname{Li}_{n - k}(z) \log^k |z|\Big),`

where $`c_k = 2^k B_k / k!` are the Bernoulli coefficients {name}`TauCeti.Polylog.bernoulliCoeff`
(with $`B_1 = -1 / 2`), $`\operatorname{Li}_j` is the principal polylogarithm
{name}`TauCeti.Polylog.polylog` (with its lower boundary values on the cut $`(1, \infty)`), and
the parity projection $`\pi_n` is the real part for odd $`n` and the imaginary part for even
$`n`. Although each $`\operatorname{Li}_j` is many-valued, Zagier showed that this combination
does not depend on the branch chosen, so that $`L_n` is real analytic on
$`\mathbb{C} \setminus \{0, 1\}`, across the cut, and continuous on the Riemann sphere; these
analytic properties are not proved in this file. The family supplies the real regulators of odd
and even weight; in weight two it is the Bloch–Wigner dilogarithm.

This file defines $`L_n` ({forward}`TauCeti.Polylog.singleValued`) by the displayed finite sum
at every point of {lean}`ℂ`, and its extension {forward}`TauCeti.Polylog.singleValuedSphere` to
the Riemann sphere {lean}`OnePoint ℂ` by the value $`0` at $`\infty`. No case distinction is
needed at $`0` and $`1`: every $`\operatorname{Li}_j` vanishes at $`0`, and at $`1` the
logarithm $`\log |1|` vanishes, so the sum reduces to $`\operatorname{Li}_n(1) = \zeta(n)`,
whose imaginary part is zero. For $`n \ge 2` the endpoint values $`L_n(0) = 0` and
$`L_n(1) = \zeta(n)` (odd $`n`) or $`0` (even $`n`) are therefore theorems rather than
conventions; they are the values of the classical continuous extension of $`L_n`.

On the unit circle $`\log |z| = 0`, so $`L_n(z) = \pi_n(\operatorname{Li}_n(z))`: the parity
projection of Mathlib's exponential zeta function, with Fourier series
$`\sum \cos(k t) / k^n` in odd weight and $`\sum \sin(k t) / k^n` in even weight at
$`z = e^{it}`. In weight two, $`c_0 = 1` and $`c_1 = -1` give
$`L_2(z) = \operatorname{Im}(\operatorname{Li}_2(z) - \operatorname{Li}_1(z) \log |z|)`, which
is the Bloch–Wigner function {name}`TauCeti.Polylog.blochWigner`. Even weights vanish on the
real axis: on $`(-\infty, 1]` every $`\operatorname{Li}_j` is real, and on the cut
$`(1, \infty)` the imaginary parts combine into a vanishing odd Bernoulli transform; from the
closed-disc values $`\operatorname{Li}_n(-1) = (2^{1 - n} - 1) \zeta(n)`, odd weights do not
vanish identically on the real axis: $`L_3(-1) = -3 \zeta(3) / 4`.

The definition is meant for $`n \ge 2`. In weight one the truncated sum is $`-\log |1 - z|`,
which is neither $`\log |z|` nor Zagier's $`P_1(z) = \log |z| / 2 - \log |1 - z|`, whose extra
term $`k = n` (with the auxiliary convention $`\operatorname{Li}_0 = -1/2`) has vanishing
projection in every weight $`n \ge 2`; in weight zero the sum is empty.

## Main definitions

* {forward}`TauCeti.Polylog.singleValued`: Zagier's single-valued polylogarithm
  $`L_n : \mathbb{C} \to \mathbb{R}`.
* {forward}`TauCeti.Polylog.singleValuedSphere`: its extension to {lean}`OnePoint ℂ` by
  $`L_n(\infty) = 0`.

## Main results

* {forward}`TauCeti.Polylog.singleValued_zero`: $`L_n(0) = 0`.
* {forward}`TauCeti.Polylog.singleValued_one_of_odd`,
  {forward}`TauCeti.Polylog.singleValued_one_of_even`:
  $`L_n(1) = \zeta(n)` for odd $`n \ge 2`, and $`L_n(1) = 0` for even $`n`, a case of
  {forward}`TauCeti.Polylog.singleValued_ofReal_of_even`: $`L_n(x) = 0` for even $`n` and every
  real $`x`; {forward}`TauCeti.Polylog.singleValued_one_pos_of_odd` and
  {forward}`TauCeti.Polylog.singleValued_three_one` record $`L_3(1) = \zeta(3) > 0`.
* {forward}`TauCeti.Polylog.singleValued_of_norm_eq_one`: on the unit circle,
  $`L_n(z) = \pi_n(\operatorname{Li}_n(z))`.
* {forward}`TauCeti.Polylog.singleValued_exp_two_pi_mul_I`:
  $`L_n(e^{2\pi i a}) = \pi_n(\operatorname{expZeta}(a, n))`.
* {forward}`TauCeti.Polylog.hasSum_singleValued_exp_mul_I_of_odd`,
  {forward}`TauCeti.Polylog.hasSum_singleValued_exp_mul_I_of_even`: the Fourier series of
  $`L_n` on the unit circle.
* {forward}`TauCeti.Polylog.singleValued_neg_one_of_odd`,
  {forward}`TauCeti.Polylog.singleValued_three_neg_one`:
  $`L_n(-1) = (2^{1 - n} - 1) \zeta(n)` for odd $`n \ge 2`, so $`L_3(-1) = -3 \zeta(3) / 4`.
* {forward}`TauCeti.Polylog.singleValued_two_eq_blochWigner`: $`L_2 = D`.

## References

* Don Zagier, _Polylogarithms, Dedekind zeta functions and the algebraic K-theory of fields_,
  in _Arithmetic Algebraic Geometry_ (Texel, 1989), Progress in Mathematics 89,
  Birkhäuser (1991), pp. 391–430, §7, (33), p. 413, and p. 414.
* Joseph Oesterlé, _Polylogarithmes_, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §3.1, (18)–(19), p. 57, and §3.2, (23)–(24), p. 58.
* Alexander B. Goncharov and Daniil Rudenko, _Motivic correlators, cluster varieties and Zagier's
  conjecture on $`\zeta_F(4)`_, arXiv:1803.08585, §1.1, (1), p. 3.
-/

public section

open Finset Real
open scoped OnePoint

namespace TauCeti.Polylog

/-- *Zagier's single-valued polylogarithm* $`L_n(z)`: the real part (odd {lean}`n`) or the imaginary
part (even {lean}`n`) of $`\sum_{k < n} c_k \operatorname{Li}_{n - k}(z) \log^k |z|`, with the
Bernoulli coefficients {forward_lean}`cₖ = bernoulliCoeff k` and the principal polylogarithms. It
takes the values $`L_n(0) = 0` ({forward}`singleValued_zero`) and $`L_n(1) = \zeta(n)` for odd
$`n \ge 2` or $`0` for even {lean}`n` ({forward}`singleValued_one_of_odd`,
{forward}`singleValued_one_of_even`), and in weight two it is the Bloch–Wigner function
({forward}`singleValued_two_eq_blochWigner`). It is meant for $`n \ge 2`. -/
noncomputable def singleValued (n : ℕ) (z : ℂ) : ℝ :=
  let w : ℂ := ∑ k ∈ range n,
    (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) z * (Real.log ‖z‖ : ℂ) ^ k
  if Odd n then w.re else w.im

/-- The defining finite Bernoulli sum of {name}`singleValued`, at every point of $`\mathbb{C}`. -/
theorem singleValued_def (n : ℕ) (z : ℂ) :
    singleValued n z =
      let w : ℂ := ∑ k ∈ range n,
        (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) z * (Real.log ‖z‖ : ℂ) ^ k
      if Odd n then w.re else w.im :=
  (rfl)

/-- In odd weight, $`L_n(z)` is the real part of the Bernoulli sum. -/
theorem singleValued_of_odd {n : ℕ} (hodd : Odd n) (z : ℂ) :
    singleValued n z = (∑ k ∈ range n,
      (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) z * (Real.log ‖z‖ : ℂ) ^ k).re := by
  simp [singleValued_def, hodd]

/-- In even weight, $`L_n(z)` is the imaginary part of the Bernoulli sum. -/
theorem singleValued_of_even {n : ℕ} (heven : Even n) (z : ℂ) :
    singleValued n z = (∑ k ∈ range n,
      (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) z * (Real.log ‖z‖ : ℂ) ^ k).im := by
  simp [singleValued_def, Nat.not_odd_iff_even.mpr heven]

/-- $`L_n(0) = 0` in every weight. -/
@[simp]
theorem singleValued_zero (n : ℕ) : singleValued n 0 = 0 := by
  simp [singleValued_def]

/-- On the unit circle the logarithmic corrections vanish: for $`n \ge 1` and $`\|z\| = 1`,
$`L_n(z)` is the real part (odd {lean}`n`) or imaginary part (even {lean}`n`) of
$`\operatorname{Li}_n(z)`. This includes the point $`z = 1`. -/
theorem singleValued_of_norm_eq_one {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    singleValued n z = if Odd n then (polylog n z).re else (polylog n z).im := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [singleValued_def, hz, Finset.sum_range_succ']

/-- For odd $`n \ge 2`, the value of $`L_n` at $`1` is the zeta value $`\zeta(n)`. -/
theorem singleValued_one_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    singleValued n 1 = (riemannZeta n).re := by
  rw [singleValued_of_norm_eq_one (by omega) norm_one, polylog_one_eq_riemannZeta (by omega),
    Int.cast_natCast]
  simp [hodd]

/-- For even {lean}`n`, $`L_n` vanishes on the real axis. On $`(-\infty, 1]` every principal
polylogarithm is real; on the cut $`(1, \infty)`,
$`\operatorname{Im} \operatorname{Li}_{n - k}(x) = -\pi \log^{n - k - 1} x / (n - k - 1)!` and the
terms add up to $`-\pi \log^{n - 1} x \sum_{k < n} c_k / (n - 1 - k)!`, which vanishes as $`n - 1`
is odd. -/
theorem singleValued_ofReal_of_even {n : ℕ} (heven : Even n) (x : ℝ) :
    singleValued n x = 0 := by
  rw [singleValued_of_even heven, Complex.im_sum]
  rcases le_or_gt x 1 with hx | hx
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Complex.mul_im, polylog_ofReal_im _ (Or.inr hx), ← Complex.ofReal_pow]
  obtain _ | m := n
  · simp
  have hodd : Odd m := by simpa [Nat.even_add_one] using heven
  have hsum := congrArg (fun q : ℚ ↦ -π * Real.log x ^ m * (q : ℝ))
    (sum_bernoulliCoeff_div_factorial_eq_zero_of_odd hodd)
  simp only [Rat.cast_sum, Finset.mul_sum, Rat.cast_zero, mul_zero] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hcast : ((m + 1 : ℕ) : ℤ) - k = ((m + 1 - k : ℕ) : ℤ) := by omega
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith), ← Complex.ofReal_pow]
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.ratCast_im,
    Complex.ratCast_re, polylog_ofReal_im_of_one_lt (by omega : 1 ≤ m + 1 - k) hx]
  rw [show m + 1 - k - 1 = m - k by omega,
    show Real.log x ^ m = Real.log x ^ (m - k) * Real.log x ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk]]
  push_cast
  ring

/-- For even {lean}`n`, $`L_n` vanishes at $`1`. -/
theorem singleValued_one_of_even {n : ℕ} (heven : Even n) : singleValued n 1 = 0 := by
  exact_mod_cast singleValued_ofReal_of_even heven 1

/-- For odd $`n \ge 2`, $`L_n(1) = \zeta(n)` is positive. -/
theorem singleValued_one_pos_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    0 < singleValued n 1 := by
  rw [singleValued_one_of_odd hn hodd]
  exact_mod_cast riemannZeta_re_pos_of_one_lt (x := n) (by exact_mod_cast hn)

/-- The trilogarithm keeps a zeta value at $`1`: $`L_3(1) = \zeta(3)`. -/
theorem singleValued_three_one : singleValued 3 1 = (riemannZeta 3).re := by
  simpa using singleValued_one_of_odd (n := 3) (by norm_num) (by decide)

/-- *$`L_n` on the unit circle and exponential zeta.* For $`n \ge 2` and real {lean}`a`,
$`L_n(e^{2\pi i a})` is the real part (odd {lean}`n`) or imaginary part (even {lean}`n`) of
Mathlib's exponential zeta function
$`\operatorname{expZeta}(a, n) = \sum_{k \ge 1} e^{2\pi i a k} / k^n`. -/
theorem singleValued_exp_two_pi_mul_I {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    singleValued n (Complex.exp (2 * π * Complex.I * a)) =
      if Odd n then (HurwitzZeta.expZeta a n).re else (HurwitzZeta.expZeta a n).im := by
  have h := polylog_exp_eq_expZeta (n := n) (by omega) a
  rw [Int.cast_natCast] at h
  rw [singleValued_of_norm_eq_one (by omega) (by simp [Complex.norm_exp]), h]

/-- The terms of the disc series of $`\operatorname{Li}_n` at a point $`e^{it}` of the unit circle,
with the real denominator $`(k + 1)^n` split off. -/
private theorem exp_mul_I_pow_div (n k : ℕ) (t : ℝ) :
    Complex.exp (t * Complex.I) ^ (k + 1) / (k + 1 : ℂ) ^ (n : ℤ) =
      Complex.exp (((k + 1) * t : ℝ) * Complex.I) / (((k + 1) ^ n : ℝ) : ℂ) := by
  rw [← Complex.exp_natCast_mul, zpow_natCast]
  push_cast
  ring_nf

/-- *Fourier series of $`L_n` in odd weight*: for odd $`n \ge 2` and real {lean}`t`,
$`L_n(e^{it}) = \sum_{k \ge 1} \cos(k t) / k^n`. -/
theorem hasSum_singleValued_exp_mul_I_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (t : ℝ) :
    HasSum (fun k : ℕ ↦ cos ((k + 1) * t) / (k + 1) ^ n)
      (singleValued n (Complex.exp (t * Complex.I))) := by
  rw [singleValued_of_norm_eq_one (by omega) (by simp [Complex.norm_exp])]
  simp only [hodd, ↓reduceIte]
  refine (Complex.hasSum_re (hasSum_polylog_of_norm_le_one (n := n) (by omega)
    (z := Complex.exp (t * Complex.I)) (by simp [Complex.norm_exp]))).congr_fun fun k ↦ ?_
  rw [exp_mul_I_pow_div, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]

/-- *Fourier series of $`L_n` in even weight*: for even $`n \ge 2` and real {lean}`t`,
$`L_n(e^{it}) = \sum_{k \ge 1} \sin(k t) / k^n`. -/
theorem hasSum_singleValued_exp_mul_I_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (t : ℝ) :
    HasSum (fun k : ℕ ↦ sin ((k + 1) * t) / (k + 1) ^ n)
      (singleValued n (Complex.exp (t * Complex.I))) := by
  rw [singleValued_of_norm_eq_one (by omega) (by simp [Complex.norm_exp])]
  simp only [Nat.not_odd_iff_even.mpr heven, ↓reduceIte]
  refine (Complex.hasSum_im (hasSum_polylog_of_norm_le_one (n := n) (by omega)
    (z := Complex.exp (t * Complex.I)) (by simp [Complex.norm_exp]))).congr_fun fun k ↦ ?_
  rw [exp_mul_I_pow_div, Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]

/-- *$`L_n` at $`-1` in odd weight*: for odd $`n \ge 2`, $`L_n(-1) = (2^{1 - n} - 1) \zeta(n)`.
Unlike the even weights, which vanish on the real axis ({name}`singleValued_ofReal_of_even`), odd
weights do not vanish identically on the real axis, as $`2^{1 - n} - 1` and $`\zeta(n)` are nonzero.
-/
theorem singleValued_neg_one_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    singleValued n (-1) = ((2 : ℝ) ^ (1 - (n : ℤ)) - 1) * (riemannZeta n).re := by
  rw [singleValued_of_norm_eq_one (by omega) (by simp),
    polylog_neg_one_eq_mul_riemannZeta (by omega), Int.cast_natCast]
  simp only [hodd, ↓reduceIte]
  have h2 : (2 : ℂ) ^ (1 - (n : ℤ)) - 1 = ((2 ^ (1 - (n : ℤ)) - 1 : ℝ) : ℂ) := by
    simp [Complex.ofReal_zpow]
  rw [h2, Complex.re_ofReal_mul]

/-- *The trilogarithm at $`-1`*: $`L_3(-1) = -3 \zeta(3) / 4`. -/
theorem singleValued_three_neg_one : singleValued 3 (-1) = -(3 / 4) * (riemannZeta 3).re := by
  rw [singleValued_neg_one_of_odd (n := 3) (by norm_num) (by decide)]
  norm_num

/-- *Weight two is the Bloch–Wigner function*: $`L_2(z) = D(z)` for every {lean}`z`, since
$`c_0 = 1`, $`c_1 = -1` and $`\operatorname{Im} \operatorname{Li}_1(z) = -\arg(1 - z)`. -/
theorem singleValued_two_eq_blochWigner (z : ℂ) : singleValued 2 z = blochWigner z := by
  rw [blochWigner_eq_im_polylog_two_sub_polylog_one_mul_log,
    singleValued_of_even (n := 2) (by decide)]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

/-! # The Riemann sphere -/

/-- The extension of $`L_n` to the Riemann sphere {lean}`OnePoint ℂ`, with value $`0` at $`\infty`.
-/
noncomputable def singleValuedSphere (n : ℕ) : OnePoint ℂ → ℝ :=
  fun p ↦ p.elim 0 (singleValued n)

/-- At finite points, {lean}`singleValuedSphere n` is the planar $`L_n`. -/
@[simp]
theorem singleValuedSphere_coe (n : ℕ) (z : ℂ) : singleValuedSphere n z = singleValued n z :=
  (rfl)

/-- At $`\infty`, {lean}`singleValuedSphere n` takes the value $`0`. -/
@[simp]
theorem singleValuedSphere_infty (n : ℕ) : singleValuedSphere n ∞ = 0 :=
  (rfl)

end TauCeti.Polylog
