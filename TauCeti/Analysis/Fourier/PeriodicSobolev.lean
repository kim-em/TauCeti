/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Sobolev.Circle.Basic
import TauCeti.Algebra.Ring.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Periodic Sobolev norms through Fourier coefficients

For $`u : \mathbb{R} \to \mathbb{C}` with Fourier coefficients
$`c_k(u) = (2\pi)^{-1} \int_0^{2\pi} \exp(-i k x) u(x)\, dx` (Mathlib's
{name}`AddCircle.fourierCoeffOn` on $`[0, 2\pi]`), the periodic Sobolev seminorm and norm are
$`|u|_m = \left(\sum_k |k|^{2m} |c_k(u)|^2\right)^{1/2}` ({forward}`TauCeti.fourierSobolevSeminorm`)
and $`\|u\|_l = \left(\sum_k (1 + |k|^{2l}) |c_k(u)|^2\right)^{1/2}`
({forward}`TauCeti.fourierSobolevNorm`), with values in $`\mathbb{R}\ge0\infty`.

For a $`2\pi`-periodic $`u` of class $`C^m`, $`|u|_m^2 = (2\pi)^{-1} \int_0^{2\pi} |u^{(m)}|^2`: the
coefficients of $`u^{(m)}` are $`(i k)^m c_k(u)`
({name}`TauCeti.fourierCoeffOn_iteratedDeriv_two_pi`), and Parseval's identity
({name}`AddCircle.hasSum_sq_fourierCoeffOn`) applies to $`u^{(m)}`.

The norm $`\|u\|_l` is finite exactly when the coefficients form an element $`a` of the Sobolev
space {forward_lean}`TauCeti.CircleSobolev l ℂ`, whose weights are $`(1 + |k|)^l`, and then
$`\|u\|_l \le \sqrt{2} \|a\|` and $`\|a\| \le 2^l \|u\|_l`. The proof compares the weights termwise:
$`1 + |k|^{2l} \le 2 (1 + |k|)^{2l}` and $`(1 + |k|)^{2l} \le 2^{2l - 1} (1 + |k|^{2l})`.

## Main results

* {forward}`TauCeti.fourierSobolevSeminorm_sq_eq_integral`: the seminorm on the physical side.
* {forward}`TauCeti.fourierSobolevNorm_comparable_circleSobolev`: comparison with
  {forward_lean (ns := TauCeti)}`CircleSobolev`.

## References

* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*, Springer, 2006, §5.1, (5.1.7), p. 269, and (5.1.9), p. 270.
-/

public section

noncomputable section

open Complex Real Function MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The periodic Sobolev seminorm $`|u|_m = \left(\sum_k |k|^{2m} |c_k(u)|^2\right)^{1/2}`, in
$`\mathbb{R}\ge0\infty`, with the Fourier coefficients $`c_k(u)` of {lean}`u` on $`[0, 2\pi]`. -/
def fourierSobolevSeminorm (m : ℕ) (u : ℝ → ℂ) : ℝ≥0∞ :=
  (∑' k : ℤ, ((‖(k : ℂ)‖₊ : ℝ≥0∞) ^ (2 * m) *
    (‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖₊ : ℝ≥0∞) ^ 2)) ^ (1 / 2 : ℝ)

/-- The periodic Sobolev norm $`\|u\|_l = \left(\sum_k (1 + |k|^{2l}) |c_k(u)|^2\right)^{1/2}`, in
$`\mathbb{R}\ge0\infty`, with the Fourier coefficients $`c_k(u)` of {lean}`u` on $`[0, 2\pi]`. At
$`k = 0` the weight is $`1 + 0^{2l}`, which is $`2` for $`l = 0`. -/
def fourierSobolevNorm (l : ℕ) (u : ℝ → ℂ) : ℝ≥0∞ :=
  (∑' k : ℤ, ((1 + (‖(k : ℂ)‖₊ : ℝ≥0∞) ^ (2 * l)) *
    (‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖₊ : ℝ≥0∞) ^ 2)) ^ (1 / 2 : ℝ)

/-- The squared periodic Sobolev seminorm as a weighted sum of squared coefficients. -/
theorem fourierSobolevSeminorm_sq (m : ℕ) (u : ℝ → ℂ) :
    fourierSobolevSeminorm m u ^ 2 =
      ∑' k : ℤ, ((‖(k : ℂ)‖₊ : ℝ≥0∞) ^ (2 * m) *
        (‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖₊ : ℝ≥0∞) ^ 2) := by
  unfold fourierSobolevSeminorm
  simpa [one_div] using ENNReal.rpow_inv_natCast_pow two_ne_zero _

/-- The squared periodic Sobolev norm as a weighted sum of squared coefficients. -/
theorem fourierSobolevNorm_sq (l : ℕ) (u : ℝ → ℂ) :
    fourierSobolevNorm l u ^ 2 =
      ∑' k : ℤ, ((1 + (‖(k : ℂ)‖₊ : ℝ≥0∞) ^ (2 * l)) *
        (‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖₊ : ℝ≥0∞) ^ 2) := by
  unfold fourierSobolevNorm
  simpa [one_div] using ENNReal.rpow_inv_natCast_pow two_ne_zero _

/-- The periodic Sobolev seminorm with real summands embedded in $`\mathbb{R}\ge0\infty`. -/
theorem fourierSobolevSeminorm_eq_rpow_tsum (m : ℕ) (u : ℝ → ℂ) :
    fourierSobolevSeminorm m u = (∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ (2 * m) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  unfold fourierSobolevSeminorm
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← ENNReal.coe_pow, coe_mul_nnnorm_sq]
  push_cast
  rw [Complex.norm_intCast]

/-- The periodic Sobolev norm with real summands embedded in $`\mathbb{R}\ge0\infty`. -/
theorem fourierSobolevNorm_eq_rpow_tsum (l : ℕ) (u : ℝ → ℂ) :
    fourierSobolevNorm l u = (∑' k : ℤ, ENNReal.ofReal ((1 + |(k : ℝ)| ^ (2 * l)) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  unfold fourierSobolevNorm
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← ENNReal.coe_pow, ← ENNReal.coe_one, ← ENNReal.coe_add, coe_mul_nnnorm_sq]
  push_cast
  rw [Complex.norm_intCast]

/-- *The seminorm on the physical side.* For a $`2\pi`-periodic {lean}`u` of class $`C^m`,
$`|u|_m^2 = (2\pi)^{-1} \int_0^{2\pi} |u^{(m)}|^2`. -/
theorem fourierSobolevSeminorm_sq_eq_integral (m : ℕ) (u : ℝ → ℂ) (hu : ContDiff ℝ m u)
    (hper : Periodic u (2 * π)) :
    fourierSobolevSeminorm m u ^ 2 =
      ENNReal.ofReal ((2 * π)⁻¹ * ∫ x in (0 : ℝ)..2 * π, ‖iteratedDeriv m u x‖ ^ 2) := by
  set g := iteratedDeriv m u
  have hg : Continuous g := hu.continuous_iteratedDeriv m le_rfl
  have hL2 : MemLp g 2 (volume.restrict (Ioc 0 (2 * π))) := hg.memLp_restrict_Ioc 2
  have hP := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2
  rw [sub_zero, smul_eq_mul] at hP
  rw [fourierSobolevSeminorm_sq, ← hP.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ by positivity) hP.summable]
  refine tsum_congr fun k ↦ ?_
  rw [fourierCoeffOn_iteratedDeriv_two_pi hu hper, ← ENNReal.coe_pow, coe_mul_nnnorm_sq]
  push_cast
  congr 1
  simp [norm_pow, mul_pow, ← pow_mul, mul_comm m]

/-- $`(1 + |k|^{2l}) |z|^2 \le 2 ((1 + |k|)^l |z|)^2`. -/
private theorem fourierTerm_le_circleTerm (l : ℕ) (k : ℤ) (z : ℂ) :
    (1 + |(k : ℝ)| ^ (2 * l)) * ‖z‖ ^ 2 ≤ 2 * (CircleSobolev.weight l k * ‖z‖) ^ 2 := by
  rw [CircleSobolev.weight_natCast, mul_pow, ← pow_mul, mul_comm l, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simpa only [one_pow] using pow_add_pow_le' (n := 2 * l) zero_le_one (abs_nonneg (k : ℝ))

/-- $`((1 + |k|)^l |z|)^2 \le 4^l (1 + |k|^{2l}) |z|^2`. -/
private theorem circleTerm_le_fourierTerm (l : ℕ) (k : ℤ) (z : ℂ) :
    (CircleSobolev.weight l k * ‖z‖) ^ 2 ≤ 4 ^ l * ((1 + |(k : ℝ)| ^ (2 * l)) * ‖z‖ ^ 2) := by
  rw [CircleSobolev.weight_natCast, mul_pow, ← pow_mul, mul_comm l, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (add_pow_le zero_le_one (abs_nonneg (k : ℝ)) (2 * l)).trans ?_
  rw [one_pow, four_pow_eq_two_pow_two_mul]
  gcongr
  · norm_num
  · omega

/-- When the squared norm is a convergent real series, $`\|u\|_l` is its real square root. -/
private theorem fourierSobolevNorm_eq_ofReal_sqrt (l : ℕ) (u : ℝ → ℂ)
    (hs : Summable fun k : ℤ ↦ (1 + |(k : ℝ)| ^ (2 * l)) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖ ^ 2) :
    fourierSobolevNorm l u = ENNReal.ofReal √(∑' k : ℤ, (1 + |(k : ℝ)| ^ (2 * l)) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖ ^ 2) := by
  -- Summability lets us take the square root in ℝ before embedding the result.
  rw [fourierSobolevNorm_eq_rpow_tsum, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow]

/-- *Comparison with the Sobolev space on the circle.* The norm $`\|u\|_l` is finite exactly when
the Fourier coefficients of {lean}`u` form an element $`a` of {lean}`CircleSobolev l ℂ`, and then
$`\|u\|_l \le \sqrt{2} \|a\|` and $`\|a\| \le 2^l \|u\|_l`. -/
theorem fourierSobolevNorm_comparable_circleSobolev (l : ℕ) (u : ℝ → ℂ) :
    (fourierSobolevNorm l u < ∞ ↔
        ∃ a : CircleSobolev l ℂ, a.coeff = AddCircle.fourierCoeffOn Real.two_pi_pos u) ∧
      ∀ a : CircleSobolev l ℂ, a.coeff = AddCircle.fourierCoeffOn Real.two_pi_pos u →
        fourierSobolevNorm l u ≤ ENNReal.ofReal (Real.sqrt 2 * ‖a‖) ∧
          ENNReal.ofReal ‖a‖ ≤ 2 ^ l * fourierSobolevNorm l u := by
  set c := AddCircle.fourierCoeffOn Real.two_pi_pos u
  set w : ℤ → ℝ := fun k ↦ (1 + |(k : ℝ)| ^ (2 * l)) * ‖c k‖ ^ 2
  set W : ℤ → ℝ := fun k ↦ (CircleSobolev.weight l k * ‖c k‖) ^ 2
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ by positivity
  -- Compare the squared contributions of each frequency before summing.
  have hwW : ∀ k, w k ≤ 2 * W k := fun k ↦ fourierTerm_le_circleTerm l k (c k)
  have hWw : ∀ k, W k ≤ 4 ^ l * w k := fun k ↦ circleTerm_le_fourierTerm l k (c k)
  have hsum : Summable w ↔ Summable W :=
    ⟨fun h ↦ (h.mul_left (4 ^ l)).of_nonneg_of_le (fun k ↦ by positivity) hWw,
      fun h ↦ (h.mul_left 2).of_nonneg_of_le hw0 hwW⟩
  have hnorm : fourierSobolevNorm l u = (∑' k, ENNReal.ofReal (w k)) ^ (1 / 2 : ℝ) :=
    fourierSobolevNorm_eq_rpow_tsum l u
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [CircleSobolev.exists_coeff_eq_iff, CircleSobolev.memℓp_weight_smul_iff, ← hsum, hnorm,
      ENNReal.rpow_lt_top_iff_of_pos (by norm_num), lt_top_iff_ne_top]
    simpa only [Real.eNorm_of_nonneg (hw0 _), Real.norm_of_nonneg (hw0 _)] using
      tsum_eNorm_ne_top_iff_summable_norm (f := w)
  have hWs : HasSum W (‖a‖ ^ 2) := by
    simpa only [W, ha] using CircleSobolev.hasSum_sq_weight_mul_norm_coeff a
  have hws : Summable w := hsum.2 hWs.summable
  have hT := hasSum_le hwW hws.hasSum (hWs.mul_left 2)
  have hT' := hasSum_le hWw hWs (hws.hasSum.mul_left (4 ^ l))
  -- Take square roots of the two bounds on the real sums.
  rw [fourierSobolevNorm_eq_ofReal_sqrt l u hws]
  constructor
  · refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hT).trans_eq ?_)
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _)]
  · -- Bring the factor 2^l inside ofReal to compare real quantities.
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖a‖ = √(‖a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(4 ^ l * ∑' k, w k) := Real.sqrt_le_sqrt hT'
      _ = 2 ^ l * √(∑' k, w k) := by
        rw [Real.sqrt_mul (by positivity), four_pow_eq_two_pow_two_mul, pow_mul',
          Real.sqrt_sq (by positivity)]

end TauCeti
