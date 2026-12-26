/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Statistics.Estimation.HuberScore
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PositivePart
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import scripts.DocRoles

set_option doc.verso true

/-!
# Hampel's optimality of the Huber score

Let $`\Phi` be the standard Gaussian law, $`k \ge 0`, $`\psi_k` the Huber score and
$`a = 2\Phi(k) - 1`. Among scores $`\varphi` with $`\int x \varphi(x) \, d\Phi(x) = 1` and
$`|\varphi| \le k / a`, the normalized Huber score $`\psi_k / a` minimizes
$`\int \varphi^2 \, d\Phi`, and every minimizer agrees with it $`\Phi`-almost everywhere. The
statistical interpretation (not formalized here) is that $`\psi_k` minimizes the asymptotic variance
among location M-estimators with gross-error sensitivity at most $`k / a` at the normal model (van
der Vaart, _Asymptotic Statistics_, Example 5.29, pp. 59–60).

The proof minimizes the Lagrangian $`\varphi^2 - 2 x \varphi / a` pointwise under the constraint
$`|\varphi| \le k / a`: its minimizer is $`\psi_k / a`, the nearest point of $`[-k / a, k / a]` to
$`x / a`, and the excess over the minimum is at least $`(\varphi - \psi_k / a)^2`.

## Main results

* {forward}`TauCeti.integral_mul_huberScore_gaussianReal`:
  $`\int x \psi_k(x) \, d\Phi(x) = 2\Phi(k) - 1` for $`k \ge 0`.
* {forward}`TauCeti.integral_sq_huberScore_div_le_of_abs_le`: the same optimality and uniqueness at
  every finite measure $`\mu` on $`\mathbb{R}`, with $`a = \int x \psi_k(x) \, d\mu(x)`.
* {forward}`TauCeti.integral_sq_huberScore_le_of_abs_le`: Hampel's optimality of the Huber score,
  with almost-everywhere uniqueness of the minimizer.

The computation of $`\int x \psi_k \, d\Phi` and the inequality are adapted from the project
lean-CKSD ([https://github.com/bjbraams/lean-CKSD][leanCKSD]), file CKSD/Asymptotics/Robustness.lean
in that repository
({forward (full := TauCeti.integral_mul_huberScore_gaussianReal)}`integral_mul_huberScore_gaussianReal`,
the source's lemma bounding the integral of the squared Huber score).

[leanCKSD]: https://github.com/bjbraams/lean-CKSD
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

/-- For $`k \ge 0` and the standard Gaussian law $`\Phi`,
$`\int x \psi_k(x) \, d\Phi(x) = 2\Phi(k) - 1`, where $`\psi_k` is the Huber score. -/
theorem integral_mul_huberScore_gaussianReal {k : ℝ} (hk : 0 ≤ k) :
    ∫ x, x * huberScore k x ∂gaussianReal 0 1 = 2 * cdf (gaussianReal 0 1) k - 1 := by
  have hsplit (x : ℝ) : x * huberScore k x =
      x ^ 2 - x * max (x - k) 0 - (-x) * max (-x - k) 0 := by
    rcases le_total x (-k) with h | h
    · rw [huberScore_of_le_neg h]
      simp only [max_def]; split_ifs <;> nlinarith
    rcases le_total x k with h' | h'
    · rw [huberScore_of_abs_le (abs_le.2 ⟨h, h'⟩)]
      simp only [max_def]; split_ifs <;> nlinarith
    · rw [huberScore_of_ge hk h']
      simp only [max_def]; split_ifs <;> nlinarith
  have h2 := TauCeti.integrable_pow_gaussianReal 0 1 2
  have hA := Probability.integrable_mul_max_sub_gaussianReal 0 1 k
  have hmap : (gaussianReal 0 1).map (fun x ↦ -x) = gaussianReal 0 1 := by
    simp [gaussianReal_map_neg]
  have hB : Integrable (fun x ↦ (-x) * max (-x - k) 0) (gaussianReal 0 1) := by
    rw [← hmap] at hA
    exact (integrable_map_measure (g := fun x ↦ x * max (x - k) 0) (f := fun x : ℝ ↦ -x)
      (by fun_prop) (by fun_prop)).1 hA
  have hBint : ∫ x, (-x) * max (-x - k) 0 ∂gaussianReal 0 1 =
      ∫ x, x * max (x - k) 0 ∂gaussianReal 0 1 := by
    conv_rhs => rw [← hmap]
    rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hsplit]
  rw [integral_sub (f := fun x ↦ x ^ 2 - x * max (x - k) 0)
    (g := fun x ↦ -x * max (-x - k) 0) (h2.sub hA) hB, integral_sub h2 hA, hBint,
    Probability.integral_mul_max_sub_gaussianReal, Probability.integral_sq_gaussianReal,
    Measure.measureReal_Ioi_eq_one_sub_cdf]
  simp only [NNReal.coe_one, sq, zero_mul, add_zero]
  ring

/-- The pointwise Lagrangian inequality behind Hampel's optimality: for $`a \ge 0` and
$`|y| \le k / a`, with $`\psi = \psi_k(x) / a`,
$`y^2 \ge \psi^2 + 2 (x y - x \psi) / a + (y - \psi)^2`. -/
private theorem sq_huberScore_div_add_le {k a y : ℝ} (ha : 0 ≤ a) (hy : |y| ≤ k / a) (x : ℝ) :
    (huberScore k x / a) ^ 2 + 2 / a * (x * y - x * (huberScore k x / a)) +
      (y - huberScore k x / a) ^ 2 ≤ y ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp_all
  have hay : |a * y| ≤ k := by
    rw [abs_mul, abs_of_pos ha]
    exact (le_div_iff₀' ha).1 hy
  have key := sub_huberScore_mul_huberScore_sub_nonneg hay x
  have hid : y ^ 2 - ((huberScore k x / a) ^ 2 + 2 / a * (x * y - x * (huberScore k x / a)) +
      (y - huberScore k x / a) ^ 2) =
      2 * ((a * y - huberScore k x) * (huberScore k x - x)) / a ^ 2 := by
    field_simp
    ring
  have : 0 ≤ 2 * ((a * y - huberScore k x) * (huberScore k x - x)) / a ^ 2 := by positivity
  linarith

/-- *Hampel's optimality of the Huber score at a general model.* Let {lean}`μ` be a finite measure
on $`\mathbb{R}` and $`a \ge 0` with $`\int x \psi_k(x) \, d\mu(x) = a`. For every {lean}`φ` with
$`\int x \varphi(x) \, d\mu(x) = 1` and $`|\varphi| \le k / a` {lean}`μ`-almost everywhere,
$`\int (\psi_k / a)^2 \, d\mu \le \int \varphi^2 \, d\mu`, and equality forces
$`\varphi = \psi_k / a` {lean}`μ`-almost everywhere. At $`a = 0` no {lean}`φ` satisfies the
hypotheses. -/
theorem integral_sq_huberScore_div_le_of_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ] {k a : ℝ}
    (ha : 0 ≤ a) (hψ : ∫ x, x * huberScore k x ∂μ = a) {φ : ℝ → ℝ}
    (h1 : ∫ x, x * φ x ∂μ = 1) (hb : ∀ᵐ x ∂μ, |φ x| ≤ k / a) :
    ∫ x, (huberScore k x / a) ^ 2 ∂μ ≤ ∫ x, φ x ^ 2 ∂μ ∧
      (∫ x, φ x ^ 2 ∂μ = ∫ x, (huberScore k x / a) ^ 2 ∂μ →
        φ =ᵐ[μ] fun x ↦ huberScore k x / a) := by
  have hxφ := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  rcases ha.eq_or_lt with rfl | ha
  · refine absurd h1 ?_
    rw [integral_congr_ae (hb.mono fun x hx ↦ by simp_all : ∀ᵐ x ∂μ, x * φ x = 0), integral_zero]
    exact zero_ne_one
  have hφm := hxφ.aestronglyMeasurable.of_id_mul
  have hk : 0 ≤ k := by
    have : (ae μ).NeBot := ae_neBot.2 (by rintro rfl; simp at h1)
    obtain ⟨x, hx⟩ := hb.exists
    exact (mul_nonneg ((abs_nonneg _).trans hx) ha.le).trans_eq (div_mul_cancel₀ k ha.ne')
  set ψ : ℝ → ℝ := fun x ↦ huberScore k x / a
  have hψb (x : ℝ) : |ψ x| ≤ k / a := by
    simp only [ψ, abs_div, abs_of_pos ha]
    exact div_le_div_of_nonneg_right (abs_huberScore_le hk x) ha.le
  have hφ2 : Integrable (fun x ↦ φ x ^ 2) μ := Integrable.of_bound (hφm.pow 2) ((k / a) ^ 2)
    (hb.mono fun x hx ↦ by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hψ2 : Integrable (fun x ↦ ψ x ^ 2) μ := Integrable.of_bound (by fun_prop) ((k / a) ^ 2)
    (ae_of_all _ fun x ↦ by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hψb x) 2)
  have hxψ1 : ∫ x, x * ψ x ∂μ = 1 := by
    simp only [ψ, mul_div_assoc']
    rw [integral_div, hψ, div_self ha.ne']
  have hxψ := Integrable.of_integral_ne_zero (hxψ1.trans_ne one_ne_zero)
  set L : ℝ → ℝ := fun x ↦ ψ x ^ 2 + 2 / a * (x * φ x - x * ψ x)
  have hL : Integrable L μ := hψ2.add ((hxφ.sub hxψ).const_mul _)
  have hLint : ∫ x, L x ∂μ = ∫ x, ψ x ^ 2 ∂μ := by
    simp only [L]
    rw [integral_add (f := fun x ↦ ψ x ^ 2) (g := fun x ↦ 2 / a * (x * φ x - x * ψ x)) hψ2
      ((hxφ.sub hxψ).const_mul _), integral_const_mul,
      integral_sub hxφ hxψ, h1, hxψ1, sub_self, mul_zero, add_zero]
  have hpt : ∀ᵐ x ∂μ, L x + (φ x - ψ x) ^ 2 ≤ φ x ^ 2 :=
    hb.mono fun x hx ↦ sq_huberScore_div_add_le ha.le hx x
  have hle : ∀ᵐ x ∂μ, L x ≤ φ x ^ 2 := hpt.mono fun x hx ↦ by linarith [sq_nonneg (φ x - ψ x)]
  refine ⟨hLint ▸ integral_mono_ae hL hφ2 hle, fun heq ↦ ?_⟩
  have hzero : (fun x ↦ φ x ^ 2 - L x) =ᵐ[μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun x hx ↦ ?_) (hφ2.sub hL)).1 ?_
    · simpa using hx
    · simp only [Pi.sub_apply]
      rw [integral_sub hφ2 hL, hLint, heq, sub_self]
  filter_upwards [hpt, hzero] with x hx hx0
  have hsq : (φ x - ψ x) ^ 2 = 0 :=
    le_antisymm (by simp only [Pi.zero_apply] at hx0; linarith) (sq_nonneg _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

/-- *Hampel's optimality of the Huber score.* Let $`\Phi` be the standard Gaussian law, $`k \ge 0`
and $`a = 2\Phi(k) - 1`. For every {lean}`φ` with $`\int x \varphi(x) \, d\Phi(x) = 1` and
$`|\varphi| \le k / a` $`\Phi`-almost everywhere,
$`\int (\psi_k / a)^2 \, d\Phi \le \int \varphi^2 \, d\Phi`, and equality forces
$`\varphi = \psi_k / a` $`\Phi`-almost everywhere. At $`k = 0` no {lean}`φ` satisfies the
hypotheses. -/
theorem integral_sq_huberScore_le_of_abs_le (k : ℝ) (hk : 0 ≤ k) (φ : ℝ → ℝ)
    (h1 : ∫ x, x * φ x ∂gaussianReal 0 1 = 1)
    (hb : ∀ᵐ x ∂gaussianReal 0 1, |φ x| ≤ k / (2 * cdf (gaussianReal 0 1) k - 1)) :
    ∫ x, (huberScore k x / (2 * cdf (gaussianReal 0 1) k - 1)) ^ 2 ∂gaussianReal 0 1 ≤
        ∫ x, φ x ^ 2 ∂gaussianReal 0 1 ∧
      (∫ x, φ x ^ 2 ∂gaussianReal 0 1 =
          ∫ x, (huberScore k x / (2 * cdf (gaussianReal 0 1) k - 1)) ^ 2 ∂gaussianReal 0 1 →
        φ =ᵐ[gaussianReal 0 1] fun x ↦ huberScore k x / (2 * cdf (gaussianReal 0 1) k - 1)) := by
  refine integral_sq_huberScore_div_le_of_abs_le ?_ (integral_mul_huberScore_gaussianReal hk) h1 hb
  linarith [monotone_cdf (gaussianReal 0 1) hk, Probability.cdf_gaussianReal_self 0 one_ne_zero]

end TauCeti
