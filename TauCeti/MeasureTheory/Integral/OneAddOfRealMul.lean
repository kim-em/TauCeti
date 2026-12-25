/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Complex.OneAddOfRealMul
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals of the kernel $`t / (1 + t m)`

Let $`\nu` be a finite measure on $`\mathbb{R}` and $`m` a complex number off the real axis. The
kernel $`t \mapsto t / (1 + t m)` is bounded by $`|\operatorname{Im} m|^{-1}`, so it is
$`\nu`-integrable and its modulus lies in $`L^2(\nu)`. This file computes the imaginary part
$`-\operatorname{Im} m \int |t / (1 + t m)|^2 \, d\nu` of its integral, factors the difference of
two such integrals through $`m_1 - m_2`, and bounds their mixed integral by the Cauchy–Schwarz
inequality. When $`\nu` has a finite second moment and $`s |m|^2 \le \operatorname{Im} m` for some
$`s > 0`, it bounds $`\operatorname{Im} m \int |t / (1 + t m)|^2 \, d\nu` by
$`s^{-1} \int t^2 \, d\nu`.

It also treats $`z - y \int t / (1 + t m) \, d\nu`, the right side of Silverstein's equation
$`-m^{-1} = z - y \int t / (1 + t m) \, d\nu` for the companion transform of a population covariance
spectrum. Its imaginary part is
$`\operatorname{Im} z + y \operatorname{Im} m \int |t / (1 + t m)|^2 \, d\nu` for a finite measure.
For any measure, $`y \ge 0` and $`m` in the closed upper half-plane, this imaginary part is at least
$`\operatorname{Im} z`, so $`z - y \int t / (1 + t m) \, d\nu` does not vanish when $`z` lies in the
upper half-plane.

## Main results

* {forward}`TauCeti.integrable_ofReal_div_one_add_ofReal_mul`,
  {forward}`TauCeti.memLp_norm_ofReal_div_one_add_ofReal_mul`: integrability of the kernel.
* {forward}`TauCeti.im_integral_ofReal_div_one_add_ofReal_mul`,
  {forward}`TauCeti.im_integral_ofReal_div_one_add_ofReal_mul_nonpos`,
  {forward}`TauCeti.im_mul_integral_sq_norm_ofReal_div_one_add_ofReal_mul_nonneg`: the imaginary
  part of its integral, and its sign.
* {forward}`TauCeti.integral_sub_integral_ofReal_div_one_add_ofReal_mul`: the difference of two
  integrals.
* {forward}`TauCeti.norm_integral_ofReal_div_one_add_ofReal_mul_mul_sq_le`: the Cauchy–Schwarz
  bound.
* {forward}`TauCeti.im_mul_integral_sq_norm_ofReal_div_one_add_ofReal_mul_le`: the second-moment
  bound.
* {forward}`TauCeti.im_sub_mul_integral_ofReal_div_one_add_ofReal_mul`,
  {forward}`TauCeti.im_le_im_sub_mul_integral_ofReal_div_one_add_ofReal_mul`,
  {forward}`TauCeti.sub_mul_integral_ofReal_div_one_add_ofReal_mul_ne_zero`: the imaginary part of
  $`z - y \int t / (1 + t m) \, d\nu`, its lower bound $`\operatorname{Im} z`, and its nonvanishing
  in the upper half-plane.
-/

public section

open MeasureTheory Complex

namespace TauCeti

variable {ν : Measure ℝ} {z m m₁ m₂ : ℂ}

/-- For a finite measure {lean}`ν` and {lean}`m` off the real axis, $`t \mapsto t / (1 + t m)` is
{lean}`ν`-integrable. -/
theorem integrable_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] (hm : m.im ≠ 0) :
    Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + t * m)) ν :=
  Integrable.of_bound
    (continuous_ofReal.div (by fun_prop)
      fun t ↦ slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hm t)).aestronglyMeasurable
    _ (ae_of_all _ (Complex.norm_ofReal_div_one_add_ofReal_mul_le hm))

/-- For a finite measure {lean}`ν` and {lean}`m` off the real axis, $`t \mapsto |t / (1 + t m)|` is
in $`L^2(\nu)`. -/
theorem memLp_norm_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] (hm : m.im ≠ 0) :
    MemLp (fun t : ℝ ↦ ‖(t : ℂ) / (1 + t * m)‖) 2 ν :=
  MemLp.of_bound (integrable_ofReal_div_one_add_ofReal_mul hm).1.norm _
    (ae_of_all _ fun t ↦ by
      simpa using Complex.norm_ofReal_div_one_add_ofReal_mul_le hm t)

/-- The imaginary part of $`\int t / (1 + t m) \, d\nu` is
$`-\operatorname{Im} m \int |t / (1 + t m)|^2 \, d\nu`. -/
theorem im_integral_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] (m : ℂ) :
    (∫ t, (t : ℂ) / (1 + t * m) ∂ν).im = -m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν := by
  by_cases hf : Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + t * m)) ν
  · have h := (integral_im hf).symm
    simp only [RCLike.im_eq_complex_im, Complex.im_ofReal_div_one_add_ofReal_mul] at h
    rw [h, integral_const_mul]
  · -- Off the real axis the kernel is integrable, so here `m` is real and both sides vanish.
    have hm : m.im = 0 := not_not.1 fun hm ↦ hf (integrable_ofReal_div_one_add_ofReal_mul hm)
    rw [integral_undef hf, zero_im, hm, neg_zero, zero_mul]

/-- For {lean}`m` in the closed upper half-plane, $`\int t / (1 + t m) \, d\nu` lies in the closed
lower half-plane. -/
theorem im_integral_ofReal_div_one_add_ofReal_mul_nonpos (hm : 0 ≤ m.im) :
    (∫ t, (t : ℂ) / (1 + t * m) ∂ν).im ≤ 0 := by
  by_cases hf : Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + t * m)) ν
  · have h := (integral_im hf).symm
    simp only [RCLike.im_eq_complex_im, Complex.im_ofReal_div_one_add_ofReal_mul] at h
    rw [h]
    exact integral_nonpos fun t ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hm) (sq_nonneg _)
  · rw [integral_undef hf, zero_im]

/-- For {lean}`m` in the closed upper half-plane,
$`\operatorname{Im} m \int |t / (1 + t m)|^2 \, d\nu \ge 0`. For a finite measure this quantity is
$`-\operatorname{Im} \int t / (1 + t m) \, d\nu`. -/
theorem im_mul_integral_sq_norm_ofReal_div_one_add_ofReal_mul_nonneg (hm : 0 ≤ m.im) :
    0 ≤ m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν :=
  mul_nonneg hm (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The difference of $`\int t / (1 + t m) \, d\nu` at two points off the real axis factors through
the difference of the points:
$`\int t / (1 + t m_1) \, d\nu - \int t / (1 + t m_2) \, d\nu = -(m_1 - m_2) \int t / (1 + t m_1) \cdot t / (1 + t m_2) \, d\nu`.
-/
theorem integral_sub_integral_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν]
    (hm₁ : m₁.im ≠ 0) (hm₂ : m₂.im ≠ 0) :
    ∫ t, (t : ℂ) / (1 + t * m₁) ∂ν - ∫ t, (t : ℂ) / (1 + t * m₂) ∂ν =
      -(m₁ - m₂) * ∫ t, (t : ℂ) / (1 + t * m₁) * ((t : ℂ) / (1 + t * m₂)) ∂ν := by
  rw [← integral_sub (integrable_ofReal_div_one_add_ofReal_mul hm₁)
    (integrable_ofReal_div_one_add_ofReal_mul hm₂), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [div_sub_div _ _ (slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hm₁ t))
    (slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hm₂ t)), div_mul_div_comm,
    mul_div_assoc']
  congr 1
  ring

/-- The Cauchy–Schwarz inequality for the integrands $`t / (1 + t m_i)`:
$`\left|\int t / (1 + t m_1) \cdot t / (1 + t m_2) \, d\nu\right|^2 \le \int |t / (1 + t m_1)|^2 \, d\nu \int |t / (1 + t m_2)|^2 \, d\nu`.
-/
theorem norm_integral_ofReal_div_one_add_ofReal_mul_mul_sq_le [IsFiniteMeasure ν]
    (hm₁ : m₁.im ≠ 0) (hm₂ : m₂.im ≠ 0) :
    ‖∫ t, (t : ℂ) / (1 + t * m₁) * ((t : ℂ) / (1 + t * m₂)) ∂ν‖ ^ 2 ≤
      (∫ t, ‖(t : ℂ) / (1 + t * m₁)‖ ^ 2 ∂ν) * ∫ t, ‖(t : ℂ) / (1 + t * m₂)‖ ^ 2 ∂ν := by
  calc _ ≤ (∫ t, ‖(t : ℂ) / (1 + t * m₁)‖ * ‖(t : ℂ) / (1 + t * m₂)‖ ∂ν) ^ 2 := by
        gcongr
        exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_mul])
    _ ≤ _ := sq_integral_mul_le_integral_sq_mul_integral_sq
        (memLp_norm_ofReal_div_one_add_ofReal_mul hm₁)
        (memLp_norm_ofReal_div_one_add_ofReal_mul hm₂)

/-- If {lean}`ν` has a finite second moment and $`s |m|^2 \le \operatorname{Im} m` for some
$`s > 0`, then $`\operatorname{Im} m \int |t / (1 + t m)|^2 \, d\nu \le s^{-1} \int t^2 \, d\nu`. -/
theorem im_mul_integral_sq_norm_ofReal_div_one_add_ofReal_mul_le
    (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν) {s : ℝ} (hs : 0 < s) (hP : s * ‖m‖ ^ 2 ≤ m.im) :
    m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν ≤ (∫ t, t ^ 2 ∂ν) / s := by
  have hM : 0 ≤ ∫ t, t ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  rcases ((by positivity : 0 ≤ s * ‖m‖ ^ 2).trans hP).eq_or_lt with hm | hm
  · rw [← hm, zero_mul]
    positivity
  have hpt (t : ℝ) : m.im ^ 2 * ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ≤ ‖m‖ ^ 2 * t ^ 2 := by
    calc m.im ^ 2 * ‖(t : ℂ) / (1 + t * m)‖ ^ 2 = (|m.im| * ‖(t : ℂ) / (1 + t * m)‖) ^ 2 := by
          rw [mul_pow, sq_abs]
      _ ≤ (‖m‖ * |t|) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (Complex.abs_im_mul_norm_ofReal_div_one_add_ofReal_mul_le m t) 2
      _ = ‖m‖ ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
  have hle : m.im ^ 2 * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν ≤ ‖m‖ ^ 2 * ∫ t, t ^ 2 ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (hν.const_mul _)
      (ae_of_all _ hpt)
  rw [le_div_iff₀ hs]
  have h2 : ‖m‖ ^ 2 * (∫ t, t ^ 2 ∂ν) * s ≤ m.im * ∫ t, t ^ 2 ∂ν := by
    nlinarith [mul_le_mul_of_nonneg_right hP hM]
  nlinarith

/-- The imaginary part of $`z - y \int t / (1 + t m) \, d\nu` is
$`\operatorname{Im} z + y \operatorname{Im} m \int |t / (1 + t m)|^2 \, d\nu`. -/
theorem im_sub_mul_integral_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] (z : ℂ) (y : ℝ)
    (m : ℂ) :
    (z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν).im =
      z.im + y * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) := by
  rw [sub_im, im_ofReal_mul, im_integral_ofReal_div_one_add_ofReal_mul]
  ring

/-- For $`y \ge 0` and {lean}`m` in the closed upper half-plane, the imaginary part of
$`z - y \int t / (1 + t m) \, d\nu` is at least $`\operatorname{Im} z`. -/
theorem im_le_im_sub_mul_integral_ofReal_div_one_add_ofReal_mul {y : ℝ} (hy : 0 ≤ y)
    (hm : 0 ≤ m.im) : z.im ≤ (z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν).im := by
  rw [sub_im, im_ofReal_mul, le_sub_self_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hy (im_integral_ofReal_div_one_add_ofReal_mul_nonpos hm)

/-- For $`y \ge 0`, {lean}`z` in the upper half-plane and {lean}`m` in the closed upper half-plane,
$`z - y \int t / (1 + t m) \, d\nu \ne 0`, since its imaginary part is at least
$`\operatorname{Im} z`. -/
theorem sub_mul_integral_ofReal_div_one_add_ofReal_mul_ne_zero {y : ℝ} (hy : 0 ≤ y)
    (hz : 0 < z.im) (hm : 0 ≤ m.im) :
    z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν ≠ 0 := fun h ↦
  (hz.trans_le (im_le_im_sub_mul_integral_ofReal_div_one_add_ofReal_mul (ν := ν) hy hm)).ne'
    (by rw [h, zero_im])

end TauCeti
