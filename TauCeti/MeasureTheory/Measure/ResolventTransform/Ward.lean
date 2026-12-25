/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import scripts.DocRoles

set_option doc.verso true

/-!
# The Ward identity for the resolvent transform

For a finite measure $`\mu` on $`\mathbb{R}` with resolvent transform
$`m_\mu(z) = \int (x - z)^{-1} \, d\mu(x)`, the imaginary part of the kernel is
$`\operatorname{Im} (x - z)^{-1} = \operatorname{Im} z \, |x - z|^{-2}`, so

$`\operatorname{Im} m_\mu(z) = \operatorname{Im} z \int |x - z|^{-2} \, d\mu(x)`.

This is the Ward identity of random matrix theory, written for a spectral measure; its matrix form
is
{name (scope := "TauCeti.Analysis.Matrix.Resolvent.Basic")}`Matrix.IsHermitian.sum_norm_inv_sub_smul_one_apply_sq`.
Together with the Cauchy–Schwarz inequality for the kernels at two points, it controls differences
$`m_\mu(z) - m_\mu(w) = (z - w) \int (x - z)^{-1} (x - w)^{-1} \, d\mu(x)` by the imaginary parts of
the transform. This is how the uniqueness of solutions of self-consistent equations such as the
Pastur equation is proved. The Cauchy–Schwarz inequality against the constant $`1` gives
$`\operatorname{Im} z \, |m_\mu(z)|^2 \le \mu(\mathbb{R}) \operatorname{Im} m_\mu(z)` in the closed
upper half-plane.

## Main results

* {forward}`MeasureTheory.im_resolventTransform_eq_mul_integral_sq_norm_resolvent`: the Ward
  identity.
* {forward}`MeasureTheory.norm_integral_resolvent_mul_resolvent_sq_le`: the Cauchy–Schwarz
  inequality
  $`\left|\int (x - z)^{-1} (x - w)^{-1} \, d\mu\right|^2 \le \int |x - z|^{-2} \, d\mu \int |x - w|^{-2} \, d\mu`.
* {forward}`MeasureTheory.mul_sq_norm_resolventTransform_le_mul_im`:
  $`\operatorname{Im} z \, |m_\mu(z)|^2 \le \mu(\mathbb{R}) \operatorname{Im} m_\mu(z)` for
  $`\operatorname{Im} z \ge 0`.

## References

* L. Erdős, H.-T. Yau, _A Dynamical Approach to Random Matrix Theory_, Courant Lecture Notes
  in Mathematics 28, AMS, 2017, for the Ward identity.
-/

public section

noncomputable section

open MeasureTheory Complex

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {z w : ℂ}

variable (μ z) in
/-- *The Ward identity*: for a finite measure {lean}`μ` on $`\mathbb{R}`,
$`\operatorname{Im} m_\mu(z) = \operatorname{Im} z \int |x - z|^{-2} \, d\mu(x)`. -/
theorem im_resolventTransform_eq_mul_integral_sq_norm_resolvent :
    (resolventTransform μ z).im = z.im * ∫ x, ‖resolvent z x‖ ^ 2 ∂μ := by
  rw [im_resolventTransform, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [← Complex.im_resolvent_real_eq_mul_sq_norm, Complex.im_resolvent_real]

/-- The Cauchy–Schwarz inequality for the resolvent kernels at two points off the real axis:
$`\left|\int (x - z)^{-1} (x - w)^{-1} \, d\mu\right|^2 \le \int |x - z|^{-2} \, d\mu \int |x - w|^{-2} \, d\mu`.
-/
theorem norm_integral_resolvent_mul_resolvent_sq_le (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    ‖∫ x, resolvent z x * resolvent w x ∂μ‖ ^ 2 ≤
      (∫ x, ‖resolvent z x‖ ^ 2 ∂μ) * ∫ x, ‖resolvent w x‖ ^ 2 ∂μ := by
  calc _ ≤ (∫ x, ‖resolvent z x‖ * ‖resolvent w x‖ ∂μ) ^ 2 := by
        gcongr
        exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_mul])
    _ ≤ _ := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        ((memLp_resolvent_real μ hz 2).norm) ((memLp_resolvent_real μ hw 2).norm)

/-- The Cauchy–Schwarz inequality against the constant $`1`:
$`|m_\mu(z)|^2 \le \mu(\mathbb{R}) \int |x - z|^{-2} \, d\mu(x)` off the real axis. -/
theorem sq_norm_resolventTransform_le_mul_integral_sq_norm_resolvent (hz : z.im ≠ 0) :
    ‖resolventTransform μ z‖ ^ 2 ≤ μ.real Set.univ * ∫ x, ‖resolvent z x‖ ^ 2 ∂μ := by
  calc _ ≤ (∫ x, (1 : ℝ) * ‖resolvent z x‖ ∂μ) ^ 2 := by
        gcongr
        rw [resolventTransform_apply]
        simpa only [one_mul] using norm_integral_le_integral_norm (resolvent (R := ℝ) z) (μ := μ)
    _ ≤ (∫ _, (1 : ℝ) ^ 2 ∂μ) * ∫ x, ‖resolvent z x‖ ^ 2 ∂μ :=
        TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const 1)
          (memLp_resolvent_real μ hz 2).norm
    _ = _ := by simp

/-- In the closed upper half-plane, the resolvent transform of a finite measure satisfies
$`\operatorname{Im} z \, |m_\mu(z)|^2 \le \mu(\mathbb{R}) \operatorname{Im} m_\mu(z)`. -/
theorem mul_sq_norm_resolventTransform_le_mul_im (hz : 0 ≤ z.im) :
    z.im * ‖resolventTransform μ z‖ ^ 2 ≤ μ.real Set.univ * (resolventTransform μ z).im := by
  rw [im_resolventTransform_eq_mul_integral_sq_norm_resolvent]
  rcases hz.eq_or_lt with hz | hz
  · simp [← hz]
  calc _ ≤ z.im * (μ.real Set.univ * ∫ x, ‖resolvent z x‖ ^ 2 ∂μ) := by
        gcongr
        exact sq_norm_resolventTransform_le_mul_integral_sq_norm_resolvent hz.ne'
    _ = _ := by ring

end MeasureTheory
