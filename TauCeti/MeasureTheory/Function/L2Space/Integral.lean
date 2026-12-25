/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^2` pairings and $`L^2` membership

The $`L^2` inner product of real functions $`f` and $`d` is $`\int f g` for any $`g` equal to $`d`
almost everywhere ({forward}`MeasureTheory.L2.inner_eq_integral_mul`). A real function bounded in
$`L^1 \cap L^{\infty}` is in $`L^2`, with $`\|f\|_2 \le \sqrt{M A}` when $`\int |f| \le A` and
$`|f| \le M` almost everywhere ({forward}`TauCeti.memLp_two_of_bounds`). A bounded function on a set
of finite measure, extended by zero, is in $`L^2` ({forward}`TauCeti.memLp_two_indicator`). For
functions with values in a real or complex inner product space, the integral of the pointwise inner
product is recovered from integrals of squared norms by polarization
({forward}`MeasureTheory.MemLp.integral_inner_eq_sum_integral_norm_sq_div_four`).
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The $`L^2` pairing with an element equal almost everywhere to {lean}`g` is $`\int f g`. -/
theorem MeasureTheory.L2.inner_eq_integral_mul {f d : Lp ℝ 2 μ} {g : α → ℝ}
    (hd : (d : α → ℝ) =ᵐ[μ] g) : ⟪f, d⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (hd.mono fun x hx ↦ ?_)
  simp [hx, mul_comm]

namespace TauCeti

/-- A real function bounded in $`L^1 \cap L^{\infty}` is in $`L^2`, with $`\|f\|_2 \le \sqrt{M A}`.
-/
theorem memLp_two_of_bounds {f : α → ℝ} {A M : ℝ} (hM0 : 0 ≤ M) (hf : Integrable f μ)
    (hA : ∫ y, ‖f y‖ ∂μ ≤ A) (hM : ∀ᵐ y ∂μ, ‖f y‖ ≤ M) :
    ∃ hm : MemLp f 2 μ, ‖hm.toLp f‖ ≤ √(M * A) := by
  have hle : ∀ᵐ y ∂μ, ‖f y * f y‖ ≤ M * ‖f y‖ := hM.mono fun y hy ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hsq : Integrable (fun y ↦ f y * f y) μ :=
    (hf.norm.const_mul M).mono' (hf.aestronglyMeasurable.mul hf.aestronglyMeasurable) hle
  have hm : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 (by simpa [sq] using hsq)
  refine ⟨hm, (le_abs_self _).trans (Real.abs_le_sqrt ?_)⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul hm.coeFn_toLp]
  calc ∫ x, hm.toLp f x * f x ∂μ = ∫ x, f x * f x ∂μ :=
        integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
    _ ≤ ∫ x, M * ‖f x‖ ∂μ := integral_mono_ae hsq (hf.norm.const_mul M)
        (hle.mono fun y hy ↦ (Real.le_norm_self _).trans hy)
    _ ≤ M * A := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hA hM0

/-- A bounded function on a set of finite measure, extended by zero, is in $`L^2`. -/
theorem memLp_two_indicator {g : α → ℝ} {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ∞)
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ y ∈ s, ‖g y‖ ≤ C) :
    MemLp (s.indicator g) 2 μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  exact (memLp_indicator_iff_restrict hs.nullMeasurableSet).2
    (MemLp.of_bound hg.restrict C (ae_restrict_of_forall_mem hs hC))

end TauCeti

open RCLike in
/-- *Polarization for integrals of inner products*: for $`f, g \in L^2`, the integral of the
pointwise inner product is the combination of the integrals of $`\|f \pm g\|^2` and
$`\|f \pm I \cdot g\|^2` given by the polarization identity. Over $`\mathbb{R}` the terms with
{name}`I` vanish. -/
theorem MeasureTheory.MemLp.integral_inner_eq_sum_integral_norm_sq_div_four {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f g : α → E} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ∫ x, ⟪f x, g x⟫_𝕜 ∂μ =
      (((∫ x, ‖f x + g x‖ ^ 2 ∂μ : ℝ) : 𝕜) - (∫ x, ‖f x - g x‖ ^ 2 ∂μ : ℝ) +
        ((∫ x, ‖f x - (I : 𝕜) • g x‖ ^ 2 ∂μ : ℝ) -
          (∫ x, ‖f x + (I : 𝕜) • g x‖ ^ 2 ∂μ : ℝ)) * I) / 4 := by
  have hI := hg.const_smul (I : 𝕜)
  have h₁ := (hf.add hg).norm.integrable_sq.ofReal (𝕜 := 𝕜)
  have h₂ := (hf.sub hg).norm.integrable_sq.ofReal (𝕜 := 𝕜)
  have h₃ := (hf.sub hI).norm.integrable_sq.ofReal (𝕜 := 𝕜)
  have h₄ := (hf.add hI).norm.integrable_sq.ofReal (𝕜 := 𝕜)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at h₁ h₂ h₃ h₄
  simp only [inner_eq_sum_norm_sq_div_four (𝕜 := 𝕜), ← ofReal_pow]
  rw [integral_div, integral_add (by exact h₁.sub h₂) (by exact (h₃.sub h₄).mul_const _),
    integral_sub h₁ h₂, integral_mul_const, integral_sub h₃ h₄]
  simp only [integral_ofReal]
