/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Topology.MetricSpace.Thickening
import scripts.DocRoles

set_option doc.verso true

/-!
# Circle averages over the polar angles and their local radial continuity

{forward}`TauCeti.circleAverage_eq_integral_neg_pi_pi` writes {name}`Real.circleAverage` $`f`, $`c`,
$`R` as the normalized integral over the angles $`[-\pi, \pi]`, the angular range of the
polar-coordinate formulas such as
{name (scope := "TauCeti.MeasureTheory.Integral.PolarCoord")}`TauCeti.integral_annulus_eq_integral_circleMap`,
rather than over $`[0, 2\pi]` as in its definition.

Mathlib's {name (full := Real.Continuous.circleAverage)}`Continuous.circleAverage` and
{name (full := Real.ContinuousOn.circleAverage)}`ContinuousOn.circleAverage` establish continuity of
{name}`Real.circleAverage` $`f`, $`c` globally when $`f` is continuous on $`\mathbb{C}`, or on a set
of nonnegative radii over whose concentric circles $`f` is continuous. When $`f` has interior
singularities inside $`\operatorname{ball}(c, |R|)`, global continuity fails, yet if $`f` is
continuous on any neighbourhood of $`\operatorname{sphere}(c, |R|)`, thickening
$`\operatorname{sphere}(c, |R|)` into an open annulus and using radius-sign invariance
({name}`Real.circleAverage_abs_radius`) gives continuity of {name}`Real.circleAverage` $`f`, $`c` at
$`R` (including at $`R = 0` and at negative radii).

{forward}`CircleIntegrable.ofReal` casts circle-integrable real data to an {name}`RCLike` field, the
step that feeds real boundary data into complex-valued circle integrals such as the Herglotz–Riesz
integral.
-/

public section

open Metric Real Set Topology

namespace TauCeti

/-- The circle average is the normalized integral over the angles $`[-\pi, \pi]`, the angular range
of the polar-coordinate formulas, instead of the period $`[0, 2\pi]` of its definition. -/
theorem circleAverage_eq_integral_neg_pi_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E} {c : ℂ} {R : ℝ} :
    circleAverage f c R = (2 * π)⁻¹ • ∫ θ in -π..π, f (circleMap c R θ) := by
  rw [circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap c R θ)), zero_add, two_mul,
    add_neg_cancel_right]

end TauCeti

/-- Circle-integrable real data remain circle-integrable after casting to an {name}`RCLike` field.
-/
theorem CircleIntegrable.ofReal {𝕜 : Type*} [RCLike 𝕜] {f : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) : CircleIntegrable (fun z ↦ (f z : 𝕜)) c R := by
  simp only [CircleIntegrable, intervalIntegrable_iff] at hf ⊢
  exact hf.ofReal

/-- If $`f : \mathbb{C} \to E` is continuous on a set {lean}`s` that is a neighbourhood of
{lean}`sphere c |R|`, then {lean}`Real.circleAverage f c` is continuous at {lean}`R` (including when
{lean}`f` has singularities inside {lean}`ball c |R|` or when $`R \le 0`). -/
theorem ContinuousOn.continuousAt_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E} {s : Set ℂ} {c : ℂ} {R : ℝ} (hf : ContinuousOn f s)
    (hs : s ∈ 𝓝ˢ (sphere c |R|)) : ContinuousAt (Real.circleAverage f c) R := by
  obtain ⟨δ, hδ, hsub⟩ := (Metric.mem_nhdsSet_iff (isCompact_sphere c |R|)).mp hs
  set I : Set ℝ := {r : ℝ | 0 ≤ r ∧ dist r |R| < δ}
  have hann : {z : ℂ | ‖z - c‖ ∈ I} ⊆ s := by
    intro z hz
    simp only [I, mem_ofPred_eq, norm_nonneg, true_and] at hz
    refine hsub (mem_thickening_iff.mpr ?_)
    rcases eq_or_ne (z - c) 0 with hzc | hzc
    · refine ⟨c + R, by simp, ?_⟩
      rw [sub_eq_zero.mp hzc]
      simpa [hzc, Real.dist_eq] using hz
    · refine ⟨c + (|R| / ‖z - c‖ : ℝ) • (z - c), ?_, ?_⟩
      · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg (abs_nonneg R) (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hzc)]
      · have hdiff : z - (c + (|R| / ‖z - c‖ : ℝ) • (z - c)) =
            ((‖z - c‖ - |R|) / ‖z - c‖ : ℝ) • (z - c) := by
          rw [sub_add_eq_sub_sub, sub_div, div_self (norm_ne_zero_iff.mpr hzc), sub_smul, one_smul]
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (norm_pos_iff.mpr hzc), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hzc),
          ← Real.dist_eq]
        exact hz
  have hcont_I : ContinuousOn (Real.circleAverage f c) I :=
    ContinuousOn.circleAverage (hf.mono hann) fun _ hr ↦ hr.1
  set U : Set ℝ := {r : ℝ | dist |r| |R| < δ}
  have hU_open : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hcont_U : ContinuousOn (Real.circleAverage f c) U :=
    (hcont_I.comp continuous_abs.continuousOn fun r hr ↦ ⟨abs_nonneg r, hr⟩).congr
      fun r _ ↦ by simp
  exact hcont_U.continuousAt (hU_open.mem_nhds (by simp [U, hδ]))

-- `z ↦ z⁻¹` has an interior pole at `0`, yet `circleAverage (·⁻¹) 0` is continuous at `R = 1`.
example : ContinuousAt (Real.circleAverage (fun z : ℂ ↦ z⁻¹) 0) 1 := by
  have hs : ({0}ᶜ : Set ℂ) ∈ 𝓝ˢ (sphere (0 : ℂ) |1|) :=
    isOpen_compl_singleton.mem_nhdsSet.mpr fun z hz ↦ by
      rw [mem_compl_singleton_iff]
      rintro rfl
      simp at hz
  exact continuousOn_inv₀.continuousAt_circleAverage hs
