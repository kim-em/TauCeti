/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Dixon.Def
import TauCeti.Analysis.Contour.Curve.Distance
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphy of Dixon's $`h_2` off the curve

Dixon's $`h_2` integral
{forward_lean (ns := TauCeti.Contour)}`dixonH2 f γ a b w = ∫ t in a..b, f (γ t) / (γ t - w) * deriv γ t`
is holomorphic in the point $`w`, at every $`w` off the curve. This is the Cauchy-type half of the
analyticity of Dixon's glued function.

## Main results

* {forward}`TauCeti.Contour.hasDerivAt_dixonH2` — at every point $`w` off the curve,
  {forward_lean (ns := TauCeti.Contour)}`fun w ↦ dixonH2 f γ a b w` has complex derivative
  $`\int_{a}^{b} \frac{f(\gamma(t))}{(\gamma(t) - w)^2} \cdot \operatorname{deriv}(\gamma)(t) \, dt`,
  given continuity of $`\gamma` on the interval, with no integrability hypothesis (when the
  numerator $`f(\gamma \cdot) \cdot \operatorname{deriv}(\gamma)` is not integrable, every integral
  involved is $`0`).

## Provenance

Adapted from the source's differentiability lemma for the Dixon function $`H_2` / its variant for
regular curves in the source file on Dixon differentiability of the AINTLIB LeanModularForms
development, restated for a raw $`\gamma : \mathbb{R} \to \mathbb{C}` on an oriented interval and
phrased without any integrability hypothesis: the source assumes a continuous $`f` and an integrable
$`\operatorname{deriv}(\gamma)`, and neither is needed here. See J. D. Dixon, *A brief proof of
Cauchy's integral theorem* (1971).
-/

public section

open Complex MeasureTheory Set

open scoped Real Interval

namespace TauCeti.Contour

section

variable {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ}

/-- The {lean}`w`-derivative of a single pole factor: $`w' \mapsto (z - w')^{-1} \cdot c` has
derivative $`(z - w{)^{-1}}^2 \cdot c` at {lean}`w` whenever $`z \ne w`. -/
private theorem h2_pole_hasDerivAt (c z w : ℂ) (hne : z - w ≠ 0) :
    HasDerivAt (fun w' ↦ (z - w')⁻¹ * c) ((z - w)⁻¹ ^ 2 * c) w :=
  ((((hasDerivAt_id' w).const_sub z).inv hne).congr_deriv (by rw [inv_pow]; ring)).mul_const c

/-- The pole factor $`(\gamma \cdot - w')^{-1}` is continuous on {lean}`uIcc a b` when {lean}`w'` is
off the curve. -/
private theorem h2_kernel_continuousOn (hγ_cont : ContinuousOn γ (uIcc a b)) {w' : ℂ}
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ w') : ContinuousOn (fun t ↦ (γ t - w')⁻¹) (uIcc a b) :=
  (hγ_cont.sub continuousOn_const).inv₀ fun t ht ↦ sub_ne_zero.mpr (hoff t ht)

/-- A continuous factor times the a.e. strongly measurable numerator is a.e. strongly measurable. -/
private theorem h2_factor_mul_num_aestronglyMeasurable {g : ℝ → ℂ} (hg : ContinuousOn g (uIcc a b))
    (hnum : AEStronglyMeasurable (fun t ↦ f (γ t) * deriv γ t) (volume.restrict (Ι a b))) :
    AEStronglyMeasurable (fun t ↦ g t * (f (γ t) * deriv γ t)) (volume.restrict (Ι a b)) :=
  ((hg.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).mul hnum

/-- *The derivative of {name}`dixonH2` in the point, off the curve.* If {lean}`γ` is continuous on
{lean}`uIcc a b` and avoids {lean}`w` there, then {lean}`fun w ↦ dixonH2 f γ a b w` has complex
derivative {lean}`∫ t in a..b, f (γ t) / (γ t - w) ^ 2 * deriv γ t` at {lean}`w`. Integrability is
not needed: the numerator $`f(\gamma \cdot) \cdot \operatorname{deriv}(\gamma)` is integrable
exactly when the Cauchy integrand is, and otherwise every integral involved vanishes. -/
theorem hasDerivAt_dixonH2 (hγ_cont : ContinuousOn γ (uIcc a b))
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ w) :
    HasDerivAt (dixonH2 f γ a b) (∫ t in a..b, f (γ t) / (γ t - w) ^ 2 * deriv γ t) w := by
  obtain ⟨ε, hε_pos, h_dist_lb⟩ := exists_ball_dist_curve_lower_bound hγ_cont hoff
  have avoid : ∀ w' ∈ Metric.ball w ε, ∀ t ∈ uIcc a b, γ t ≠ w' := fun w' hw' t ht ↦
    sub_ne_zero.mp (norm_pos_iff.mp (hε_pos.trans_le (h_dist_lb w' hw' t ht)))
  have h_eq : dixonH2 f γ a b = fun w' ↦ ∫ t in a..b, (γ t - w')⁻¹ * (f (γ t) * deriv γ t) := by
    funext w'
    rw [dixonH2_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have h_deriv : ∫ t in a..b, f (γ t) / (γ t - w) ^ 2 * deriv γ t =
      ∫ t in a..b, (γ t - w)⁻¹ ^ 2 * (f (γ t) * deriv γ t) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [div_eq_mul_inv, ← inv_pow]; ring
  -- Without an integrable numerator every integral in sight is `0`.
  by_cases h_num_int : IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b
  swap
  · have h0 : ∫ t in a..b, f (γ t) / (γ t - w) ^ 2 * deriv γ t = 0 :=
      intervalIntegral.integral_undef fun hint ↦ h_num_int
        (intervalIntegrable_mul_deriv_of_pow_sub_mul_eq (n := 2) (w := w) hγ_cont hint
          fun t ht ↦ by
            have hne : γ t - w ≠ 0 := sub_ne_zero.mpr (hoff t (uIoc_subset_uIcc ht))
            field_simp)
    rw [h0]
    refine (hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds w hε_pos] with w' hw'
    rw [h_eq]
    exact intervalIntegral.integral_undef fun hint ↦ h_num_int
      (intervalIntegrable_mul_deriv_of_pow_sub_mul_eq (n := 1) (w := w') hγ_cont hint
        fun t ht ↦ by
          have hne : γ t - w' ≠ 0 := sub_ne_zero.mpr (avoid w' hw' t (uIoc_subset_uIcc ht))
          field_simp)
  have hnum := (intervalIntegrable_iff.mp h_num_int).aestronglyMeasurable
  rw [h_eq, h_deriv]
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := fun w' t ↦ (γ t - w')⁻¹ * (f (γ t) * deriv γ t))
    (F' := fun w' t ↦ (γ t - w')⁻¹ ^ 2 * (f (γ t) * deriv γ t))
    (bound := fun t ↦ ε⁻¹ ^ 2 * ‖f (γ t) * deriv γ t‖)
    (Metric.ball_mem_nhds w hε_pos) ?_
    (h_num_int.continuousOn_mul (h2_kernel_continuousOn hγ_cont hoff))
    (h2_factor_mul_num_aestronglyMeasurable ((h2_kernel_continuousOn hγ_cont hoff).pow 2) hnum)
    (Filter.Eventually.of_forall fun t ht w' hw' ↦ by
      rw [norm_mul, norm_pow, norm_inv]
      gcongr
      exact h_dist_lb w' hw' t (uIoc_subset_uIcc ht))
    (h_num_int.norm.const_mul (ε⁻¹ ^ 2))
    (Filter.Eventually.of_forall fun t ht w' hw' ↦ h2_pole_hasDerivAt (f (γ t) * deriv γ t) (γ t)
      w' (sub_ne_zero.mpr (avoid w' hw' t (uIoc_subset_uIcc ht))))).2
  filter_upwards [Metric.ball_mem_nhds w hε_pos] with w' hw'
  exact h2_factor_mul_num_aestronglyMeasurable (h2_kernel_continuousOn hγ_cont (avoid w' hw')) hnum

end

end TauCeti.Contour
