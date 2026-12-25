/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option doc.verso true

/-!
# Radial integrals over discs in the plane

In a two-dimensional real inner product space with its Lebesgue measure, the integral of a radial
function $`y \mapsto V(\|y\|^2)` over the closed disc of radius $`r` about the origin is
$`\pi \int_0^{r^2} V`: polar coordinates give $`2\pi \int_0^r s V(s^2)\, ds`, and the substitution
$`\tau = s^2` turns this into $`\pi \int_0^{r^2} V`. The parametrization by $`\|y\|^2` is the one
used for radial vorticities and circular flows.
-/

public section

open MeasureTheory Metric Module Real Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- *Integration of a radial function over a disc.* In a two-dimensional real inner product space,
$`\int_{\|y\| \le r} V(\|y\|^2)\, dy = \pi \int_0^{r^2} V` for every continuous {lean}`V` and
$`r \ge 0`. -/
theorem setIntegral_closedBall_comp_norm_sq_of_finrank_eq_two (hE : finrank ℝ E = 2)
    {V : ℝ → ℝ} (hV : Continuous V) {r : ℝ} (hr : 0 ≤ r) :
    ∫ y in closedBall (0 : E) r, V (‖y‖ ^ 2) = π * ∫ τ in (0 : ℝ)..r ^ 2, V τ := by
  have : Nontrivial E := nontrivial_of_finrank_eq_succ hE
  have hind : (closedBall (0 : E) r).indicator (fun y ↦ V (‖y‖ ^ 2)) =
      fun y ↦ (Iic r).indicator (fun s ↦ V (s ^ 2)) ‖y‖ := by
    ext y
    by_cases hy : ‖y‖ ≤ r <;> simp [indicator, hy]
  -- the substitution `τ = s²`
  have hsub : ∫ s in (0 : ℝ)..r, V (s ^ 2) * (2 * s) = ∫ τ in (0 : ℝ)..r ^ 2, V τ := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := r) (f := fun s ↦ s ^ 2)
      (f' := fun s ↦ 2 * s) (g := V) (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
      (by fun_prop) hV
    simpa using h
  -- the radial integral of polar coordinates, truncated at `r`
  have hIoi : ∫ s in Ioi (0 : ℝ), s ^ (finrank ℝ E - 1) • (Iic r).indicator (fun s ↦ V (s ^ 2)) s =
      ∫ s in (0 : ℝ)..r, V (s ^ 2) * (2 * s) / 2 := by
    have hpt : (fun s : ℝ ↦ s ^ (finrank ℝ E - 1) • (Iic r).indicator (fun s ↦ V (s ^ 2)) s) =
        (Iic r).indicator fun s ↦ V (s ^ 2) * (2 * s) / 2 := by
      ext s
      by_cases hs : s ≤ r <;> simp [indicator, hs, hE]
      ring
    rw [hpt, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      intervalIntegral.integral_of_le hr]
  rw [← integral_indicator measurableSet_closedBall, hind, integral_fun_norm_addHaar,
    hIoi, intervalIntegral.integral_div, hsub, hE,
    volume_real_ball_of_finrank_eq_two hE 0 zero_le_one]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

end TauCeti
