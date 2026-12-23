/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
public import TauCeti.Analysis.Normed.Module.Ball
import scripts.DocRoles

set_option doc.verso true

/-!
# Ball normalizations for harmonic functions

Translations and dilations reduce local arguments about harmonic functions on a ball
$`\operatorname{ball}(x, r)` to arguments on the unit ball. The files
{module}`TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry` and
{module}`TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation` prove the underlying invariance of
harmonicity under translations and nonzero dilations. This file packages the corresponding
consumer forms for metric balls, using the generic set normalizations from
{module}`TauCeti.Analysis.Normed.Module.Ball`.

The main statement is
{forward (full := TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff)}`harmonicOnNhd_comp_const_add_smul_ball_iff`:
for $`0 < r`, the normalized function $`y \mapsto f (x + r \cdot y)` is harmonic near the unit ball
if and only if $`f` is harmonic near $`\operatorname{ball}(x, r)`.

## Main declarations

* {forward}`TauCeti.harmonicOnNhd_comp_add_right_ball_zero_iff`,
  {forward}`TauCeti.harmonicOnNhd_comp_add_right_closedBall_zero_iff`: translation-normalized
  harmonicity on a ball and on a closed ball.
* {forward}`TauCeti.harmonicOnNhd_comp_const_add_smul_ball_radius_iff`: ball-level affine
  normalization by $`y \mapsto x + c \cdot y` for nonzero scale $`c`.
* {forward}`TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff`: the unit-ball specialization.
* {forward}`TauCeti.harmonicOnNhd_comp_inv_smul_sub_ball_iff`: harmonicity on
  $`\operatorname{ball}(c, \rho s)` transported to {forward_lean}`Metric.ball 0 s` in another space,
  along the homothety $`w \mapsto \rho^{-1} \cdot (w - c)` followed by a linear isometry
  equivalence.
-/

public section

namespace TauCeti

open InnerProductSpace

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Harmonicity on a neighbourhood of {lean}`Metric.ball x (‖c‖ * r)` is equivalent to harmonicity
of $`y \mapsto f (x + c \cdot y)` on a neighbourhood of {lean}`Metric.ball 0 r`, for nonzero scale
{lean}`c`. -/
theorem harmonicOnNhd_comp_const_add_smul_ball_radius_iff (x : E) {c : ℝ} (hc : c ≠ 0)
    (r : ℝ) {f : E → F} :
    HarmonicOnNhd (fun y ↦ f (x + c • y)) (Metric.ball 0 r) ↔
      HarmonicOnNhd f (Metric.ball x (‖c‖ * r)) := by
  rw [← preimage_smul_vadd_ball_norm x (norm_pos_iff.2 hc) r]
  simpa only [vadd_eq_add, add_comm] using
    harmonicOnNhd_comp_const_add_smul_iff x hc (f := f) (s := Metric.ball x (‖c‖ * r))

/-- Translation-normalized harmonicity on a ball. The function $`y \mapsto f (y + x)` is harmonic
near the radius-{lean}`r` ball centered at $`0` exactly when {lean}`f` is harmonic near the
corresponding ball centered at {lean}`x`. -/
theorem harmonicOnNhd_comp_add_right_ball_zero_iff (x : E) (r : ℝ) {f : E → F} :
    HarmonicOnNhd (fun y ↦ f (y + x)) (Metric.ball 0 r) ↔
      HarmonicOnNhd f (Metric.ball x r) := by
  simpa [one_smul, add_comm] using
    harmonicOnNhd_comp_const_add_smul_ball_radius_iff (x := x) (c := 1) one_ne_zero r (f := f)

/-- Translation-normalized harmonicity on a closed ball. The function $`y \mapsto f (y + x)` is
harmonic near the radius-{lean}`r` closed ball centered at $`0` exactly when {lean}`f` is harmonic
near the corresponding closed ball centered at {lean}`x`. -/
theorem harmonicOnNhd_comp_add_right_closedBall_zero_iff (x : E) (r : ℝ) {f : E → F} :
    HarmonicOnNhd (fun y ↦ f (y + x)) (Metric.closedBall 0 r) ↔
      HarmonicOnNhd f (Metric.closedBall x r) := by
  have hpre : Metric.closedBall (0 : E) r = (fun y ↦ y + x) ⁻¹' Metric.closedBall x r := by
    ext y
    simp [Metric.mem_closedBall, dist_eq_norm]
  rw [hpre]
  exact harmonicOnNhd_comp_add_right_iff x

/-- Harmonicity on a neighbourhood of {lean}`Metric.ball x r` is equivalent to harmonicity of the
normalized function $`y \mapsto f (x + r \cdot y)` on a neighbourhood of the unit ball. -/
theorem harmonicOnNhd_comp_const_add_smul_ball_iff (x : E) {r : ℝ} (hr : 0 < r) {f : E → F} :
    HarmonicOnNhd (fun y ↦ f (x + r • y)) (Metric.ball 0 1) ↔
      HarmonicOnNhd f (Metric.ball x r) := by
  simpa [Real.norm_of_nonneg hr.le] using
    harmonicOnNhd_comp_const_add_smul_ball_radius_iff (x := x) hr.ne' 1 (f := f)

/-- Harmonicity on the ball {lean}`Metric.ball 0 s` of {lean}`E'` transports to the ball
{lean}`Metric.ball c (ρ * s)` of {lean}`E` along the homothety $`w \mapsto \rho^{-1} \cdot (w - c)`
followed by a linear isometry equivalence {lean}`e : E ≃ₗᵢ[ℝ] E'`, and back. -/
theorem harmonicOnNhd_comp_inv_smul_sub_ball_iff {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] (e : E ≃ₗᵢ[ℝ] E') (c : E) {ρ : ℝ}
    (hρ : 0 < ρ) (s : ℝ) {v : E' → F} :
    HarmonicOnNhd (fun w ↦ v (e (ρ⁻¹ • (w - c)))) (Metric.ball c (ρ * s)) ↔
      HarmonicOnNhd v (Metric.ball 0 s) := by
  have h := harmonicOnNhd_comp_const_add_smul_ball_radius_iff c hρ.ne' s
    (f := fun w ↦ v (e (ρ⁻¹ • (w - c))))
  rw [Real.norm_of_nonneg hρ.le] at h
  rw [← h, ← harmonicOnNhd_comp_linearIsometryEquiv_right_iff e,
    LinearIsometryEquiv.preimage_ball, map_zero]
  simp [Function.comp_def, smul_smul, inv_mul_cancel₀ hρ.ne']

end TauCeti
