/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.UniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform equicontinuity of sine plane waves

On a real inner product space $`E`, the sine plane wave $`x \mapsto \sin \langle \xi, x \rangle` of
frequency $`\xi \in E` is $`\|\xi\|`-Lipschitz ({forward}`TauCeti.lipschitzWith_sin_inner`), since
$`\sin` is $`1`-Lipschitz and the inner product with $`\xi` has norm $`\|\xi\|`. Consequently a
family of plane waves $`\sin \langle \xi_k, \cdot \rangle` is uniformly equicontinuous exactly when
its frequencies are bounded ({forward}`TauCeti.uniformEquicontinuous_sin_inner_iff`). The converse
direction is quantitative: if all the waves move by less than $`1` over distances less than
$`\delta`, then $`\|\xi_k\| \le \pi / (2 \delta)`, because the wave of frequency $`\xi` rises from
$`0` at the origin to $`1` at distance $`\pi / (2 \|\xi\|)` along $`\xi`.

All the waves are bounded by $`1`, so the frequencies are the only obstruction to equicontinuity.
For instance, on $`\mathbb{R}` the waves $`\sin (x / i)`, $`i \ge 1`, are all $`1`-Lipschitz and
form a uniformly equicontinuous family with modulus $`\omega(r) = r`, while the waves $`\sin(i(x))`
do not. These are the standard test families for statements that need a common modulus of
continuity, such as the uniform attainment of initial data by a parabolic flow.

## Main declarations

* {forward}`TauCeti.sin_inner_smul_pi_div_two_div_norm_sq`: for $`\xi \ne 0`, the plane wave of
  frequency $`\xi` equals $`1` at the point $`(\pi / 2 / \|\xi\|^2) \cdot \xi`.
* {forward}`TauCeti.lipschitzWith_sin_inner`: the plane wave of frequency $`\xi` is
  $`\|\xi\|`-Lipschitz.
* {forward}`TauCeti.uniformEquicontinuous_sin_inner_iff`: a family of plane waves is uniformly
  equicontinuous if and only if its frequencies are bounded.
-/

public section

open Set Real
open scoped RealInnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sine plane wave $`x \mapsto \sin \langle \xi, x \rangle` is $`\|\xi\|`-Lipschitz. -/
theorem lipschitzWith_sin_inner (ξ : E) : LipschitzWith ‖ξ‖₊ fun x ↦ sin ⟪ξ, x⟫ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, coe_nnNorm]
  calc |sin ⟪ξ, x⟫ - sin ⟪ξ, y⟫| ≤ |⟪ξ, x⟫ - ⟪ξ, y⟫| := abs_sin_sub_sin_le _ _
    _ = |⟪ξ, x - y⟫| := by rw [inner_sub_right]
    _ ≤ ‖ξ‖ * ‖x - y‖ := abs_real_inner_le_norm ξ (x - y)

/-- For $`\xi \ne 0`, the sine plane wave {lean}`(sin ⟪ξ, ·⟫ : E → ℝ)` equals $`1` at the point
$`(\pi / 2 / \|\xi\|^2) \cdot \xi`, at distance $`\pi / (2 \|\xi\|)` from the origin along
{lean}`ξ`. -/
theorem sin_inner_smul_pi_div_two_div_norm_sq {ξ : E} (hξ : ξ ≠ 0) :
    sin ⟪ξ, (π / 2 / ‖ξ‖ ^ 2) • ξ⟫ = 1 := by
  rw [inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)), sin_pi_div_two]

/-- If every plane wave $`\sin \langle \xi_k, \cdot \rangle` moves by less than $`1` between any two
points at distance less than {lean}`δ`, then every frequency satisfies
$`\|\xi_k\| \le \pi / (2 \delta)`. -/
private theorem norm_le_pi_div_of_forall_dist_sin_inner_lt_one {ξ : E} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x y : E, dist x y < δ → dist (sin ⟪ξ, x⟫) (sin ⟪ξ, y⟫) < 1) :
    ‖ξ‖ ≤ π / (2 * δ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [norm_zero]
    positivity
  -- Along `ξ`, the wave rises from `sin 0 = 0` to `1` at the point `y` at distance
  -- `π / (2 ‖ξ‖)` from the origin.
  set y : E := (π / 2 / ‖ξ‖ ^ 2) • ξ
  have hy : sin ⟪ξ, y⟫ = 1 := sin_inner_smul_pi_div_two_div_norm_sq hξ
  have hdist : dist (0 : E) y = π / (2 * ‖ξ‖) := by
    rw [dist_comm, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hδy : δ ≤ π / (2 * ‖ξ‖) := by
    by_contra! hlt
    have := h 0 y (hdist ▸ hlt)
    rw [inner_zero_right, sin_zero, hy, dist_zero_left, norm_one] at this
    exact lt_irrefl _ this
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hδy
  linarith

/-- *A family of plane waves is uniformly equicontinuous exactly when its frequencies are bounded.*
For a family of frequencies $`\xi_k \in E`, the sine plane waves
$`x \mapsto \sin \langle \xi_k, x \rangle` form a uniformly equicontinuous family if and only if the
norms $`\|\xi_k\|` are bounded above. -/
theorem uniformEquicontinuous_sin_inner_iff {κ : Type*} {ξ : κ → E} :
    UniformEquicontinuous (fun k x ↦ sin ⟪ξ k, x⟫) ↔ BddAbove (range fun k ↦ ‖ξ k‖) := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hδ1⟩ := Metric.uniformEquicontinuous_iff.1 h 1 one_pos
    exact ⟨π / (2 * δ), forall_mem_range.2 fun k ↦
      norm_le_pi_div_of_forall_dist_sin_inner_lt_one hδ fun x y hxy ↦ hδ1 x y hxy k⟩
  · rintro ⟨R, hR⟩
    refine LipschitzWith.uniformEquicontinuous _ R.toNNReal fun k ↦
      (lipschitzWith_sin_inner (ξ k)).weaken ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact (hR (mem_range_self k)).trans (le_max_left _ _)

end TauCeti
