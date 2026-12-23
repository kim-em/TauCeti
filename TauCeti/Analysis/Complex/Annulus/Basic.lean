/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.DenselyOrdered
import scripts.DocRoles

set_option doc.verso true

/-!
# Topology of the annulus

For $`0 \le r_1 < r_2`, this file describes the open annulus
{forward_lean (ns := Metric)}`ball (z₀ : ℂ) r₂ \ closedBall z₀ r₁` and the closed annulus
{forward_lean (ns := Metric)}`closedBall (z₀ : ℂ) r₂ \ ball z₀ r₁` in $`\mathbb{C}`. For the centre
$`z_0 = 0` they are described through the norm and through polar coordinates
$`(r, \theta) \mapsto r e^{i\theta}`; the closure and the frontier are computed for an arbitrary
centre.

## Main results

* {forward}`TauCeti.Complex.isPreconnected_ball_diff_closedBall`: the open annulus centred at the
  origin is connected.
* {forward}`TauCeti.Complex.closure_ball_diff_closedBall`: the closure of the open annulus is the
  closed annulus.
* {forward}`TauCeti.Complex.sphere_subset_closure_ball_diff_closedBall`: that closure contains every
  circle with radius in $`[r_1, r_2]`.

The frontier of the open annulus lies on the two boundary circles, by the metric-space lemma
{name (scope := "TauCeti.Topology.MetricSpace.Pseudo.Lemmas")}`TauCeti.frontier_ball_inter_compl_closedBall_subset`.
-/

public section

open Complex Set Metric

namespace TauCeti.Complex

/-- The open annulus {lean}`ball 0 r₂ \ closedBall 0 r₁` is the set of points with norm in
{lean}`Ioo r₁ r₂`. -/
theorem ball_diff_closedBall_eq_preimage (r₁ r₂ : ℝ) :
    ball (0 : ℂ) r₂ \ closedBall 0 r₁ = norm ⁻¹' Ioo r₁ r₂ := by
  ext z
  simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_preimage,
    mem_Ioo]
  exact and_comm

/-- The closed annulus {lean}`closedBall 0 r₂ \ ball 0 r₁` is the set of points with norm in
{lean}`Icc r₁ r₂`. -/
theorem closedBall_diff_ball_eq_preimage (r₁ r₂ : ℝ) :
    closedBall (0 : ℂ) r₂ \ ball 0 r₁ = norm ⁻¹' Icc r₁ r₂ := by
  ext z
  simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_lt, mem_preimage,
    mem_Icc]
  exact and_comm

/-- Polar coordinates $`(r, \theta) \mapsto r e^{i\theta}` map $`S \times \mathbb{R}` onto the set
of points with norm in {lean}`S`, for any set {lean}`S` of nonnegative radii. -/
theorem image_polar_prod_univ {S : Set ℝ} (hS : S ⊆ Ici 0) :
    (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (S ×ˢ univ) = norm ⁻¹' S := by
  ext z
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
    rw [mem_preimage, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hS hr)]
    exact hr
  · intro hz
    exact ⟨(‖z‖, arg z), ⟨hz, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩

/-- The open annulus is connected. -/
theorem isPreconnected_ball_diff_closedBall {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (r₂ : ℝ) :
    IsPreconnected (ball (0 : ℂ) r₂ \ closedBall 0 r₁) := by
  rw [ball_diff_closedBall_eq_preimage,
    ← image_polar_prod_univ (S := Ioo r₁ r₂) fun r hr => hr₁.trans hr.1.le]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- The closure of the open annulus centred at the origin is the closed annulus: the case
$`z_0 = 0` of {forward}`closure_ball_diff_closedBall`, by polar coordinates. -/
private theorem closure_ball_zero_diff_closedBall_zero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    closure (ball (0 : ℂ) r₂ \ closedBall 0 r₁) = closedBall 0 r₂ \ ball 0 r₁ := by
  rw [ball_diff_closedBall_eq_preimage, closedBall_diff_ball_eq_preimage]
  refine Subset.antisymm
    (closure_minimal (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage continuous_norm)) ?_
  rw [← image_polar_prod_univ (S := Icc r₁ r₂) fun r hr => hr₁.trans hr.1,
    ← image_polar_prod_univ (S := Ioo r₁ r₂) fun r hr => hr₁.trans hr.1.le]
  have hcl : closure (Ioo r₁ r₂ ×ˢ (univ : Set ℝ)) = Icc r₁ r₂ ×ˢ univ := by
    rw [closure_prod_eq, closure_Ioo h.ne, closure_univ]
  rw [← hcl]
  exact image_closure_subset_closure_image (by fun_prop)

/-- The closure of the open annulus $`r_1 < \|z - z_0\| < r_2` is the closed annulus
$`r_1 \le \|z - z_0\| \le r_2`, for $`0 \le r_1 < r_2` and any centre {lean}`z₀`. -/
theorem closure_ball_diff_closedBall {z₀ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    closure (ball z₀ r₂ \ closedBall z₀ r₁) = closedBall z₀ r₂ \ ball z₀ r₁ := by
  have hopen : ball z₀ r₂ \ closedBall z₀ r₁ =
      Homeomorph.subRight z₀ ⁻¹' (ball 0 r₂ \ closedBall 0 r₁) := by
    ext z
    rw [mem_preimage, Homeomorph.coe_subRight, mem_sdiff, mem_sdiff, mem_ball_iff_norm,
      mem_closedBall_iff_norm, mem_ball_zero_iff, mem_closedBall_zero_iff]
  have hclosed : closedBall z₀ r₂ \ ball z₀ r₁ =
      Homeomorph.subRight z₀ ⁻¹' (closedBall 0 r₂ \ ball 0 r₁) := by
    ext z
    rw [mem_preimage, Homeomorph.coe_subRight, mem_sdiff, mem_sdiff, mem_ball_iff_norm,
      mem_closedBall_iff_norm, mem_ball_zero_iff, mem_closedBall_zero_iff]
  rw [hopen, ← Homeomorph.preimage_closure, closure_ball_zero_diff_closedBall_zero hr₁ h, hclosed]

/-- For $`0 \le r_1 < r_2`, every circle about {lean}`z₀` with radius in $`[r_1, r_2]` lies in the
closure of the open annulus $`r_1 < \|z - z_0\| < r_2`. -/
theorem sphere_subset_closure_ball_diff_closedBall {z₀ : ℂ} {r r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (h : r₁ < r₂) (h₁ : r₁ ≤ r) (h₂ : r ≤ r₂) :
    sphere z₀ r ⊆ closure (ball z₀ r₂ \ closedBall z₀ r₁) := by
  intro w hw
  rw [mem_sphere_iff_norm] at hw
  rw [closure_ball_diff_closedBall hr₁ h, mem_sdiff, mem_closedBall_iff_norm, mem_ball_iff_norm,
    not_lt, hw]
  exact ⟨h₂, h₁⟩

end TauCeti.Complex
