/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Images of circles under differentiable maps

The loop $`\theta \mapsto u(z_0 + \rho e^{i\theta})` traced by a map $`u : \mathbb{C} \to E` along
the circle of radius $`\rho` about $`z_0` has speed at most $`\rho \|du\|`. Since any two points of
the circle are joined by an arc of angle at most $`\pi`, the image of the circle has diameter at
most $`\pi \rho` times a bound on $`\|du\|` along it. Consequently, if $`|z - z_0| \|du(z)\| \to 0`
as $`z \to z_0`, the images of the circles about $`z_0` shrink to points as their radius tends to
$`0`.

The same holds for the upper half of a circle about a point $`z_0` of the real axis: its points
are joined by arcs of angle at most $`\pi` inside the half-circle, along which only derivatives
within the closed upper half-plane are needed.

If $`u` is only differentiable within a set containing the circle near a given angle, for instance
a closed disc whose boundary is the circle, the velocity of the loop at that angle is still given
by the derivative of $`u` within that set.

## Main results

* {forward}`TauCeti.deriv_comp_circleMap_eq_fderivWithin`: the velocity of the loop
  $`\theta \mapsto u(z_0 + \rho e^{i\theta})` is the derivative of $`u` within any set containing
  the nearby arc of the circle, applied to the tangent vector $`i \rho e^{i\theta}`.
* {forward}`TauCeti.continuous_deriv_comp_circleMap`: for $`u` of class $`C^1` on an open set
  containing the circle, the velocity of the loop $`\theta \mapsto u(z_0 + \rho e^{i\theta})` is
  continuous.
* {forward}`TauCeti.norm_sub_le_of_norm_fderiv_le_circle`: if $`\|du\| \le L` along the arc of the
  circle of radius $`\rho` about $`z_0` between the angles $`\theta_1` and $`\theta_2`, then the
  images of its endpoints are at distance at most $`L \rho |\theta_2 - \theta_1|`.
* {forward}`TauCeti.diam_image_sphere_le_of_norm_fderiv_le`: if $`\|du\| \le M` on the circle of
  radius $`\rho` about $`z_0`, then the image of that circle has diameter at most $`\pi \rho M`.
* {forward}`TauCeti.tendsto_diam_image_sphere_nhdsGT_zero_of_tendsto`: if $`u` is differentiable
  near $`z_0` (except possibly at $`z_0`) and $`|z - z_0| \|du(z)\| \to 0` as $`z \to z_0`, then the
  diameter of the image of the circle of radius $`\rho` about $`z_0` tends to $`0` as $`\rho \to 0`.
* {forward}`TauCeti.tendsto_diam_image_sphere_comp_equivRealProdCLM_nhdsGT_zero`: the same for a map
  on $`\mathbb{R} \times \mathbb{R}`, read in the complex coordinate
  {name}`Complex.equivRealProdCLM`.
* {forward}`TauCeti.norm_sub_le_of_norm_fderiv_le_annulus`: if $`\|du\| \le L` on the closed annulus
  $`r_1 \le |z - z_0| \le r_2`, then any two of its points have images at distance at most
  $`L (\pi r_2 + (r_2 - r_1))`, joining them by an arc of a circle and a segment of a ray.
* {forward}`TauCeti.diam_image_inter_sphere_le_of_norm_fderivWithin_le` and
  {forward}`TauCeti.tendsto_diam_image_inter_sphere_nhdsGT_zero_of_tendsto`: the same for the upper
  half of the circle about a point $`z_0` of the real axis, for maps differentiable only within the
  closed upper half-plane. These are the half-circles about a boundary puncture of a half-disc.
-/

public section

namespace TauCeti

open Complex Metric Set Filter Topology
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℂ → E} {z₀ : ℂ}

/-- If $`u : \mathbb{C} \to E` is differentiable within a set {lean}`s` containing the arc of the
circle of radius {lean}`ρ` about {lean}`z₀` near the angle {lean}`θ`, then the velocity at {lean}`θ`
of the loop $`\theta \mapsto u(z_0 + \rho e^{i\theta})` is the derivative of {lean}`u` within
{lean}`s` applied to the tangent vector $`i \rho e^{i\theta}` of the circle. -/
theorem deriv_comp_circleMap_eq_fderivWithin {s : Set ℂ} {ρ θ : ℝ}
    (hs : ∀ᶠ t in 𝓝 θ, circleMap z₀ ρ t ∈ s)
    (hu : DifferentiableWithinAt ℝ u s (circleMap z₀ ρ θ)) :
    deriv (fun θ ↦ u (circleMap z₀ ρ θ)) θ =
      fderivWithin ℝ u s (circleMap z₀ ρ θ) (circleMap 0 ρ θ * I) :=
  (hu.hasFDerivWithinAt.comp_hasDerivAt θ (hasDerivAt_circleMap z₀ ρ θ) hs).deriv

/-- If $`u : \mathbb{C} \to E` is of class $`C^1` on an open set {lean}`s` containing the circle of
radius $`|\rho|` about {lean}`z₀`, then the velocity {lean}`fun θ ↦ deriv (u ∘ circleMap z₀ ρ) θ` of
the loop traced by {lean}`u` is continuous. -/
theorem continuous_deriv_comp_circleMap {s : Set ℂ} {ρ : ℝ} (hs : IsOpen s)
    (hsub : sphere z₀ |ρ| ⊆ s) (hu : ContDiffOn ℝ 1 u s) :
    Continuous fun θ ↦ deriv (fun t ↦ u (circleMap z₀ ρ t)) θ := by
  have hmem (θ : ℝ) : circleMap z₀ ρ θ ∈ s := hsub (circleMap_mem_sphere' z₀ ρ θ)
  have heq : (fun θ ↦ deriv (fun t ↦ u (circleMap z₀ ρ t)) θ) =
      fun θ ↦ fderiv ℝ u (circleMap z₀ ρ θ) (circleMap 0 ρ θ * I) := funext fun θ ↦
    (((hu.differentiableOn one_ne_zero _ (hmem θ)).differentiableAt
      (hs.mem_nhds (hmem θ))).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap z₀ ρ θ)).deriv
  rw [heq]
  exact ((hu.continuousOn_fderiv_of_isOpen hs le_rfl).comp_continuous
    (continuous_circleMap z₀ ρ) hmem).clm_apply (by fun_prop)

/-- If $`u : \mathbb{C} \to E` is differentiable with $`\|du\| \le L` along the arc of the circle of
radius $`\rho \ge 0` about {lean}`z₀` between the angles {lean}`θ₁` and {lean}`θ₂`, then the images
of the endpoints of the arc are at distance at most $`L \rho |\theta_2 - \theta_1|`. -/
theorem norm_sub_le_of_norm_fderiv_le_circle {ρ L θ₁ θ₂ : ℝ} (hρ : 0 ≤ ρ)
    (hu : ∀ θ ∈ uIcc θ₁ θ₂, DifferentiableAt ℝ u (circleMap z₀ ρ θ))
    (hL : ∀ θ ∈ uIcc θ₁ θ₂, ‖fderiv ℝ u (circleMap z₀ ρ θ)‖ ≤ L) :
    ‖u (circleMap z₀ ρ θ₂) - u (circleMap z₀ ρ θ₁)‖ ≤ L * ρ * |θ₂ - θ₁| := by
  refine (convex_uIcc θ₁ θ₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun θ ↦ u (circleMap z₀ ρ θ))
    (fun θ hθ ↦ ((hu θ hθ).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_circleMap z₀ ρ θ)).hasDerivWithinAt) (fun θ hθ ↦ ?_) left_mem_uIcc
    right_mem_uIcc |>.trans_eq (by rw [Real.norm_eq_abs])
  calc _ ≤ ‖fderiv ℝ u (circleMap z₀ ρ θ)‖ * ‖circleMap 0 ρ θ * I‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ L * ρ := by
      rw [norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_nonneg hρ]
      gcongr
      exact hL θ hθ

/-- Along a convex set {lean}`T` of angles, on which the arc {lean}`fun θ ↦ circleMap z₀ ρ θ` stays
in {lean}`s` and $`u : \mathbb{C} \to E` is differentiable within {lean}`s` with $`\|du\| \le M`,
the points of the arc at angles at most $`\pi` apart have images at distance at most $`\pi \rho M`.
-/
private theorem norm_sub_circleMap_le_pi_mul {s : Set ℂ} {T : Set ℝ} {ρ M θ φ : ℝ}
    (hT : Convex ℝ T) (hρ : 0 ≤ ρ) (hTs : MapsTo (circleMap z₀ ρ) T s)
    (hu : ∀ ψ ∈ T, DifferentiableWithinAt ℝ u s (circleMap z₀ ρ ψ))
    (hM : ∀ ψ ∈ T, ‖fderivWithin ℝ u s (circleMap z₀ ρ ψ)‖ ≤ M)
    (hθ : θ ∈ T) (hφ : φ ∈ T) (hθφ : ‖φ - θ‖ ≤ π) :
    ‖u (circleMap z₀ ρ φ) - u (circleMap z₀ ρ θ)‖ ≤ π * ρ * M := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM θ hθ)
  -- On `T` the arc `θ ↦ u (circleMap z₀ ρ θ)` has speed at most `ρ M`.
  calc ‖u (circleMap z₀ ρ φ) - u (circleMap z₀ ρ θ)‖ ≤ ρ * M * ‖φ - θ‖ := by
        refine hT.norm_image_sub_le_of_norm_hasDerivWithin_le (f := u ∘ circleMap z₀ ρ)
          (fun x hx ↦ (hu x hx).hasFDerivWithinAt.comp_hasDerivWithinAt x
            (hasDerivAt_circleMap z₀ ρ x).hasDerivWithinAt hTs) (fun x hx ↦ ?_) hθ hφ
        refine ((fderivWithin ℝ u s _).le_opNorm _).trans ?_
        simpa [norm_circleMap_zero, abs_of_nonneg hρ, mul_comm] using
          mul_le_mul_of_nonneg_left (hM x hx) hρ
    _ ≤ ρ * M * π := mul_le_mul_of_nonneg_left hθφ (mul_nonneg hρ hM₀)
    _ = π * ρ * M := by ring

/-- Let $`s \cap \operatorname{sphere}(z_0, \rho)` be pieces of circles about {lean}`z₀` whose
images have diameter at most $`\pi \rho M` whenever {lean}`u` is differentiable within {lean}`s` on
them with $`\|du\| \le M`. If {lean}`u` is differentiable within {lean}`s` near {lean}`z₀` (except
possibly at {lean}`z₀`) and $`|z - z_0| \|du(z)\| \to 0` as $`z \to z_0` in {lean}`s`, then these
diameters tend to $`0` as $`\rho \to 0`. -/
private theorem tendsto_diam_image_inter_sphere_nhdsGT_zero_of_diam_le {s : Set ℂ}
    (hdiam : ∀ ⦃ρ M : ℝ⦄, 0 < ρ → (∀ z ∈ s ∩ sphere z₀ ρ, DifferentiableWithinAt ℝ u s z) →
      (∀ z ∈ s ∩ sphere z₀ ρ, ‖fderivWithin ℝ u s z‖ ≤ M) →
      diam (u '' (s ∩ sphere z₀ ρ)) ≤ π * ρ * M)
    (hu : ∀ᶠ z in 𝓝[s \ {z₀}] z₀, DifferentiableWithinAt ℝ u s z)
    (hd : Tendsto (fun z ↦ ‖z - z₀‖ * ‖fderivWithin ℝ u s z‖) (𝓝[s \ {z₀}] z₀) (𝓝 0)) :
    Tendsto (fun ρ ↦ diam (u '' (s ∩ sphere z₀ ρ))) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (hu.and (hd.eventually (gt_mem_nhds (by positivity : 0 < η / 8))))
  filter_upwards [Ioo_mem_nhdsGT hr₀] with ρ ⟨hρ₀, hρ₁⟩
  -- On `s ∩ sphere z₀ ρ`, `u` is differentiable within `s` with `ρ ‖du‖ < η / 8`.
  have harc (z : ℂ) (hz : z ∈ s ∩ sphere z₀ ρ) :
      DifferentiableWithinAt ℝ u s z ∧ ρ * ‖fderivWithin ℝ u s z‖ < η / 8 := by
    rw [← mem_sphere_iff_norm.1 hz.2]
    exact hsub ⟨sphere_subset_ball hρ₁ hz.2, hz.1, ne_of_mem_sphere hz.2 hρ₀.ne'⟩
  have h := hdiam (M := η / 8 / ρ) hρ₀ (fun z hz ↦ (harc z hz).1) fun z hz ↦ by
    rw [le_div_iff₀ hρ₀, mul_comm]
    exact (harc z hz).2.le
  rw [dist_zero_right, Real.norm_of_nonneg diam_nonneg]
  calc diam (u '' (s ∩ sphere z₀ ρ)) ≤ π * ρ * (η / 8 / ρ) := h
    _ = π / 8 * η := by field_simp
    _ < η := by nlinarith [Real.pi_le_four]

/-- If $`u : \mathbb{C} \to E` is differentiable on the circle of radius $`\rho \ge 0` about
{lean}`z₀`, with $`\|du\| \le M` there, then the image of that circle has diameter at most
$`\pi \rho M`. -/
theorem diam_image_sphere_le_of_norm_fderiv_le {ρ M : ℝ} (hρ : 0 ≤ ρ)
    (hu : ∀ z ∈ sphere z₀ ρ, DifferentiableAt ℝ u z)
    (hM : ∀ z ∈ sphere z₀ ρ, ‖fderiv ℝ u z‖ ≤ M) :
    diam (u '' sphere z₀ ρ) ≤ π * ρ * M := by
  have hcmem (θ : ℝ) : circleMap z₀ ρ θ ∈ sphere z₀ ρ := circleMap_mem_sphere z₀ hρ θ
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (hcmem 0))
  refine diam_le_of_forall_dist_le (by positivity) ?_
  have hsph : range (circleMap z₀ ρ) = sphere z₀ ρ := by
    rw [range_circleMap, abs_of_nonneg hρ]
  rw [← hsph]
  rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩ _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  -- Any two points of the circle are joined by an arc of angle at most `π`.
  obtain ⟨ψ, hψ, hφψ⟩ := (periodic_circleMap z₀ ρ).exists_mem_Ico Real.two_pi_pos φ (θ - π)
  rw [dist_eq_norm', hφψ]
  have h : |ψ - θ| ≤ π := by
    rw [abs_le]
    constructor <;> linarith [hψ.1, hψ.2]
  calc ‖u (circleMap z₀ ρ ψ) - u (circleMap z₀ ρ θ)‖ ≤ M * ρ * |ψ - θ| :=
      norm_sub_le_of_norm_fderiv_le_circle hρ (fun x _ ↦ hu _ (hcmem x)) fun x _ ↦ hM _ (hcmem x)
    _ ≤ M * ρ * π := mul_le_mul_of_nonneg_left h (mul_nonneg hM₀ hρ)
    _ = π * ρ * M := by ring

/-- If $`u : \mathbb{C} \to E` is differentiable near {lean}`z₀`, except possibly at {lean}`z₀`, and
$`|z - z_0| \|du(z)\| \to 0` as $`z \to z_0`, then the image of the circle of radius $`\rho` about
{lean}`z₀` has diameter tending to $`0` as $`\rho \to 0^+`. -/
theorem tendsto_diam_image_sphere_nhdsGT_zero_of_tendsto
    (hu : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℝ u z)
    (hd : Tendsto (fun z ↦ ‖z - z₀‖ * ‖fderiv ℝ u z‖) (𝓝[≠] z₀) (𝓝 0)) :
    Tendsto (fun ρ ↦ diam (u '' sphere z₀ ρ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [univ_inter] using tendsto_diam_image_inter_sphere_nhdsGT_zero_of_diam_le
    (s := univ) (fun ρ M hρ hu hM ↦ by
      simp only [univ_inter, differentiableWithinAt_univ, fderivWithin_univ] at hu hM ⊢
      exact diam_image_sphere_le_of_norm_fderiv_le hρ.le hu hM)
    (by simpa only [← compl_eq_univ_sdiff, differentiableWithinAt_univ] using hu)
    (by simpa only [← compl_eq_univ_sdiff, fderivWithin_univ] using hd)

/-- {name}`TauCeti.tendsto_diam_image_sphere_nhdsGT_zero_of_tendsto` for a map {lean}`f` on
$`\mathbb{R} \times \mathbb{R}` read in the complex coordinate {name}`Complex.equivRealProdCLM`: if
{lean}`f` is differentiable near {lean}`p`, except possibly at {lean}`p`, and
$`\|z - p\| \|df(z)\| \to 0` as $`z \to p`, then the image under {lean}`f` of the circle of radius
$`\rho` about the point with real coordinates {lean}`p` has diameter tending to $`0` as
$`\rho \to 0^+`. -/
theorem tendsto_diam_image_sphere_comp_equivRealProdCLM_nhdsGT_zero {f : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hf : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℝ f z)
    (hd : Tendsto (fun z ↦ ‖z - p‖ * ‖fderiv ℝ f z‖) (𝓝[≠] p) (𝓝 0)) :
    Tendsto (fun ρ ↦ diam ((fun w ↦ f (equivRealProdCLM w)) '' sphere (equivRealProdCLM.symm p) ρ))
      (𝓝[>] 0) (𝓝 0) := by
  rw [← map_equivRealProdCLM_nhdsNE] at hf hd
  refine tendsto_diam_image_sphere_nhdsGT_zero_of_tendsto
    ((eventually_map.1 hf).mono fun w hw ↦ hw.comp w equivRealProdCLM.differentiableAt) ?_
  -- `‖w - w₀‖ ≤ 2 ‖z - p‖` and `‖d(f ∘ equivRealProdCLM)(w)‖ ≤ ‖df(z)‖ ‖equivRealProdCLM‖` at the
  -- point `z` with complex coordinate `w`.
  set C := ‖(equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖
  have h := (tendsto_map'_iff.1 hd).const_mul (2 * C)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ ↦ by positivity) (fun w ↦ ?_) h
  have hfd : fderiv ℝ (fun w ↦ f (equivRealProdCLM w)) w =
      (fderiv ℝ f (equivRealProdCLM w)).comp (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) :=
    equivRealProdCLM.comp_right_fderiv
  rw [hfd]
  calc ‖w - equivRealProdCLM.symm p‖ *
        ‖(fderiv ℝ f (equivRealProdCLM w)).comp (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖
      ≤ (2 * ‖equivRealProdCLM w - p‖) * (‖fderiv ℝ f (equivRealProdCLM w)‖ * C) :=
        mul_le_mul (norm_sub_equivRealProdCLM_symm_le_two_mul w p)
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
    _ = 2 * C * (‖equivRealProdCLM w - p‖ * ‖fderiv ℝ f (equivRealProdCLM w)‖) := by ring

/-- If $`u : \mathbb{C} \to E` is differentiable on the closed annulus $`r_1 \le |z - z_0| \le r_2`,
with $`\|du\| \le L` there, then any two points of the annulus have images at distance at most
$`L (\pi r_2 + (r_2 - r_1))`: the inner of the two points is joined to the ray through the outer one
by an arc of its circle, of length at most $`\pi r_2`, and then to the outer point along that ray, a
segment of length at most $`r_2 - r_1`. -/
theorem norm_sub_le_of_norm_fderiv_le_annulus {r₁ r₂ L : ℝ}
    (hu : ∀ z, r₁ ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ r₂ → DifferentiableAt ℝ u z)
    (hL : ∀ z, r₁ ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ r₂ → ‖fderiv ℝ u z‖ ≤ L) {w₁ w₂ : ℂ}
    (hw₁ : r₁ ≤ ‖w₁ - z₀‖ ∧ ‖w₁ - z₀‖ ≤ r₂) (hw₂ : r₁ ≤ ‖w₂ - z₀‖ ∧ ‖w₂ - z₀‖ ≤ r₂) :
    ‖u w₁ - u w₂‖ ≤ L * (π * r₂ + (r₂ - r₁)) := by
  wlog hle : ‖w₁ - z₀‖ ≤ ‖w₂ - z₀‖ generalizing w₁ w₂
  · rw [norm_sub_rev]
    exact this hw₂ hw₁ (le_of_not_ge hle)
  set ρ₁ := ‖w₁ - z₀‖
  set ρ₂ := ‖w₂ - z₀‖
  set θ := arg (w₂ - z₀)
  have hρ₁ : 0 ≤ ρ₁ := norm_nonneg _
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL w₁ hw₁.1 hw₁.2)
  have hmem {ρ : ℝ} (hρ : ρ ∈ Icc ρ₁ ρ₂) : r₁ ≤ ‖circleMap z₀ ρ θ - z₀‖ ∧
      ‖circleMap z₀ ρ θ - z₀‖ ≤ r₂ := by
    rw [norm_circleMap_sub_center _ (hρ₁.trans hρ.1)]
    exact ⟨hw₁.1.trans hρ.1, hρ.2.trans hw₂.2⟩
  -- Along the arc of the circle of radius `ρ₁` from `w₁` to the ray through `w₂`.
  have harc : ‖u w₁ - u (circleMap z₀ ρ₁ θ)‖ ≤ π * ρ₁ * L := by
    have hsph : ∀ z ∈ sphere z₀ ρ₁, r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂ := fun z hz ↦ by
      rw [mem_sphere_iff_norm.1 hz]
      exact ⟨hw₁.1, hw₁.2⟩
    have hcont : ContinuousOn u (sphere z₀ ρ₁) := fun z hz ↦
      (hu z (hsph z hz).1 (hsph z hz).2).continuousAt.continuousWithinAt
    rw [← dist_eq_norm]
    refine (dist_le_diam_of_mem ((isCompact_sphere z₀ ρ₁).image_of_continuousOn hcont).isBounded
      (mem_image_of_mem u (mem_sphere_iff_norm.2 rfl))
      (mem_image_of_mem u (circleMap_mem_sphere z₀ hρ₁ θ))).trans ?_
    exact diam_image_sphere_le_of_norm_fderiv_le hρ₁ (fun z hz ↦ hu z (hsph z hz).1 (hsph z hz).2)
      fun z hz ↦ hL z (hsph z hz).1 (hsph z hz).2
  -- Along the ray at the angle of `w₂`, from radius `ρ₁` to radius `ρ₂`.
  have hray : ‖u w₂ - u (circleMap z₀ ρ₁ θ)‖ ≤ L * (ρ₂ - ρ₁) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun ρ ↦ u (circleMap z₀ ρ θ))
      (f' := fun ρ ↦ fderiv ℝ u (circleMap z₀ ρ θ) (exp (θ * I))) (C := L)
      (fun ρ hρ ↦ ((hu _ (hmem hρ).1 (hmem hρ).2).hasFDerivAt.comp_hasDerivAt ρ
        (hasDerivAt_circleMap_radius z₀ ρ θ)).hasDerivWithinAt)
      (fun ρ hρ ↦ ((fderiv ℝ u _).le_opNorm _).trans (by
        rw [norm_exp_ofReal_mul_I, mul_one]
        exact hL _ (hmem (Ico_subset_Icc_self hρ)).1 (hmem (Ico_subset_Icc_self hρ)).2))
      ρ₂ ⟨hle, le_rfl⟩
    rwa [circleMap_norm_sub_arg_sub] at h
  calc ‖u w₁ - u w₂‖ ≤ ‖u w₁ - u (circleMap z₀ ρ₁ θ)‖ + ‖u w₂ - u (circleMap z₀ ρ₁ θ)‖ := by
        rw [← norm_neg (u w₂ - _), neg_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ π * ρ₁ * L + L * (ρ₂ - ρ₁) := add_le_add harc hray
    _ ≤ π * r₂ * L + L * (r₂ - r₁) := by
        gcongr
        · exact hw₁.2
        · exact hw₂.2
        · exact hw₁.1
    _ = L * (π * r₂ + (r₂ - r₁)) := by ring

/-- A point of the upper half of the circle of radius {lean}`ρ` about a point {lean}`z₀` of the real
axis is {forward_lean}`circleMap z₀ ρ θ` for an angle $`\theta \in [0, \pi]`, namely the argument of
$`z - z_0`. -/
theorem exists_mem_Icc_circleMap_eq_of_mem_inter_sphere (hz₀ : z₀.im = 0) {ρ : ℝ} {z : ℂ}
    (hz : z ∈ {z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ) :
    ∃ θ ∈ Icc 0 π, circleMap z₀ ρ θ = z := by
  refine ⟨arg (z - z₀), ⟨arg_nonneg_iff.2 (by simpa [hz₀] using hz.1), arg_le_pi _⟩, ?_⟩
  rw [circleMap, ← mem_sphere_iff_norm.1 hz.2, norm_mul_exp_arg_mul_I, add_sub_cancel]

/-- If $`u : \mathbb{C} \to E` is differentiable within the closed upper half-plane at the points of
the upper half of the circle of radius $`\rho \ge 0` about a point {lean}`z₀` of the real axis, with
$`\|du\| \le M` there, then the image of that half-circle has diameter at most $`\pi \rho M`. -/
theorem diam_image_inter_sphere_le_of_norm_fderivWithin_le {ρ M : ℝ} (hz₀ : z₀.im = 0)
    (hρ : 0 ≤ ρ)
    (hu : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ, DifferentiableWithinAt ℝ u {z | 0 ≤ z.im} z)
    (hM : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z‖ ≤ M) :
    diam (u '' ({z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ)) ≤ π * ρ * M := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  have hcmem (θ : ℝ) (hθ : θ ∈ Icc 0 π) : circleMap z₀ ρ θ ∈ H ∩ sphere z₀ ρ :=
    ⟨by simpa [H, circleMap, hz₀] using
        mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2),
      circleMap_mem_sphere z₀ hρ θ⟩
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (hcmem 0 ⟨le_rfl, Real.pi_pos.le⟩))
  refine diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  obtain ⟨θ, hθ, rfl⟩ := exists_mem_Icc_circleMap_eq_of_mem_inter_sphere hz₀ hz
  obtain ⟨φ, hφ, rfl⟩ := exists_mem_Icc_circleMap_eq_of_mem_inter_sphere hz₀ hz'
  rw [dist_eq_norm']
  refine norm_sub_circleMap_le_pi_mul (convex_Icc 0 π) hρ (fun x hx ↦ (hcmem x hx).1)
    (fun x hx ↦ hu _ (hcmem x hx)) (fun x hx ↦ hM _ (hcmem x hx)) hθ hφ ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]

/-- If $`u : \mathbb{C} \to E` is differentiable within the closed upper half-plane near a point
{lean}`z₀` of the real axis (except possibly at {lean}`z₀`), and $`|z - z_0| \|du(z)\| \to 0` as
$`z \to z_0` in the closed upper half-plane, then the diameter of the image of the upper half of the
circle of radius $`\rho` about {lean}`z₀` tends to $`0` as $`\rho \to 0`. -/
theorem tendsto_diam_image_inter_sphere_nhdsGT_zero_of_tendsto (hz₀ : z₀.im = 0)
    (hu : ∀ᶠ z in 𝓝[{z | 0 ≤ z.im} \ {z₀}] z₀, DifferentiableWithinAt ℝ u {z | 0 ≤ z.im} z)
    (hd : Tendsto (fun z ↦ ‖z - z₀‖ * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z‖)
      (𝓝[{z | 0 ≤ z.im} \ {z₀}] z₀) (𝓝 0)) :
    Tendsto (fun ρ ↦ diam (u '' ({z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ))) (𝓝[>] 0) (𝓝 0) :=
  tendsto_diam_image_inter_sphere_nhdsGT_zero_of_diam_le
    (fun _ _ hρ ↦ diam_image_inter_sphere_le_of_norm_fderivWithin_le hz₀ hρ.le) hu hd

end TauCeti
