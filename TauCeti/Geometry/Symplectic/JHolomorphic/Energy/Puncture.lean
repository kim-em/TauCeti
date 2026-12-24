/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.Analysis.RCLike.OperatorNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite-energy $`J`-holomorphic curves near a puncture

Let $`u` be a $`J`-holomorphic curve on a punctured disk $`B_R(z_0) \setminus \{z_0\}`, that is, a
solution of the Cauchy--Riemann equation $`\partial_t u = J(u) \, \partial_s u` there, with image in
a compact set $`K` on a neighbourhood of which the almost complex structure $`J` is $`C^2`. If $`u`
has finite energy, $`\int_{B_R(z_0)} \|\partial_s u\|^2 < \infty`, then its derivative blows up
strictly slower than $`1 / |z - z_0|`:

$`|z - z_0| \|du(z)\| \to 0` as $`z \to z_0`.

Indeed, the disk of radius $`|z - z_0| / 2` about $`z` misses the puncture and lies in the disk of
radius $`2 |z - z_0|` about $`z_0`, whose energy tends to zero with $`|z - z_0|`. Once that energy
is below the threshold of the mean-value inequality
({name}`TauCeti.exists_pos_forall_pi_mul_sq_mul_norm_fderiv_one_sq_le_eight_mul_setIntegral_ball`),
it gives
$`\pi |z - z_0|^2 \|\partial_s u(z)\|^2 \le 32 \int_{B_{2|z - z_0|}(z_0)} \|\partial_s u\|^2`, and
the Cauchy--Riemann equation bounds the full derivative by $`\partial_s u`.

Consequently the loops $`\theta \mapsto u(z_0 + \rho e^{i\theta})` have derivative $`o(1)`, so the
images of the circles $`|z - z_0| = \rho` shrink: their diameter tends to $`0` as $`\rho \to 0`
({name}`TauCeti.tendsto_diam_image_sphere_nhdsGT_zero_of_tendsto`). This is the first step of the
removal of singularities for finite-energy $`J`-holomorphic curves: combined with the isoperimetric
inequality
({name (scope := "TauCeti.Geometry.Symplectic.Isoperimetric")}`TauCeti.SymplecticForm.abs_integral_apply_le`)
it yields the decay of the energy near the puncture, and then the extension of $`u` across it.

## Main results

* {forward}`TauCeti.tendsto_norm_sub_mul_norm_fderiv_one_nhdsNE`:
  $`|z - z_0| \, \|\partial_s u(z)\| \to 0` as $`z \to z_0`.
* {forward}`TauCeti.tendsto_norm_sub_mul_norm_fderiv_nhdsNE`: the same for the full derivative
  $`\operatorname{du}(z)`.
* {forward}`TauCeti.tendsto_diam_image_sphere_nhdsGT_zero`: the diameter of the image of the circle
  of radius $`\rho` about the puncture tends to $`0` as $`\rho \to 0`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Section 4.5 (removal of singularities).
-/

public section

namespace TauCeti

open Complex Metric MeasureTheory Set Filter Topology
open scoped Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : V → V →L[ℝ] V} {W K : Set V} {u : ℂ → V} {z₀ : ℂ} {R : ℝ}

/-- Near a puncture, sufficiently small directional energy on the outer disc controls
the squared directional derivative, uniformly in the direction of approach. -/
theorem exists_pos_sq_norm_fderiv_one_le_energy
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hu : ContDiffOn ℝ 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K)
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R)) :
    ∃ δ > 0, ∀ z ∈ ball z₀ (R / 2) \ {z₀},
      (∫ y in ball z₀ (2 * ‖z - z₀‖), ‖fderiv ℝ u y 1‖ ^ 2) < δ →
      ‖z - z₀‖ ^ 2 * ‖fderiv ℝ u z 1‖ ^ 2 ≤
        32 / Real.pi * ∫ y in ball z₀ (2 * ‖z - z₀‖), ‖fderiv ℝ u y 1‖ ^ 2 := by
  obtain ⟨δ, hδ, hmean⟩ :=
    exists_pos_forall_pi_mul_sq_mul_norm_fderiv_one_sq_le_eight_mul_setIntegral_ball
      hW hJ hK hKW hJsq
  refine ⟨δ, hδ, fun z hz hsmallE ↦ ?_⟩
  let d := ‖z - z₀‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  have hdR : d < R / 2 := by simpa only [mem_ball, dist_eq_norm] using hz.1
  have hsub : closedBall z (d / 2) ⊆ ball z₀ R \ {z₀} := by
    rw [sdiff_eq]
    refine subset_inter ?_ ?_
    · exact closedBall_subset_ball' (by rw [dist_eq_norm]; linarith)
    · intro y hy hzero
      have hdist := mem_closedBall.mp hy
      rw [mem_singleton_iff.mp hzero, dist_comm, dist_eq_norm] at hdist
      linarith
  have hball : ball z (d / 2) ⊆ ball z₀ R \ {z₀} := ball_subset_closedBall.trans hsub
  have houter : ball z (d / 2) ⊆ ball z₀ (2 * d) :=
    ball_subset_ball' (by rw [dist_eq_norm]; linarith)
  have hcont : ContinuousOn (fun y ↦ fderiv ℝ u y 1) (ball z₀ R \ {z₀}) :=
    (hu.continuousOn_fderiv_of_isOpen (isOpen_ball.sdiff isClosed_singleton)
      (by norm_num)).clm_apply continuousOn_const
  have hInt := henergy.mono_set (ball_subset_ball (by linarith : 2 * d ≤ R))
  have hmono := setIntegral_mono_set hInt
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall houter)
  have hpoint := hmean (by positivity) (hu.mono hball) (hcont.mono hsub)
    (fun y hy ↦ hCR y (hball hy)) (fun y hy ↦ huK (hball hy))
    (hmono.trans_lt hsmallE)
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  nlinarith

/-- *Derivative decay at a puncture.* Let {lean}`J` be $`C^2` on an open set {lean}`W` containing a
compact set {lean}`K`, with $`J(x)^2 = -1` on {lean}`K`. A solution {lean}`u` of
$`\partial_t u = J(u) \, \partial_s u` that is $`C^3` on the punctured disk
$`B_R(z_0) \setminus \{z_0\}`, maps it into {lean}`K` and has finite energy
$`\int_{B_R(z_0)} \|\partial_s u\|^2 < \infty` satisfies $`|z - z_0| \, \|\partial_s u(z)\| \to 0`
as $`z \to z_0`. -/
theorem tendsto_norm_sub_mul_norm_fderiv_one_nhdsNE
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hR : 0 < R)
    (hu : ContDiffOn ℝ 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K)
    (hE : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R)) :
    Tendsto (fun z ↦ ‖z - z₀‖ * ‖fderiv ℝ u z 1‖) (𝓝[≠] z₀) (𝓝 0) := by
  obtain ⟨δ, hδ, hmean⟩ :=
    exists_pos_sq_norm_fderiv_one_le_energy hW hJ hK hKW hJsq hu hCR huK hE
  -- The energy `ε ρ` of `u` in the disk of radius `ρ` about the puncture tends to zero with `ρ`.
  set ε : ℝ → ℝ := fun ρ ↦
    ∫ y in ball z₀ ρ, ‖fderiv ℝ u y 1‖ ^ 2 ∂(volume.restrict (ball z₀ R)) with hεdef
  have hε : Tendsto ε (𝓝 0) (𝓝 0) := hE.tendsto_setIntegral_ball_nhds_zero z₀
  have hεz : Tendsto (fun z ↦ ε (2 * ‖z - z₀‖)) (𝓝[≠] z₀) (𝓝 0) :=
    hε.comp ((((continuous_id.sub continuous_const).norm.const_mul 2).tendsto' z₀ 0
      (by simp)).mono_left nhdsWithin_le_nhds)
  -- The mean-value inequality on the disk of radius `|z - z₀| / 2` about `z`.
  have hbound : ∀ᶠ z in 𝓝[≠] z₀,
      (‖z - z₀‖ * ‖fderiv ℝ u z 1‖) ^ 2 ≤ 32 / π * ε (2 * ‖z - z₀‖) := by
    have hnear : ∀ᶠ z in 𝓝[≠] z₀, z ∈ ball z₀ (R / 2) :=
      nhdsWithin_le_nhds (ball_mem_nhds z₀ (half_pos hR))
    filter_upwards [self_mem_nhdsWithin, hεz.eventually (gt_mem_nhds hδ), hnear]
      with z hz hzε hzR
    rw [mem_ball, dist_eq_norm] at hzR
    have houter : ball z₀ (2 * ‖z - z₀‖) ⊆ ball z₀ R :=
      ball_subset_ball (by linarith)
    have hεeq : ε (2 * ‖z - z₀‖) =
        ∫ y in ball z₀ (2 * ‖z - z₀‖), ‖fderiv ℝ u y 1‖ ^ 2 := by
      simp only [hεdef, Measure.restrict_restrict measurableSet_ball,
        inter_eq_left.mpr houter]
    rw [hεeq] at hzε ⊢
    simpa only [mul_pow] using hmean z
      ⟨by simpa only [mem_ball, dist_eq_norm] using hzR, hz⟩ hzε
  have hlim : Tendsto (fun z ↦ √(32 / π * ε (2 * ‖z - z₀‖))) (𝓝[≠] z₀) (𝓝 0) := by
    simpa using (hεz.const_mul (32 / π)).sqrt
  refine squeeze_zero' (Eventually.of_forall fun z ↦ by positivity) ?_ hlim
  filter_upwards [hbound] with z hz
  exact (le_abs_self _).trans (Real.abs_le_sqrt hz)

/-- *Derivative decay at a puncture, full derivative.* Under the hypotheses of
{name}`TauCeti.tendsto_norm_sub_mul_norm_fderiv_one_nhdsNE`, the full derivative of a finite-energy
solution of $`\partial_t u = J(u) \, \partial_s u` on the punctured disk
$`B_R(z_0) \setminus \{z_0\}` with image in {lean}`K` satisfies $`|z - z_0| \|du(z)\| \to 0` as
$`z \to z_0`. -/
theorem tendsto_norm_sub_mul_norm_fderiv_nhdsNE
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hR : 0 < R)
    (hu : ContDiffOn ℝ 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K)
    (hE : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R)) :
    Tendsto (fun z ↦ ‖z - z₀‖ * ‖fderiv ℝ u z‖) (𝓝[≠] z₀) (𝓝 0) := by
  obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKW)
  have h := (tendsto_norm_sub_mul_norm_fderiv_one_nhdsNE hW hJ hK hKW hJsq hR hu hCR huK
    hE).const_mul (1 + max a 0)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun z ↦ by positivity) ?_ h
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds z₀ hR)] with z hz hzR
  have hz' : z ∈ ball z₀ R \ {z₀} := ⟨hzR, hz⟩
  -- The Cauchy--Riemann equation bounds `‖∂ₜu‖ = ‖J(u) ∂ₛu‖` by a multiple of `‖∂ₛu‖`.
  have hop : ‖fderiv ℝ u z‖ ≤ (1 + max a 0) * ‖fderiv ℝ u z 1‖ :=
    (fderiv ℝ u z).norm_le_of_apply_I_eq (hCR z hz') ((ha _ (huK hz')).trans (le_max_left _ _))
      le_rfl
  calc ‖z - z₀‖ * ‖fderiv ℝ u z‖ ≤ ‖z - z₀‖ * ((1 + max a 0) * ‖fderiv ℝ u z 1‖) := by
        gcongr
    _ = (1 + max a 0) * (‖z - z₀‖ * ‖fderiv ℝ u z 1‖) := by ring

/-- *Circles about a puncture have shrinking images.* Under the hypotheses of
{name}`TauCeti.tendsto_norm_sub_mul_norm_fderiv_one_nhdsNE`, the image under a finite-energy
solution {lean}`u` of $`\partial_t u = J(u) \, \partial_s u` of the circle of radius $`\rho` about
the puncture has diameter tending to $`0` as $`\rho \to 0`. -/
theorem tendsto_diam_image_sphere_nhdsGT_zero
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hR : 0 < R)
    (hu : ContDiffOn ℝ 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K)
    (hE : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R)) :
    Tendsto (fun ρ ↦ diam (u '' sphere z₀ ρ)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_diam_image_sphere_nhdsGT_zero_of_tendsto ?_
    (tendsto_norm_sub_mul_norm_fderiv_nhdsNE hW hJ hK hKW hJsq hR hu hCR huK hE)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds z₀ hR)] with z hz hzR
  exact (hu.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hzR, hz⟩)).differentiableAt
    (by norm_num)

end TauCeti
