/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.MeanValue
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.RCLike.OperatorNorm
import Mathlib.Analysis.Calculus.MeanValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Energy quantization and energy concentration for $`J`-holomorphic curves

Let $`J` be a $`C^2` almost complex structure, written as a matrix-valued function
$`J : V \to (V \to_{L[\mathbb{R}]} V)` on an open set $`W` of a real inner product
space, and let $`K \subseteq W` be compact. Curves are solutions $`u : \mathbb{C} \to V` of the
Cauchy--Riemann equation $`\partial_t u = J(u)\,\partial_s u`, and their energy is the
real-direction energy $`\int \|\partial_s u\|^2`, as in
{module}`TauCeti.Geometry.Symplectic.JHolomorphic.Energy.MeanValue`. The mean-value inequality there
provides a threshold $`\delta > 0` such that a curve with energy less than $`\delta` on a disk of
radius $`r` satisfies $`\pi r^2 \|\partial_s u(z_0)\|^2 \le 8 \int_{B_r(z_0)} \|\partial_s u\|^2` at
the centre. This file draws the two consequences of this estimate that control bubbling in Gromov
compactness.

* *Energy quantization.* A $`J`-holomorphic plane with image in $`K` and energy less than $`\delta`
  is constant: applying the mean-value inequality on disks of every radius $`r` about a point bounds
  $`\|\partial_s u\|^2` there by $`8 \delta / (\pi r^2)`, which tends to zero. Equivalently, every
  nonconstant plane has energy at least $`\delta`. A $`J`-holomorphic sphere restricts to a plane
  with the same energy, so the same threshold bounds the energy of nonconstant spheres from below.
* *Energy concentration.* If the derivatives of a family of curves on a disk $`B_r(z_0)` blow up at
  points converging to $`z_0`, then eventually every disk $`B_{\varepsilon}(z_0)`,
  $`0 < \varepsilon \le r`, carries energy at least $`\delta`. Otherwise the mean-value inequality
  on the disk of radius $`\varepsilon / 2` about the blow-up point would bound the derivative there.

In the bubbling analysis the second statement bounds by $`E / \delta` the number of points at which
a sequence of curves with energy at most $`E` blows up, and the first gives every bubble energy at
least $`\delta`. Neither the counting argument nor the rescaling that produces bubbles is carried
out here.

Both statements hold with one threshold for a family of structures $`J(p)`, jointly $`C^2` in
$`(p, x)` near $`C \times K` for a compact set $`C` of parameters in a normed space, since the
threshold of the mean-value inequality depends only on bounds for $`J` and its first two
derivatives. For concentration the curves of the family may be holomorphic for different structures
$`J p_i`, as for a sequence of curves along a converging sequence of structures. Bubbles of an
inhomogeneous equation are holomorphic for the structure frozen at their bubbling point, which
ranges over a compact window of the domain.

## Main results

* {forward}`TauCeti.exists_pos_forall_le_integral_norm_fderiv_one_sq_of_ne`: a nonconstant
  $`J`-holomorphic plane with image in $`K` has energy at least $`\delta`.
* {forward}`TauCeti.exists_pos_forall_eventually_le_setIntegral_norm_fderiv_one_sq_ball`: energy at
  least $`\delta` concentrates near every point at which the derivatives of a family of
  $`J`-holomorphic curves blow up.
* {forward}`TauCeti.exists_pos_forall_le_integral_norm_fderiv_one_sq_of_ne_parametric`,
  {forward}`TauCeti.exists_pos_forall_eventually_le_setIntegral_norm_fderiv_one_sq_ball_parametric`:
  the same with one threshold for a compact family of structures.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Section 4.1 (the lower bound for the energy of
  nonconstant spheres), Section 4.2 (bubbling) and Section 4.6 (the points at which the
  derivatives blow up).
-/

public section

namespace TauCeti

open Complex Metric MeasureTheory Set Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : V → V →L[ℝ] V} {W K : Set V}

section Parametric

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- *Energy quantization for a compact family of structures.* Let $`J(p)` be structures depending on
a parameter $`p` in a normed space, jointly $`C^2` on an open set {lean}`W` containing $`C \times K`
for compact sets {lean}`C` and {lean}`K`, with $`J p (x)^2 = -1` on $`C \times K`. There is one
threshold $`\delta > 0` for all $`p \in C`: every nonconstant $`C^3` solution
$`u : \mathbb{C} \to V` of $`\partial_t u = J(p)(u)\,\partial_s u` with image in {lean}`K` and
integrable energy density has energy $`\int \|\partial_s u\|^2 \ge \delta`. -/
theorem exists_pos_forall_le_integral_norm_fderiv_one_sq_of_ne_parametric
    {J : P → V → V →L[ℝ] V} {W : Set (P × V)} {C : Set P} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (Function.uncurry J) W) (hC : IsCompact C) (hK : IsCompact K)
    (hCKW : C ×ˢ K ⊆ W) (hJsq : ∀ p ∈ C, ∀ x ∈ K, ∀ v, J p x (J p x v) = -v) :
    ∃ δ > 0, ∀ ⦃p : P⦄, p ∈ C → ∀ ⦃u : ℂ → V⦄, ContDiff ℝ 3 u →
      (∀ z, fderiv ℝ u z I = J p (u z) (fderiv ℝ u z 1)) → range u ⊆ K →
      Integrable (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) → ∀ ⦃z w : ℂ⦄, u z ≠ u w →
      δ ≤ ∫ y, ‖fderiv ℝ u y 1‖ ^ 2 := by
  obtain ⟨δ, hδ, hmean⟩ :=
    exists_pos_forall_pi_mul_sq_mul_norm_fderiv_one_sq_le_eight_mul_setIntegral_ball_parametric
      hW hJ hC hK hCKW hJsq
  refine ⟨δ, hδ, fun p hp u hu hCR huK hInt z w hzw ↦ ?_⟩
  by_contra! hE
  set E := ∫ y, ‖fderiv ℝ u y 1‖ ^ 2
  have hDu : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  -- The mean-value inequality on the disk of radius `r` about `x` bounds `π r² ‖∂ₛu(x)‖²` by
  -- `8 E`, uniformly in `r`, so `∂ₛu(x) = 0`.
  have hzero : ∀ x, fderiv ℝ u x 1 = 0 := by
    intro x
    have hbound : ∀ r, 0 < r → Real.pi * r ^ 2 * ‖fderiv ℝ u x 1‖ ^ 2 ≤ 8 * E := by
      intro r hr
      have hball : ∫ y in ball x r, ‖fderiv ℝ u y 1‖ ^ 2 ≤ E :=
        setIntegral_le_integral hInt (Eventually.of_forall fun _ ↦ sq_nonneg _)
      exact (hmean hp hr.le hu.contDiffOn (hDu.clm_apply continuous_const).continuousOn
        (fun y _ ↦ hCR y) (fun y _ ↦ huK (mem_range_self y)) (hball.trans_lt hE)).trans
        (by gcongr)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      ((nonpos_of_forall_pos_mul_sq_mul_le Real.pi_pos hbound).antisymm (sq_nonneg _)))
  -- By the Cauchy--Riemann equation the whole differential vanishes, so `u` is constant.
  have hfderiv : ∀ x, fderiv ℝ u x = 0 := by
    intro x
    refine norm_le_zero_iff.mp (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ ?_)
    simpa [hzero x, hCR x] using (fderiv ℝ u x).norm_apply_le_norm_one_add_norm_I v
  exact hzw (is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num)) hfderiv z w)

/-- *Energy concentration for a compact family of structures.* Let $`J(p)` be structures depending
on a parameter $`p` in a normed space, jointly $`C^2` on an open set {lean}`W` containing
$`C \times K` for compact sets {lean}`C` and {lean}`K`, with $`J p (x)^2 = -1` on $`C \times K`.
There is a threshold $`\delta > 0` with the following property. Let $`u_i` be a family of $`C^3`
solutions of $`\partial_t u = J(p_i)(u)\,\partial_s u` on a disk $`B_r(z_0)`, for parameters
$`p_i \in C`, with image in {lean}`K` and integrable energy density, and let $`z_i \to z_0` be
points at which the differentials blow up, $`\|du_i(z_i)\| \to \infty`. Then for every
$`0 < \varepsilon \le r`, eventually $`\int_{B_\varepsilon(z_0)} \|\partial_s u_i\|^2 \ge \delta`.
-/
theorem exists_pos_forall_eventually_le_setIntegral_norm_fderiv_one_sq_ball_parametric
    {J : P → V → V →L[ℝ] V} {W : Set (P × V)} {C : Set P} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (Function.uncurry J) W) (hC : IsCompact C) (hK : IsCompact K)
    (hCKW : C ×ˢ K ⊆ W) (hJsq : ∀ p ∈ C, ∀ x ∈ K, ∀ v, J p x (J p x v) = -v) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃p : ι → P⦄ ⦃u : ι → ℂ → V⦄ ⦃z : ι → ℂ⦄ ⦃z₀ : ℂ⦄
      ⦃r : ℝ⦄, (∀ i, p i ∈ C) → (∀ i, ContDiffOn ℝ 3 (u i) (ball z₀ r)) →
      (∀ i, ∀ y ∈ ball z₀ r, fderiv ℝ (u i) y I = J (p i) (u i y) (fderiv ℝ (u i) y 1)) →
      (∀ i, MapsTo (u i) (ball z₀ r) K) →
      (∀ i, IntegrableOn (fun y ↦ ‖fderiv ℝ (u i) y 1‖ ^ 2) (ball z₀ r)) →
      Tendsto z l (𝓝 z₀) → Tendsto (fun i ↦ ‖fderiv ℝ (u i) (z i)‖) l atTop →
      ∀ ε, 0 < ε → ε ≤ r → ∀ᶠ i in l, δ ≤ ∫ y in ball z₀ ε, ‖fderiv ℝ (u i) y 1‖ ^ 2 := by
  obtain ⟨δ, hδ, hmean⟩ :=
    exists_pos_forall_pi_mul_sq_mul_norm_fderiv_one_sq_le_eight_mul_setIntegral_ball_parametric
      hW hJ hC hK hCKW hJsq
  obtain ⟨a, ha⟩ := (hC.prod hK).exists_bound_of_continuousOn (hJ.continuousOn.mono hCKW)
  refine ⟨δ, hδ, fun ι l p u z z₀ r hp hu hCR huK hInt hz hblow ε hε hεr ↦ ?_⟩
  -- A small-energy disk of radius `ε / 2` bounds `‖∂ₛu‖` at its centre by `B`, and then the
  -- Cauchy--Riemann equation bounds `‖du‖` there by `(1 + max a 0) * B`.
  set B := 1 + 8 * δ / (Real.pi * (ε / 2) ^ 2)
  filter_upwards [hz.eventually (ball_mem_nhds z₀ (half_pos hε)),
    hblow.eventually_gt_atTop ((1 + max a 0) * B)] with i hzi hbig
  by_contra! hE
  have hsub : closedBall (z i) (ε / 2) ⊆ ball z₀ ε :=
    closedBall_subset_ball' (by linarith [mem_ball.mp hzi])
  have hsub' : ball (z i) (ε / 2) ⊆ ball z₀ ε := ball_subset_closedBall.trans hsub
  have hεr' : ball z₀ ε ⊆ ball z₀ r := ball_subset_ball hεr
  have hzr : z i ∈ ball z₀ r := hεr' (hsub (mem_closedBall_self (half_pos hε).le))
  have hDu : ContinuousOn (fderiv ℝ (u i)) (ball z₀ r) :=
    ((hu i).fderiv_of_isOpen isOpen_ball (m := 2) (by norm_num)).continuousOn
  have hmono : ∫ y in ball (z i) (ε / 2), ‖fderiv ℝ (u i) y 1‖ ^ 2 ≤
      ∫ y in ball z₀ ε, ‖fderiv ℝ (u i) y 1‖ ^ 2 :=
    setIntegral_mono_set ((hInt i).mono_set hεr')
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub')
  have h := hmean (hp i) (half_pos hε).le ((hu i).mono (hsub'.trans hεr'))
    ((hDu.mono (hsub.trans hεr')).clm_apply continuousOn_const)
    (fun y hy ↦ hCR i y (hεr' (hsub' hy))) (fun y hy ↦ huK i (hεr' (hsub' hy)))
    (hmono.trans_lt hE)
  have hpi : 0 < Real.pi * (ε / 2) ^ 2 := by positivity
  have hsq : ‖fderiv ℝ (u i) (z i) 1‖ ^ 2 ≤ 8 * δ / (Real.pi * (ε / 2) ^ 2) := by
    rw [le_div_iff₀ hpi]
    nlinarith
  have hreal : ‖fderiv ℝ (u i) (z i) 1‖ ≤ B := by
    nlinarith [sq_nonneg (‖fderiv ℝ (u i) (z i) 1‖ - 1)]
  have hop : ‖fderiv ℝ (u i) (z i)‖ ≤ (1 + max a 0) * B :=
    (fderiv ℝ (u i) (z i)).norm_le_of_apply_I_eq (hCR i (z i) hzr)
      ((ha (p i, u i (z i)) ⟨hp i, huK i hzr⟩).trans (le_max_left _ _)) hreal
  linarith

end Parametric

/-- *Energy quantization for {lean}`J`-holomorphic planes.* Let {lean}`J` be $`C^2` on an open set
{lean}`W` containing a compact set {lean}`K`, with $`J(x)^2 = -1` on {lean}`K`. There is a threshold
$`\delta > 0` such that every nonconstant $`C^3` solution $`u : \mathbb{C} \to V` of
$`\partial_t u = J(u)\,\partial_s u` with image in {lean}`K` and integrable energy density has
energy $`\int \|\partial_s u\|^2 \ge \delta`. -/
theorem exists_pos_forall_le_integral_norm_fderiv_one_sq_of_ne
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) :
    ∃ δ > 0, ∀ ⦃u : ℂ → V⦄, ContDiff ℝ 3 u →
      (∀ z, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) → range u ⊆ K →
      Integrable (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) → ∀ ⦃z w : ℂ⦄, u z ≠ u w →
      δ ≤ ∫ y, ‖fderiv ℝ u y 1‖ ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_le_integral_norm_fderiv_one_sq_of_ne_parametric
    (J := fun (_ : Unit) ↦ J) (hW.preimage continuous_snd)
    (hJ.comp contDiffOn_snd fun _ hq ↦ hq) isCompact_univ hK (fun q hq ↦ hKW hq.2)
    fun _ _ ↦ hJsq
  exact ⟨δ, hδ, h (mem_univ ())⟩

/-- *Energy concentration at blow-up points.* Let {lean}`J` be $`C^2` on an open set {lean}`W`
containing a compact set {lean}`K`, with $`J(x)^2 = -1` on {lean}`K`. There is a threshold
$`\delta > 0` with the following property. Let $`u_i` be a family of $`C^3` solutions of
$`\partial_t u = J(u)\,\partial_s u` on a disk $`B_r(z_0)`, with image in {lean}`K` and integrable
energy density, and let $`z_i \to z_0` be points at which the differentials blow up,
$`\|du_i(z_i)\| \to \infty`. Then for every $`0 < \varepsilon \le r`, eventually
$`\int_{B_\varepsilon(z_0)} \|\partial_s u_i\|^2 \ge \delta`. -/
theorem exists_pos_forall_eventually_le_setIntegral_norm_fderiv_one_sq_ball
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃u : ι → ℂ → V⦄ ⦃z : ι → ℂ⦄ ⦃z₀ : ℂ⦄ ⦃r : ℝ⦄,
      (∀ i, ContDiffOn ℝ 3 (u i) (ball z₀ r)) →
      (∀ i, ∀ y ∈ ball z₀ r, fderiv ℝ (u i) y I = J (u i y) (fderiv ℝ (u i) y 1)) →
      (∀ i, MapsTo (u i) (ball z₀ r) K) →
      (∀ i, IntegrableOn (fun y ↦ ‖fderiv ℝ (u i) y 1‖ ^ 2) (ball z₀ r)) →
      Tendsto z l (𝓝 z₀) → Tendsto (fun i ↦ ‖fderiv ℝ (u i) (z i)‖) l atTop →
      ∀ ε, 0 < ε → ε ≤ r → ∀ᶠ i in l, δ ≤ ∫ y in ball z₀ ε, ‖fderiv ℝ (u i) y 1‖ ^ 2 := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_eventually_le_setIntegral_norm_fderiv_one_sq_ball_parametric
    (J := fun (_ : Unit) ↦ J) (hW.preimage continuous_snd)
    (hJ.comp contDiffOn_snd fun _ hq ↦ hq) isCompact_univ hK (fun q hq ↦ hKW hq.2)
    fun _ _ ↦ hJsq
  exact ⟨δ, hδ, fun ι l u z z₀ r hu hCR huK hInt hz hblow ↦
    h (p := fun _ ↦ ()) (fun _ ↦ mem_univ ()) hu hCR huK hInt hz hblow⟩

end TauCeti
