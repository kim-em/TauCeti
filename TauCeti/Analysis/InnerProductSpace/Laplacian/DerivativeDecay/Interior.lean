/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.DerivativeDecay
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior decay of solutions of $`\Delta \ell = \kappa (\exp \ell - 1)` and of their gradients

Let $`\mathcal{l}` solve the scalar equation $`\Delta \ell = \kappa (\exp \ell - 1)` on a ball
$`B(z, R)` of a finite-dimensional real inner product space $`E` of dimension $`n`, with
$`\kappa \exp \mathcal{l} \ge c^2` there. For the logarithmic modulus $`\ell = \log |\alpha|^2` of a
vortex this is the region where $`|\alpha|^2` stays above $`c^2 / \kappa`. This file proves that the
gradient of $`\mathcal{l}` is exponentially small at the centre: for every rate $`0 \le k < c`, if
$`\|D\ell\| \le L` on the ball, then

$`\|D\ell(z)\| \le 2 L \exp(-k (R - n c / (c^2 - k^2)))`

({forward}`TauCeti.norm_fderiv_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one`). Only the $`C^2`
regularity of $`\mathcal{l}` on the ball is used.

*Two solutions.* The difference $`u = \mathcal{l}_1 - \mathcal{l}_2` of two solutions solves
$`\Delta u = V u`, where $`V` is the difference quotient of $`\kappa \exp` between the values of
$`\mathcal{l}_1` and $`\mathcal{l}_2`
({name}`TauCeti.exists_forall_le_and_mul_sub_eq_mul_exp_sub_exp`). It lies between the values of
$`\kappa \exp \mathcal{l}_i`, so $`V \ge c^2`, and $`u` and $`-u` are subsolutions of
$`-\Delta + V`. The interior decay estimate for such subsolutions
({name}`TauCeti.le_two_mul_mul_exp_of_mul_le_laplacian`) bounds $`|u|` at the centre by twice its
supremum on the boundary sphere times $`\exp (-k (R - n c / (c^2 - k^2)))`
({forward}`TauCeti.abs_sub_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one`). This is the interior
counterpart of the comparison outside a ball,
{name}`TauCeti.abs_sub_le_mul_exp_of_laplacian_eq_exp_sub_one`.

*The gradient.* For a translation $`t v`, the translate $`\ell(\cdot + t v)` solves the same
equation on the ball $`B(z, R - 2 t \|v\|)`, and on its boundary sphere it differs from
$`\mathcal{l}` by at most $`L t \|v\|`, by the mean value inequality. The comparison of the two
solutions bounds the difference quotient $`(\ell(z + t v) - \ell(z)) / t` at the centre, and letting
$`t \to 0` bounds $`D\ell(z)\, v`. This is the method of difference quotients, as in the exterior
estimate of
{name (scope := "TauCeti.Analysis.PDE.Vortex.DerivativeDecay")}`TauCeti.Vortex.exists_eventually_norm_fderiv_log_normSq_le_mul_exp`,
and needs neither a third derivative of $`\mathcal{l}` nor a commutation of $`\Delta` with
derivatives.

## Main results

* {forward}`TauCeti.abs_sub_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one`: two solutions of
  $`\Delta \ell = \kappa (\exp \ell - 1)` on a ball, within $`M` of each other on its boundary
  sphere, are within $`2 M \exp (-k (R - n c / (c^2 - k^2)))` of each other at its centre.
* {forward}`TauCeti.norm_fderiv_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one`: the gradient of a
  solution is exponentially small at the centre of the ball.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Springer, Chapter 3 (comparison with barriers) and §7.11 (difference quotients).
-/

public section

noncomputable section

namespace TauCeti

open Filter Metric Set Topology InnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- One side of {forward}`TauCeti.abs_sub_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one`. -/
private theorem sub_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one {ℓ₁ ℓ₂ : E → ℝ}
    {κ R c k M : ℝ} {z : E} (hR : 0 ≤ R) (hk : 0 ≤ k) (hkc : k < c) (hM : 0 ≤ M)
    (hcont₁ : ContinuousOn ℓ₁ (closedBall z R)) (hcont₂ : ContinuousOn ℓ₂ (closedBall z R))
    (h₁ : ∀ x ∈ ball z R, ContDiffAt ℝ 2 ℓ₁ x) (h₂ : ∀ x ∈ ball z R, ContDiffAt ℝ 2 ℓ₂ x)
    (hΔ₁ : ∀ x ∈ ball z R, Δ ℓ₁ x = κ * (Real.exp (ℓ₁ x) - 1))
    (hΔ₂ : ∀ x ∈ ball z R, Δ ℓ₂ x = κ * (Real.exp (ℓ₂ x) - 1))
    (hc₁ : ∀ x ∈ ball z R, c ^ 2 ≤ κ * Real.exp (ℓ₁ x))
    (hc₂ : ∀ x ∈ ball z R, c ^ 2 ≤ κ * Real.exp (ℓ₂ x))
    (hbd : ∀ x ∈ sphere z R, ℓ₁ x - ℓ₂ x ≤ M) :
    ℓ₁ z - ℓ₂ z ≤
      2 * M * Real.exp (-(k * (R - Module.finrank ℝ E * c / (c ^ 2 - k ^ 2)))) := by
  -- `Δ (ℓ₁ - ℓ₂) = V (ℓ₁ - ℓ₂)` for the difference quotient `V ≥ c²` of `κ exp`.
  obtain ⟨V, hV⟩ := exists_forall_le_and_mul_sub_eq_mul_exp_sub_exp hc₁ hc₂
  refine le_two_mul_mul_exp_of_mul_le_laplacian (u := ℓ₁ - ℓ₂) (V := V) hR hk hkc hM
    (hcont₁.sub hcont₂) (fun x hx ↦ (h₁ x hx).sub (h₂ x hx)) (fun x hx ↦ (hV x hx).1)
    (fun x hx ↦ ?_) hbd
  rw [laplacian_sub_eq_of_laplacian_eq_exp_sub_one (h₁ x hx) (h₂ x hx) (hΔ₁ x hx) (hΔ₂ x hx),
    Pi.sub_apply, (hV x hx).2]

/-- *Comparison of two solutions of $`\Delta \ell = \kappa (\exp \ell - 1)` inside a ball.* Let
{lean}`ℓ₁` and {lean}`ℓ₂` be continuous on the closed ball of radius $`R \ge 0` about {lean}`z` and
$`C^2` solutions of $`\Delta \ell = \kappa (\exp \ell - 1)` on the open ball, with
$`\kappa \exp \mathcal{l}_i \ge c^2` there. If $`|\mathcal{l}_1 - \mathcal{l}_2| \le M` on the
boundary sphere, then for every rate $`0 \le k < c`, at the centre

$`|\mathcal{l}_1 z - \mathcal{l}_2 z| \le 2 M \exp (-k (R - n c / (c^2 - k^2)))`,  $`n = \dim E`.

This is the interior counterpart of {name}`TauCeti.abs_sub_le_mul_exp_of_laplacian_eq_exp_sub_one`.
-/
theorem abs_sub_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one {ℓ₁ ℓ₂ : E → ℝ}
    {κ R c k M : ℝ} {z : E} (hR : 0 ≤ R) (hk : 0 ≤ k) (hkc : k < c)
    (hcont₁ : ContinuousOn ℓ₁ (closedBall z R)) (hcont₂ : ContinuousOn ℓ₂ (closedBall z R))
    (h₁ : ∀ x ∈ ball z R, ContDiffAt ℝ 2 ℓ₁ x) (h₂ : ∀ x ∈ ball z R, ContDiffAt ℝ 2 ℓ₂ x)
    (hΔ₁ : ∀ x ∈ ball z R, Δ ℓ₁ x = κ * (Real.exp (ℓ₁ x) - 1))
    (hΔ₂ : ∀ x ∈ ball z R, Δ ℓ₂ x = κ * (Real.exp (ℓ₂ x) - 1))
    (hc₁ : ∀ x ∈ ball z R, c ^ 2 ≤ κ * Real.exp (ℓ₁ x))
    (hc₂ : ∀ x ∈ ball z R, c ^ 2 ≤ κ * Real.exp (ℓ₂ x))
    (hbd : ∀ x ∈ sphere z R, |ℓ₁ x - ℓ₂ x| ≤ M) :
    |ℓ₁ z - ℓ₂ z| ≤
      2 * M * Real.exp (-(k * (R - Module.finrank ℝ E * c / (c ^ 2 - k ^ 2)))) := by
  obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (x := z)).2 hR
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbd y hy)
  refine abs_le.2 ⟨?_, sub_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one hR hk hkc hM hcont₁
    hcont₂ h₁ h₂ hΔ₁ hΔ₂ hc₁ hc₂ fun x hx ↦ (le_abs_self _).trans (hbd x hx)⟩
  have h := sub_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one hR hk hkc hM hcont₂ hcont₁ h₂ h₁
    hΔ₂ hΔ₁ hc₂ hc₁ fun x hx ↦ (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hbd x hx))
  linarith

/-- *A solution and its translate.* Under the hypotheses of
{forward}`TauCeti.norm_fderiv_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one`, for $`v \ne 0` and
$`t > 0` with $`2 t \|v\| < R`, the translate $`\ell(\cdot + t v)` solves the same equation on the
ball of radius $`R - 2 t \|v\|` about {lean}`z`, and differs from {lean}`ℓ` by at most $`L t \|v\|`
on its boundary sphere, so
$`|\mathcal{l} (z + t v) - \mathcal{l} z| \le 2 L t \|v\| \exp (-k (R - 2 t \|v\| - n c / (c^2 - k^2)))`.
-/
private theorem abs_sub_le_two_mul_mul_exp_of_add_smul {ℓ : E → ℝ} {κ R c k L t : ℝ} {z v : E}
    (hk : 0 ≤ k) (hkc : k < c) (hℓ : ∀ x ∈ ball z R, ContDiffAt ℝ 2 ℓ x)
    (hΔ : ∀ x ∈ ball z R, Δ ℓ x = κ * (Real.exp (ℓ x) - 1))
    (hc : ∀ x ∈ ball z R, c ^ 2 ≤ κ * Real.exp (ℓ x))
    (hL : ∀ x ∈ ball z R, ‖fderiv ℝ ℓ x‖ ≤ L) (hv : v ≠ 0) (ht₀ : 0 < t) (hts : 2 * t * ‖v‖ < R) :
    |ℓ (z + t • v) - ℓ z| ≤ 2 * (L * (t * ‖v‖)) *
      Real.exp (-(k * (R - 2 * t * ‖v‖ - Module.finrank ℝ E * c / (c ^ 2 - k ^ 2)))) := by
  have htv : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht₀.le]
  have htv₀ : 0 < t * ‖v‖ := mul_pos ht₀ (norm_pos_iff.2 hv)
  -- Both `x` and `x + t v` lie in the ball of radius `R` for `x` in the smaller closed ball.
  have hmem (x : E) (hx : x ∈ closedBall z (R - 2 * t * ‖v‖)) : x ∈ ball z R := by
    rw [mem_closedBall] at hx
    rw [mem_ball]
    nlinarith
  have hmem' (x : E) (hx : x ∈ closedBall z (R - 2 * t * ‖v‖)) : x + t • v ∈ ball z R := by
    rw [mem_closedBall] at hx
    rw [mem_ball]
    calc dist (x + t • v) z ≤ dist x z + ‖t • v‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
          exact norm_add_le _ _
      _ < R := by nlinarith
  have hℓt (x : E) (hx : x ∈ closedBall z (R - 2 * t * ‖v‖)) :
      ContDiffAt ℝ 2 (fun y ↦ ℓ (y + t • v)) x :=
    (hℓ _ (hmem' x hx)).comp x (contDiffAt_id.add contDiffAt_const)
  have hd : ∀ x ∈ ball z R, DifferentiableAt ℝ ℓ x := fun x hx ↦
    (hℓ x hx).differentiableAt (by norm_num)
  have h := abs_sub_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one (ℓ₁ := fun y ↦ ℓ (y + t • v))
    (ℓ₂ := ℓ) (z := z) (M := L * (t * ‖v‖)) (by linarith) hk hkc
    (fun x hx ↦ (hℓt x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hℓ x (hmem x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hℓt x (ball_subset_closedBall hx))
    (fun x hx ↦ hℓ x (hmem x (ball_subset_closedBall hx)))
    (fun x hx ↦ by
      rw [congrFun (laplacian_comp_add_right ℓ (t • v)) x]
      exact hΔ _ (hmem' x (ball_subset_closedBall hx)))
    (fun x hx ↦ hΔ x (hmem x (ball_subset_closedBall hx)))
    (fun x hx ↦ hc _ (hmem' x (ball_subset_closedBall hx)))
    (fun x hx ↦ hc x (hmem x (ball_subset_closedBall hx)))
    (fun x hx ↦ by
      -- The mean value inequality on the segment from `x` to `x + t v`, inside the ball.
      have hmv := (convex_ball z R).norm_image_sub_le_of_norm_fderiv_le hd hL
        (hmem x (sphere_subset_closedBall hx)) (hmem' x (sphere_subset_closedBall hx))
      rwa [add_sub_cancel_left, htv, Real.norm_eq_abs] at hmv)
  simpa [sub_sub] using h

/-- *Interior decay of the gradient of a solution of $`\Delta \ell = \kappa (\exp \ell - 1)`.* Let
{lean}`ℓ` be a $`C^2` solution of $`\Delta \ell = \kappa (\exp \ell - 1)` on the open ball of radius
$`R > 0` about {lean}`z`, with $`\kappa \exp \mathcal{l} \ge c^2` and $`\|D\ell\| \le L` there. Then
for every rate $`0 \le k < c`, at the centre

$`\|D\ell(z)\| \le 2 L \exp(-k (R - n c / (c^2 - k^2)))`,  $`n = \dim E`.

The difference quotients $`(\ell(z + t v) - \ell(z)) / t` are bounded by the comparison of {lean}`ℓ`
with its translates, and tend to $`D\ell(z)\, v` as $`t \to 0^+`. -/
theorem norm_fderiv_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one {ℓ : E → ℝ}
    {κ R c k L : ℝ} {z : E} (hR : 0 < R) (hk : 0 ≤ k) (hkc : k < c)
    (hℓ : ∀ x ∈ ball z R, ContDiffAt ℝ 2 ℓ x)
    (hΔ : ∀ x ∈ ball z R, Δ ℓ x = κ * (Real.exp (ℓ x) - 1))
    (hc : ∀ x ∈ ball z R, c ^ 2 ≤ κ * Real.exp (ℓ x))
    (hL : ∀ x ∈ ball z R, ‖fderiv ℝ ℓ x‖ ≤ L) :
    ‖fderiv ℝ ℓ z‖ ≤
      2 * L * Real.exp (-(k * (R - Module.finrank ℝ E * c / (c ^ 2 - k ^ 2)))) := by
  set A := Module.finrank ℝ E * c / (c ^ 2 - k ^ 2)
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL z (mem_ball_self hR))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hderiv : HasDerivAt (fun t : ℝ ↦ ℓ (z + t • v)) (fderiv ℝ ℓ z v) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    simp only [id_eq, one_smul] at h
    exact ((hℓ z (mem_ball_self hR)).differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) h (by simp)
  -- The difference quotients tend to `Dℓ(z) v`, and their bounds to `2 L ‖v‖ exp (-k (R - A))`.
  have hslope : Tendsto (fun t : ℝ ↦ |(ℓ (z + t • v) - ℓ z) / t|) (𝓝[>] 0)
      (𝓝 |fderiv ℝ ℓ z v|) := by
    have h := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
      (nhdsWithin_mono _ fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ (ne_of_gt ht : t ≠ 0))
    refine (continuous_abs.tendsto _).comp (h.congr fun t ↦ ?_)
    rw [slope_def_field]
    simp
  have hbound : Tendsto (fun t : ℝ ↦ 2 * (L * ‖v‖) * Real.exp (-(k * (R - 2 * t * ‖v‖ - A))))
      (𝓝[>] 0) (𝓝 (2 * (L * ‖v‖) * Real.exp (-(k * (R - A))))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hc : Continuous fun t : ℝ ↦ 2 * (L * ‖v‖) * Real.exp (-(k * (R - 2 * t * ‖v‖ - A))) := by
      fun_prop
    simpa using hc.tendsto 0
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |(ℓ (z + t • v) - ℓ z) / t| ≤
      2 * (L * ‖v‖) * Real.exp (-(k * (R - 2 * t * ‖v‖ - A))) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R / (2 * ‖v‖) by positivity)] with t ht
    have hts : 2 * t * ‖v‖ < R := by
      have := ht.2
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    rw [abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
    calc |ℓ (z + t • v) - ℓ z|
        ≤ 2 * (L * (t * ‖v‖)) * Real.exp (-(k * (R - 2 * t * ‖v‖ - A))) :=
          abs_sub_le_two_mul_mul_exp_of_add_smul hk hkc hℓ hΔ hc hL hv ht.1 hts
      _ = _ := by ring
  have h := le_of_tendsto_of_tendsto hslope hbound hev
  rw [Real.norm_eq_abs]
  linarith

end TauCeti
