/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.RegularizationScheme
public import TauCeti.Analysis.InverseProblems.Tikhonov.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tikhonov regularization is a regularization scheme

For a bounded operator $`K \colon X \to Y`, a continuous $`\mathbb{k}`-linear map between Hilbert
spaces, the Tikhonov operators $`R_{\alpha} = (\alpha I + K^* K)^{-1} K^*` form a regularization
scheme as $`\alpha \to 0^+`: $`R_{\alpha} y \to K^{\dagger} y` for every $`y` in the domain of the
generalized inverse $`K^{\dagger}`. Neither injectivity nor compactness of $`K` is assumed.

The exact-data error $`R_{\alpha} K x - x` has norm at most $`\|x\|`, and at most
$`\sqrt{\alpha} \|z\| / 2` when $`x = K^* z` ({name}`ContinuousLinearMap.norm_tikhonov_sub_le_norm`
and {name}`ContinuousLinearMap.norm_tikhonov_sub_le_of_adjoint_eq`, in
{module}`TauCeti.Analysis.InverseProblems.Tikhonov.Basic`). Since the range of $`K^*` is dense in
$`(\ker K)^{\perp}`, the error tends to $`0` for every $`x \in (\ker K)^{\perp}`. With the bound
$`\|R_{\alpha}\| \le 1 / (2 \sqrt{\alpha})`, an a priori choice $`\alpha(\delta) \to 0^+` with
$`\delta^2 / \alpha(\delta) \to 0` is regular.

## Main statements

* {forward}`TauCeti.tendsto_tikhonov_apply`: $`R_{\alpha} K x \to x` as $`\alpha \to 0^+`, for
  $`x \in (\ker K)^{\perp}`.
* {forward}`TauCeti.isRegularizationScheme_tikhonov`: $`\alpha \mapsto R_{\alpha}` is a
  regularization scheme as $`\alpha \to 0^+`.
* {forward}`TauCeti.isRegularParameterChoice_tikhonov`: an a priori choice $`\alpha(\delta) > 0`
  with $`\alpha(\delta) \to 0` and $`\delta^2 / \alpha(\delta) \to 0` is regular.

## References

* H. W. Engl, M. Hanke, A. Neubauer, _Regularization of Inverse Problems_, Kluwer, 1996:
  Theorem 4.1, p. 72, (5.1), p. 117, and Theorem 5.2, p. 118.
* R. Kress, _Linear Integral Equations_, 3rd ed., Springer, 2014: Theorem 16.5, p. 325.
-/

public section

open ContinuousLinearMap Filter Topology

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

namespace TauCeti

variable {K : X →L[𝕜] Y}

/-- *Convergence for exact data.* For every {lean}`x` orthogonal to the kernel of {lean}`K`,
$`R_{\alpha} K x \to x` as $`\alpha \to 0^+`. -/
theorem tendsto_tikhonov_apply {x : X} (hx : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) :
    Tendsto (fun α ↦ tikhonov K α (K x)) (𝓝[>] 0) (𝓝 x) := by
  rw [K.orthogonal_ker, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff] at hx
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- Approximate `x` by `K* z`, for which the error is at most `√α ‖z‖ / 2`.
  obtain ⟨_, hv, hz⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.1 hv
  rw [dist_eq_norm, ContinuousLinearMap.coe_coe] at hz
  have hlim : Tendsto (fun α : ℝ ↦ √α * ‖z‖ / 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun α : ℝ ↦ √α * ‖z‖ / 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually_lt_const (half_pos hε), self_mem_nhdsWithin] with α hα hα0
  have h1 := K.norm_tikhonov_sub_le_norm (le_of_lt hα0) (x - adjoint K z)
  have h2 := K.norm_tikhonov_sub_le_of_adjoint_eq hα0 (rfl : adjoint K z = adjoint K z)
  have hsplit : tikhonov K α (K x) - x =
      (tikhonov K α (K (x - adjoint K z)) - (x - adjoint K z)) +
        (tikhonov K α (K (adjoint K z)) - adjoint K z) := by
    rw [map_sub, map_sub]
    abel
  rw [dist_eq_norm, hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

variable (K) in
/-- *Tikhonov regularization is a regularization scheme*: for every bounded operator {lean}`K`,
$`R_{\alpha} y \to K^{\dagger} y` as $`\alpha \to 0^+` for every {lean}`y` in the domain of the
generalized inverse $`K^{\dagger}`. -/
theorem isRegularizationScheme_tikhonov :
    IsRegularizationScheme K (tikhonov K) (𝓝[>] 0) := by
  refine isRegularizationScheme_iff_forall_mem_orthogonal.2
    ⟨fun x hx ↦ tendsto_tikhonov_apply hx, fun z hz ↦ ?_⟩
  -- `R_α` vanishes on `(range K)ᗮ = ker K*`.
  have hz' : adjoint K z = 0 := by
    rw [K.orthogonal_range] at hz
    exact LinearMap.mem_ker.1 hz
  simp [tikhonov_def, hz']

variable (K) in
/-- *A priori parameter choice for Tikhonov regularization.* If $`\alpha(\delta) > 0` for small
$`\delta > 0`, $`\alpha(\delta) \to 0` and $`\delta^2 / \alpha(\delta) \to 0` as $`\delta \to 0^+`,
then the choice $`(\delta, y^{\delta}) \mapsto \alpha(\delta)` is regular. -/
theorem isRegularParameterChoice_tikhonov (α : ℝ → ℝ) (hpos : ∀ᶠ δ in 𝓝[>] 0, 0 < α δ)
    (h0 : Tendsto α (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto (fun δ ↦ δ ^ 2 / α δ) (𝓝[>] 0) (𝓝 0)) :
    IsRegularParameterChoice K (tikhonov K) (fun δ _ ↦ α δ) := by
  refine (isRegularizationScheme_tikhonov K).isRegularParameterChoice α
    (tendsto_nhdsWithin_iff.2 ⟨h0, hpos⟩) ?_
  -- The propagated noise is at most `δ / (2 √α(δ)) = √(δ² / α(δ)) / 2`.
  have hlim : Tendsto (fun δ ↦ √(δ ^ 2 / α δ) / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.sqrt.div_const 2
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_nonneg (le_of_lt hδ) (norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, hpos] with δ hδ hα
    have hδ' : 0 ≤ δ := le_of_lt hδ
    refine (mul_le_mul_of_nonneg_left (norm_tikhonov_le K hα).2 hδ').trans_eq ?_
    rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ']
    ring

end TauCeti
