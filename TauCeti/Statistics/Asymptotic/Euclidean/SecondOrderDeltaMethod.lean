/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.IsLittleO
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import scripts.DocRoles

set_option doc.verso true

/-!
# The second-order delta method

Let $`T_i` be statistics with values in a real normed space $`E`, and let $`r_i \to \infty` be rates
with $`r_i (T_i - \theta) \to Z` in distribution. The first-order delta method gives the limit law
$`Dg(\theta) Z` of $`r_i (g(T_i) - g(\theta))` for a map $`g` differentiable at $`\theta`. When
$`Dg(\theta) = 0` that limit is degenerate, and the right scale is $`r_i^2`: if $`g` is
differentiable near $`\theta` and its derivative has derivative $`D_2` at $`\theta`, then
$`r_i^2 (g(T_i) - g(\theta)) \to \tfrac{1}{2} D_2(Z, Z)` in distribution.

The proof expands $`g` to second order at $`\theta` with Peano remainder
({name}`TauCeti.isLittleO_sub_taylor_two_of_hasFDerivAt`). Since $`r_i (T_i - \theta)` converges in
distribution it is bounded in probability
({name}`MeasureTheory.TendstoInDistribution.exists_measure_nnnorm_ge_le`), so the rescaled remainder
tends to $`0` in probability ({name}`TauCeti.tendstoInMeasure_pow_smul_of_isLittleO`).
The quadratic term converges by the continuous mapping theorem, and Slutsky's lemma
({name}`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`) concludes.

A typical use is a statistic $`g(M_n)` of a sample mean $`M_n` whose gradient vanishes at the
true mean, such as $`n M_n^2` at mean $`0`, whose limit is a multiple of a chi-squared law.

## Main results

* {forward}`TauCeti.tendstoInDistribution_sq_smul_sub_of_fderiv_eq_zero`: the second-order delta
  method for rates $`r_i \to \infty` along a countably generated filter.
* {forward}`TauCeti.tendstoInDistribution_second_order_delta_method`: the case $`r_n = \sqrt{n}`, in
  which $`n (g(T_n) - g(\theta)) \to \tfrac{1}{2} D_2(Z, Z)`.

## References

* A. W. van der Vaart, _Asymptotic Statistics_, Cambridge University Press, 1998, Theorem 3.1
  and Section 3.4.
-/

public section

open Filter MeasureTheory Asymptotics
open scoped Topology

namespace TauCeti

variable {ι Ω Ω' E F : Type*} {l : Filter ι} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [MeasurableSpace E]
  [OpensMeasurableSpace E] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- *The second-order delta method.* Let $`r_i \to \infty` along a countably generated filter, and
let $`r_i (T_i - \theta) \to Z` in distribution. If {lean}`g` is differentiable near {lean}`θ` with
$`Dg(\theta) = 0`, and its derivative has derivative {lean}`D₂` at {lean}`θ`, then
$`r_i^2 (g(T_i) - g(\theta)) \to \tfrac{1}{2} D_2(Z, Z)` in distribution. -/
theorem tendstoInDistribution_sq_smul_sub_of_fderiv_eq_zero [l.IsCountablyGenerated]
    {r : ι → ℝ} (hr : Tendsto r l atTop) {T : ι → Ω → E} {θ : E} {Z : Ω' → E} {g : E → F}
    (hgT : ∀ i, AEMeasurable (fun ω ↦ g (T i ω)) μ)
    (hdiff : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ g x) (h0 : fderiv ℝ g θ = 0)
    {D₂ : E →L[ℝ] E →L[ℝ] F} (hD₂ : HasFDerivAt (fderiv ℝ g) D₂ θ)
    (hlim : TendstoInDistribution (fun i ω ↦ r i • (T i ω - θ)) l Z (fun _ ↦ μ) μ') :
    TendstoInDistribution (fun i ω ↦ r i ^ 2 • (g (T i ω) - g θ)) l
      (fun ω' ↦ (2 : ℝ)⁻¹ • D₂ (Z ω') (Z ω')) (fun _ ↦ μ) μ' := by
  have hφ := isLittleO_sub_taylor_two_of_hasFDerivAt (hdiff.mono fun x hx ↦ hx.hasFDerivAt) hD₂
  simp only [h0, zero_apply, sub_zero] at hφ
  refine tendstoInDistribution_of_tendstoInMeasure_sub
    (X := fun i ω ↦ (2 : ℝ)⁻¹ • D₂ (r i • (T i ω - θ)) (r i • (T i ω - θ))) _ _
    (hlim.continuous_comp (g := fun z ↦ (2 : ℝ)⁻¹ • D₂ z z) (by fun_prop)) ?_
    fun i ↦ ((hgT i).sub_const _).const_smul _
  have hrem : ((fun i ω ↦ r i ^ 2 • (g (T i ω) - g θ)) -
      fun i ω ↦ (2 : ℝ)⁻¹ • D₂ (r i • (T i ω - θ)) (r i • (T i ω - θ))) =
      fun i ω ↦ r i ^ 2 • (g (T i ω) - g θ - (2 : ℝ)⁻¹ • D₂ (T i ω - θ) (T i ω - θ)) := by
    ext i ω
    simp only [Pi.sub_apply, map_smul, smul_apply]
    module
  rw [hrem]
  exact tendstoInMeasure_pow_smul_of_isLittleO hr hφ fun _ ↦ hlim.exists_measure_nnnorm_ge_le

/-- *The second-order delta method at rate $`\sqrt{n}`.* If $`\sqrt{n} (T_n - \theta) \to Z` in
distribution, {lean}`g` is differentiable near {lean}`θ` with $`Dg(\theta) = 0`, and its derivative
has derivative {lean}`D₂` at {lean}`θ`, then $`n (g(T_n) - g(\theta)) \to \tfrac{1}{2} D_2(Z, Z)` in
distribution. -/
theorem tendstoInDistribution_second_order_delta_method {T : ℕ → Ω → E} {θ : E} {Z : Ω' → E}
    {g : E → F} (hgT : ∀ n, AEMeasurable (fun ω ↦ g (T n ω)) μ)
    (hdiff : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ g x) (h0 : fderiv ℝ g θ = 0)
    {D₂ : E →L[ℝ] E →L[ℝ] F} (hD₂ : HasFDerivAt (fderiv ℝ g) D₂ θ)
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - θ)) atTop Z
      (fun _ ↦ μ) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ) • (g (T n ω) - g θ)) atTop
      (fun ω' ↦ (2 : ℝ)⁻¹ • D₂ (Z ω') (Z ω')) (fun _ ↦ μ) μ' := by
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [Nat.cast_nonneg, Real.sq_sqrt] using
    tendstoInDistribution_sq_smul_sub_of_fderiv_eq_zero hr hgT hdiff h0 hD₂ hlim

end TauCeti
