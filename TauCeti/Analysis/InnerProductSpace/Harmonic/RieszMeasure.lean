/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.OrderZero
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality
import scripts.DocRoles

set_option doc.verso true

/-!
# The Riesz measure of a function with the sub-mean-value property

Let $`E` be a finite-dimensional real inner product space with an additive Haar measure $`\mu`, let
$`\Omega \subseteq E` be open, and let $`u` be locally integrable on $`\Omega` and satisfy the
*sub-mean-value inequality on balls*: for almost every $`x \in \Omega`,

$`u(x) \le \frac{1}{\mu(\operatorname{ball}(x, r))} \int_{\operatorname{ball}(x, r)} u(y) \, d\mu(y)`
for every $`r > 0` with $`\operatorname{closedBall}(x, r) \subseteq \Omega`.

This file proves that the distributional Laplacian of $`u` is nonnegative on $`\Omega`,
$`\int \Delta\varphi \cdot u \, d\mu \ge 0` for every nonnegative test function $`\varphi`, and
hence that it is a positive Radon measure $`\nu` on $`\Omega`, the *Riesz measure* of $`u`:
$`\int \Delta\varphi \cdot u \, d\mu = \int \varphi \, d\nu` for every test function $`\varphi`. A
nonnegative cutoff $`\psi` equal to one on a compact $`K \subseteq \Omega` bounds its mass on $`K`,
$`\nu(K) \le \int \Delta\psi \cdot u \, d\mu \le \|\Delta\psi\|_\infty \int_{\operatorname{tsupport}(\psi)} |u| \, d\mu`.

The hypothesis is the sub-mean-value inequality of subharmonic functions, in the form that holds for
continuous ones and, once they are known to be locally integrable and finite almost everywhere, for
the upper semicontinuous ones with values in $`[-\infty, \infty)` that are not identically
$`-\infty` on a connected $`\Omega` (Demailly, Chapter I, §4). It is stated almost everywhere so
that the null set where the latter are $`-\infty` does not matter.

## The argument

The argument rests on the *second-order expansion of ball integrals*: for $`f` of class $`C^2`
near $`\operatorname{closedBall}(x, r)`, in dimension $`n`,

$`\left|\int_{\operatorname{ball}(x, r)} f - \mu(\operatorname{ball}(x, r)) f(x) - r^2 / (2 (n + 2)) \, \mu(\operatorname{ball}(x, r)) \Delta f(x)\right| \le r^2 / (2 (n + 2)) \, \mu(\operatorname{ball}(x, r)) \sup_{y \in \operatorname{ball}(x, r)} |\Delta f(y) - \Delta f(x)|`
({name}`TauCeti.abs_setIntegral_ball_sub_mul_sub_mul_laplacian_le`).

For a nonnegative test function $`\varphi` and a small radius $`r`, write
$`V = \mu(\operatorname{ball}(0, r))`. The sub-mean-value inequality gives
$`\varphi(y) \left(\int_{\operatorname{ball}(y, r)} u - V u(y)\right) \ge 0` for almost every $`y`.
Integrating and exchanging the order of integration, which is a pairing of a convolution with the
indicator of a ball ({name}`MeasureTheory.integral_mul_setIntegral_ball_eq`),

$`0 \le \int \varphi \left(\int_{\operatorname{ball}(\cdot, r)} u - V u\right) = \int u \left(\int_{\operatorname{ball}(\cdot, r)} \varphi - V \varphi\right)`.

By the expansion applied to $`\varphi`, the right side is $`r^2 V / (2 (n + 2))` times
$`\int u \, \Delta\varphi + O\left(\omega(r) \int_L |u|\right)`, where $`\omega` is the modulus of
continuity of $`\Delta\varphi` and $`L` a compact neighbourhood of the support of $`\varphi` in
$`\Omega`. Dividing by $`r^2 V / (2 (n + 2))` and letting $`r` tend to zero gives
$`\int \Delta\varphi \cdot u \ge 0`. The measure is then the Riesz–Markov–Kakutani representation of
this nonnegative functional ({name}`Distribution.forall_nonneg_iff_exists_regular`).

## Main declarations

* {forward}`TauCeti.integral_laplacian_smul_nonneg_of_le_setAverage_ball`: the distributional
  Laplacian of a locally integrable function with the sub-mean-value property is nonnegative.
* {forward}`TauCeti.exists_regular_forall_integral_laplacian_smul_eq`: it is a regular measure on
  $`\Omega`, the Riesz measure.
* {forward}`TauCeti.measureReal_le_integral_laplacian_smul`: the mass bound of the Riesz measure on
  a compact set by the pairing with a cutoff, which
  {name}`TestFunction.norm_integral_laplacian_smul_le_mul_setIntegral_norm` bounds by $`\int |u|`.

## References

* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter I, §4: Corollary 4.19 for
  the Riesz measure, and the proof of Proposition 4.21 for the mass bound.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The distributional Laplacian -/

/-- If $`V g \le \int_{\operatorname{ball}(\cdot, r)} g` wherever the nonnegative {lean}`φ` is
nonzero, with $`V = \mu(\operatorname{ball}(0, r))`, then exchanging the ball integrals gives
$`0 \le \int g \left(\int_{\operatorname{ball}(\cdot, r)} \varphi - V \varphi\right)`. -/
private lemma integral_mul_setIntegral_ball_sub_nonneg {φ g : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) (hg : Integrable g μ)
    (hgc : HasCompactSupport g) {r : ℝ}
    (hsub : ∀ᵐ x ∂μ, φ x ≠ 0 → μ.real (ball (0 : E) r) * g x ≤ ∫ y in ball x r, g y ∂μ) :
    0 ≤ ∫ x, g x * (∫ y in ball x r, φ y ∂μ - μ.real (ball (0 : E) r) * φ x) ∂μ := by
  set V := μ.real (ball (0 : E) r)
  obtain ⟨Cφ, hCφ⟩ := hφ.bounded_above_of_compact_support hφc
  have hAc := continuous_setIntegral_ball (μ := μ) hφ hφc r
  have hAs := hasCompactSupport_setIntegral_ball (μ := μ) hφc r
  obtain ⟨CA, hCA⟩ := hAc.bounded_above_of_compact_support hAs
  have hφV : Integrable (fun x ↦ φ x * (V * g x)) μ :=
    (hg.const_mul V).bdd_mul hφ.aestronglyMeasurable (.of_forall hCφ)
  have hφB : Integrable (fun x ↦ φ x * ∫ y in ball x r, g y ∂μ) μ :=
    (integrable_setIntegral_ball hg r).bdd_mul hφ.aestronglyMeasurable (.of_forall hCφ)
  have hgA : Integrable (fun x ↦ g x * ∫ y in ball x r, φ y ∂μ) μ := by
    simpa [mul_comm] using hg.bdd_mul hAc.aestronglyMeasurable (.of_forall hCA)
  have hgφ : Integrable (fun x ↦ g x * (V * φ x)) μ := hφV.congr (.of_forall fun x ↦ by ring)
  -- The sub-mean-value inequality, against `φ`.
  have hmono : ∫ x, φ x * (V * g x) ∂μ ≤ ∫ x, φ x * ∫ y in ball x r, g y ∂μ ∂μ := by
    refine integral_mono_ae hφV hφB ?_
    filter_upwards [hsub] with x hx
    by_cases hφx : φ x = 0
    · simp [hφx]
    exact mul_le_mul_of_nonneg_left (hx hφx) (hφ0 x)
  have h1 : ∫ x, φ x * (V * g x) ∂μ = ∫ x, g x * (V * φ x) ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ by ring)
  simp only [mul_sub]
  rw [integral_sub hgA hgφ, ← h1]
  linarith [hmono, integral_mul_setIntegral_ball_eq (μ := μ) hφ hφc hg hgc r]

/-- The core estimate: if {lean}`g` is integrable with compact support and has the sub-mean-value
property on the balls of radius at most {lean}`δ` centred where the nonnegative $`C^2` function
{lean}`φ` of compact support is nonzero, then $`\int g \, \Delta\varphi \ge -\eta \int |g|` for
every $`\eta > 0`. -/
private lemma neg_mul_le_integral_mul_laplacian {φ g : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) (hg : Integrable g μ)
    (hgc : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ)
    (hsub : ∀ r, 0 < r → r ≤ δ →
      ∀ᵐ x ∂μ, φ x ≠ 0 → μ.real (ball (0 : E) r) * g x ≤ ∫ y in ball x r, g y ∂μ)
    {η : ℝ} (hη : 0 < η) :
    -(η * ∫ x, |g x| ∂μ) ≤ ∫ x, g x * Δ φ x ∂μ := by
  have hΔc : Continuous (Δ φ) := hφ.continuous_laplacian
  have hΔs : HasCompactSupport (Δ φ) := hφc.laplacian
  obtain ⟨CΔ, hCΔ⟩ := hΔc.bounded_above_of_compact_support hΔs
  have hgΔ : Integrable (fun x ↦ g x * Δ φ x) μ := by
    simpa [mul_comm] using hg.bdd_mul hΔc.aestronglyMeasurable (.of_forall hCΔ)
  obtain ⟨r₀, hr₀, hΔr₀⟩ :=
    Metric.uniformContinuous_iff.1 (hΔs.uniformContinuous_of_continuous hΔc) η hη
  set r := min r₀ δ
  have hr : 0 < r := lt_min hr₀ hδ
  set V := μ.real (ball (0 : E) r)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne' measure_ball_lt_top.ne
  set c := r ^ 2 / (2 * (Module.finrank ℝ E + 2))
  have hcV : 0 < c * V := mul_pos (by positivity) hV
  set A : E → ℝ := fun t ↦ ∫ x in ball t r, φ x ∂μ
  -- The expansion of the ball integrals of `φ` at every point.
  have hexp (t : E) : |A t - V * φ t - c * V * Δ φ t| ≤ c * V * η := by
    have h := abs_setIntegral_ball_sub_mul_sub_mul_laplacian_le (μ := μ) (x₀ := t) (R := r)
      (η := η) hφ.contDiffOn hφ.continuous.continuousOn fun x hx ↦ by
        rw [← Real.dist_eq]
        exact (hΔr₀ ((mem_ball.1 hx).trans_le (min_le_left _ _))).le
    rwa [Measure.addHaar_real_ball_center] at h
  have hAc := continuous_setIntegral_ball (μ := μ) hφ.continuous hφc r
  have hAs := hasCompactSupport_setIntegral_ball (μ := μ) hφc r
  obtain ⟨CA, hCA⟩ := hAc.bounded_above_of_compact_support hAs
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hd : Continuous fun x ↦ A x - V * φ x := hAc.sub (continuous_const.mul hφ.continuous)
  have hdb (x : E) : ‖A x - V * φ x‖ ≤ CA + ‖V‖ * Cφ := (norm_sub_le _ _).trans
    (add_le_add (hCA x) (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hCφ x) (norm_nonneg _)))
  have hge : Integrable (fun x ↦ g x * (A x - V * φ x)) μ := by
    simpa [mul_comm] using hg.bdd_mul hd.aestronglyMeasurable (.of_forall hdb)
  -- The expansion turns `0 ≤ ∫ g (A - V φ)` into `0 ≤ c V (∫ g Δφ + η ∫ |g|)`.
  have hupper : ∫ x, g x * (A x - V * φ x) ∂μ ≤
      ∫ x, (c * V) * (g x * Δ φ x) + (c * V * η) * |g x| ∂μ := by
    refine integral_mono hge ((hgΔ.const_mul _).add (hg.abs.const_mul _)) fun x ↦ ?_
    have h1 : |g x * (A x - V * φ x - c * V * Δ φ x)| ≤ |g x| * (c * V * η) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hexp x) (abs_nonneg _)
    linear_combination h1 + le_abs_self (g x * (A x - V * φ x - c * V * Δ φ x))
  rw [integral_add (hgΔ.const_mul _) (hg.abs.const_mul _), integral_const_mul,
    integral_const_mul] at hupper
  have hnonneg := integral_mul_setIntegral_ball_sub_nonneg hφ.continuous hφc hφ0 hg hgc
    (hsub r hr (min_le_right _ _))
  have h : 0 ≤ (c * V) * (∫ x, g x * Δ φ x ∂μ + η * ∫ x, |g x| ∂μ) := by
    linarith [hnonneg.trans hupper]
  linarith [(mul_nonneg_iff_of_pos_left hcV).1 h]

/-- *A function with the sub-mean-value property has a nonnegative distributional Laplacian.* Let
{lean}`u` be locally integrable on the open set {lean}`Ω` and, at almost every $`x \in \Omega`, at
most its average over every ball $`\operatorname{ball}(x, r)` whose closure lies in {lean}`Ω`. Then
$`\int \Delta\varphi \cdot u \, d\mu \ge 0` for every nonnegative test function {lean}`φ` on
{lean}`Ω`. -/
theorem integral_laplacian_smul_nonneg_of_le_setAverage_ball {Ω : Opens E} {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ)
    (hsub : ∀ᵐ x ∂μ, x ∈ Ω → ∀ r, 0 < r → closedBall x r ⊆ Ω → u x ≤ ⨍ y in ball x r, u y ∂μ)
    {φ : 𝓓(Ω, ℝ)} (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x, Δ (φ : E → ℝ) x • u x ∂μ := by
  set K := tsupport (φ : E → ℝ)
  obtain ⟨δ, hδ, hδΩ⟩ :=
    φ.hasCompactSupport.isCompact.exists_cthickening_subset_open Ω.isOpen φ.tsupport_subset
  set L := cthickening δ K
  have hL : IsCompact L := φ.hasCompactSupport.isCompact.cthickening
  -- Only the values of `u` on the compact neighbourhood `L` of the support of `φ` enter.
  set g := L.indicator u
  have hg : Integrable g μ := (hu.integrableOn_compact_subset hδΩ hL).integrable_indicator
    hL.measurableSet
  have hgc : HasCompactSupport g := HasCompactSupport.intro hL fun x hx ↦ indicator_of_notMem hx _
  have hgK {x : E} (hx : x ∈ K) : g x = u x := indicator_of_mem (self_subset_cthickening _ hx) _
  have hpair : ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, g x * Δ (φ : E → ℝ) x ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp [hgK hx, mul_comm]
    · simp [laplacian_of_notMem_tsupport hx]
  -- The sub-mean-value inequality for `g` on the balls of radius at most `δ` about `tsupport φ`.
  have hsub' (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ) :
      ∀ᵐ x ∂μ, φ x ≠ 0 → μ.real (ball (0 : E) r) * g x ≤ ∫ y in ball x r, g y ∂μ := by
    filter_upwards [hsub] with x hx hφx
    have hxK : x ∈ K := subset_tsupport _ hφx
    have hball : closedBall x r ⊆ L :=
      (closedBall_subset_cthickening hxK r).trans (cthickening_mono hrδ K)
    have hle := hx (hδΩ (self_subset_cthickening _ hxK)) r hr (hball.trans hδΩ)
    have hV : 0 < μ.real (ball (0 : E) r) :=
      ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne' measure_ball_lt_top.ne
    rw [setAverage_eq, smul_eq_mul, Measure.addHaar_real_ball_center, le_inv_mul_iff₀ hV] at hle
    rw [hgK hxK, setIntegral_congr_fun measurableSet_ball fun y hy ↦
      indicator_of_mem (hball (ball_subset_closedBall hy)) _]
    exact hle
  -- Letting `η` tend to zero in `-η ∫ |g| ≤ ∫ g Δφ`.
  have hlim : Tendsto (fun η : ℝ ↦ -(η * ∫ x, |g x| ∂μ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun η : ℝ ↦ -(η * ∫ x, |g x| ∂μ)) (𝓝 0) (𝓝 (-(0 * ∫ x, |g x| ∂μ))) :=
      ((continuous_id.mul continuous_const).neg).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  rw [hpair]
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη ↦
    neg_mul_le_integral_mul_laplacian (φ.contDiff.of_le (by simp)) φ.hasCompactSupport hφ hg hgc
      hδ hsub' hη)

/-! ### The Riesz measure -/

/-- *The Riesz measure of a function with the sub-mean-value property.* Let {lean}`u` be locally
integrable on the open set {lean}`Ω` and, at almost every $`x \in \Omega`, at most its average over
every ball $`\operatorname{ball}(x, r)` whose closure lies in {lean}`Ω`. Then its distributional
Laplacian on {lean}`Ω` is a regular measure $`\nu` on {lean}`Ω`:
$`\int \Delta\varphi \cdot u \, d\mu = \int \varphi \, d\nu` for every test function $`\varphi`. -/
theorem exists_regular_forall_integral_laplacian_smul_eq {Ω : Opens E} {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ)
    (hsub : ∀ᵐ x ∂μ, x ∈ Ω → ∀ r, 0 < r → closedBall x r ⊆ Ω → u x ≤ ⨍ y in ball x r, u y ∂μ) :
    ∃ ν : Measure Ω, ν.Regular ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, φ x ∂ν := by
  -- The pairing with the Laplacians of test functions: the distribution of `u` composed with the
  -- Laplacian.
  have hT (φ : 𝓓(Ω, ℝ)) : ((Distribution.ofFun Ω u μ ⊤ : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ) ∘ₗ
      (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) : 𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ))) φ =
      ∫ x, Δ (φ : E → ℝ) x • u x ∂μ := by
    simp [Distribution.ofFun_apply hu]
  obtain ⟨ν, hν, h⟩ := (Distribution.forall_nonneg_iff_exists_regular _).1 fun φ hφ ↦ by
    rw [hT]
    exact integral_laplacian_smul_nonneg_of_le_setAverage_ball hu hsub hφ
  exact ⟨ν, hν, fun φ ↦ (hT φ).symm.trans (h φ)⟩

omit [μ.IsAddHaarMeasure] in
/-- *The mass bound of the Riesz measure.* If the distributional Laplacian of {lean}`u` on {lean}`Ω`
is the measure {lean}`ν`, then for a set {lean}`K` in {lean}`Ω`, such as a compact one, and a
nonnegative test function {lean}`ψ` that is at least one on {lean}`K`,
$`\nu(K) \le \int \Delta\psi \cdot u \, d\mu`. -/
theorem measureReal_le_integral_laplacian_smul {Ω : Opens E} {u : E → ℝ} {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, φ x ∂ν) {K : Set Ω}
    {ψ : 𝓓(Ω, ℝ)} (hψ : ∀ x : Ω, 0 ≤ ψ x) (hψK : ∀ x ∈ K, 1 ≤ ψ x) :
    ν.real K ≤ ∫ x, Δ (ψ : E → ℝ) x • u x ∂μ := by
  -- `ψ` vanishes off `Ω`, so it is nonnegative everywhere.
  have hψ' (x : E) : 0 ≤ ψ x := by
    by_cases hx : x ∈ Ω
    · exact hψ ⟨x, hx⟩
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ψ.tsupport_subset h)]
  have h := ψ.measureReal_le_integral ν hψ' (K := ((↑) : Ω → E) '' K) fun _ ⟨y, hy, hyx⟩ ↦
    hyx ▸ hψK y hy
  rwa [Subtype.val_injective.preimage_image, ← hν ψ] at h

end TauCeti
