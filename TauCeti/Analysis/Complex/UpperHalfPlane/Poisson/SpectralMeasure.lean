/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.PositiveHarmonic
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# Spectral measures of families of functions on the upper half-plane

A family $`m(t)` of functions on the upper half-plane $`\mathbb{C}_+` has the *spectral measure*
$`\mu` ({forward}`TauCeti.IsSpectralMeasureOf`) when $`\mu` is Poisson-finite and, for some
$`\beta`, $`\operatorname{Im}(m(t, z)) \to \beta \operatorname{Im} z + P[\mu](z)` as $`t \to \infty`
at every $`z \in \mathbb{C}_+`, where $`P[\mu]` is the Poisson integral
{name}`TauCeti.upperHalfPlanePoissonIntegral`. By the uniqueness of the pair $`(\beta, \mu)`
representing a nonnegative harmonic function
({name}`TauCeti.eq_and_eq_of_mul_im_add_upperHalfPlanePoissonIntegral_eq`) a family has at most one
spectral measure ({forward}`TauCeti.IsSpectralMeasureOf.unique`). If $`m(t)` tends pointwise on
$`\mathbb{C}_+` to a holomorphic $`F` with $`\operatorname{Im} F \ge 0`, it has one
({forward}`TauCeti.exists_isSpectralMeasureOf_of_tendsto`): $`\operatorname{Im} F` is a nonnegative
harmonic function, so $`\operatorname{Im} F = \beta \operatorname{Im} + P[\mu]` with $`\beta \ge 0`
({name}`TauCeti.exists_eq_mul_im_add_upperHalfPlanePoissonIntegral`).

## References

* A. Poltoratski, _Pointwise convergence of the non-linear Fourier transform_, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public section

open Complex Filter MeasureTheory Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

/-- A measure {lean}`μ` on $`\mathbb{R}` is the *spectral measure* of a family $`m(t)` of functions
on the upper half-plane when {lean}`μ` is Poisson-finite and, for some $`\beta`,
$`\operatorname{Im}(m(t, z)) \to \beta \operatorname{Im} z + P[\mu](z)` as $`t \to \infty` at every
$`z` in the upper half-plane. -/
def IsSpectralMeasureOf (m : ℝ → ℂ → ℂ) (μ : Measure ℝ) : Prop :=
  IsPoissonFinite μ ∧ ∃ β : ℝ, ∀ z : ℂ, 0 < z.im →
    Tendsto (fun t ↦ (m t z).im) atTop (𝓝 (β * z.im + upperHalfPlanePoissonIntegral μ z))

/-- The defining property of {name}`TauCeti.IsSpectralMeasureOf`. -/
theorem isSpectralMeasureOf_iff (m : ℝ → ℂ → ℂ) (μ : Measure ℝ) :
    IsSpectralMeasureOf m μ ↔ IsPoissonFinite μ ∧ ∃ β : ℝ, ∀ z : ℂ, 0 < z.im →
      Tendsto (fun t ↦ (m t z).im) atTop (𝓝 (β * z.im + upperHalfPlanePoissonIntegral μ z)) :=
  Iff.rfl

/-- A spectral measure is Poisson-finite. -/
theorem IsSpectralMeasureOf.isPoissonFinite {m : ℝ → ℂ → ℂ} {μ : Measure ℝ}
    (h : IsSpectralMeasureOf m μ) : IsPoissonFinite μ :=
  h.1

/-- *Uniqueness of the spectral measure.* A family of functions on the upper half-plane has at
most one spectral measure. -/
theorem IsSpectralMeasureOf.unique {m : ℝ → ℂ → ℂ} {μ ν : Measure ℝ}
    (hμ : IsSpectralMeasureOf m μ) (hν : IsSpectralMeasureOf m ν) : μ = ν := by
  obtain ⟨hμf, β, hβ⟩ := hμ
  obtain ⟨hνf, γ, hγ⟩ := hν
  exact (eq_and_eq_of_mul_im_add_upperHalfPlanePoissonIntegral_eq hμf hνf
    fun z hz ↦ tendsto_nhds_unique (hβ z hz) (hγ z hz)).2

/-- If $`m t \to F` pointwise on the upper half-plane with $`\operatorname{Im} F \ge 0` there, and
{lean}`μ` is the spectral measure of {lean}`m`, then
$`\operatorname{Im} F = \beta \operatorname{Im} + P[\mu]` there for some $`\beta \ge 0`. -/
theorem IsSpectralMeasureOf.exists_im_eq {m : ℝ → ℂ → ℂ} {μ : Measure ℝ} {F : ℂ → ℂ}
    (hμ : IsSpectralMeasureOf m μ)
    (hFim : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (F z).im)
    (hm : ∀ z ∈ upperHalfPlaneSet, Tendsto (fun t ↦ m t z) atTop (𝓝 (F z))) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ z ∈ upperHalfPlaneSet,
      (F z).im = β * z.im + upperHalfPlanePoissonIntegral μ z := by
  obtain ⟨-, β, hβ⟩ := hμ
  have hrep : ∀ z ∈ upperHalfPlaneSet,
      (F z).im = β * z.im + upperHalfPlanePoissonIntegral μ z := fun z hz ↦
    tendsto_nhds_unique ((continuous_im.tendsto _).comp (hm z hz)) (hβ z hz)
  refine ⟨β, ?_, hrep⟩
  -- `β = lim Im F(iy) / y ≥ 0`.
  have hlim := tendsto_div_of_eq_mul_im_add_upperHalfPlanePoissonIntegral (u := fun z ↦ (F z).im)
    hrep
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact div_nonneg (hFim _ (by simpa using hy)) hy.le

/-- If $`m t \to F` pointwise on the upper half-plane and
$`\operatorname{Im} F = \beta \operatorname{Im} + P[\mu]` there for a Poisson-finite {lean}`μ`, then
{lean}`μ` is the spectral measure of {lean}`m`. -/
theorem IsSpectralMeasureOf.of_tendsto_of_im_eq {m : ℝ → ℂ → ℂ} {μ : Measure ℝ} {F : ℂ → ℂ}
    {β : ℝ} (hμ : IsPoissonFinite μ)
    (hm : ∀ z ∈ upperHalfPlaneSet, Tendsto (fun t ↦ m t z) atTop (𝓝 (F z)))
    (hrep : ∀ z ∈ upperHalfPlaneSet, (F z).im = β * z.im + upperHalfPlanePoissonIntegral μ z) :
    IsSpectralMeasureOf m μ :=
  ⟨hμ, β, fun z hz ↦ hrep z hz ▸ (continuous_im.tendsto _).comp (hm z hz)⟩

/-- *Existence of the spectral measure.* If $`m(t)` tends pointwise on the upper half-plane to a
holomorphic function {lean}`F` with $`\operatorname{Im} F \ge 0`, then {lean}`m` has a spectral
measure. -/
theorem exists_isSpectralMeasureOf_of_tendsto {m : ℝ → ℂ → ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFim : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (F z).im)
    (hm : ∀ z ∈ upperHalfPlaneSet, Tendsto (fun t ↦ m t z) atTop (𝓝 (F z))) :
    ∃ μ, IsSpectralMeasureOf m μ := by
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z ↦ (F z).im) upperHalfPlaneSet :=
    fun z hz ↦ (hF.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet z hz).harmonicAt_im
  obtain ⟨β, μ, -, hμ, hrep⟩ := exists_eq_mul_im_add_upperHalfPlanePoissonIntegral hharm hFim
  exact ⟨μ, .of_tendsto_of_im_eq hμ hm hrep⟩

end TauCeti
