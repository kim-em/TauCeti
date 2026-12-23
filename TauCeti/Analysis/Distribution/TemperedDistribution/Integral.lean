/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tempered distributions of Bochner integrals of $`L^p`-valued maps

An $`L^p` function $`u` defines the tempered distribution $`\varphi \mapsto \int \varphi \cdot u`,
and the map $`L^p \to \mathcal{S}'` is continuous and linear
({name}`MeasureTheory.Lp.toTemperedDistributionCLM`). So it commutes with Bochner integrals of
integrable maps $`v : \alpha \to L^p`: the distribution of $`\int v(a) \, da` pairs with a Schwartz
function $`\varphi` as the integral of the pairings of the $`v(a)` with $`\varphi`
({forward}`MeasureTheory.Lp.toTemperedDistribution_integral_apply`,
{forward}`MeasureTheory.Lp.toTemperedDistribution_intervalIntegral_apply`).

The distributional Laplacian is the transpose of the Laplacian on Schwartz functions, so it passes
under such integrals too: if the distributional Laplacian of each $`v(a)` is the $`L^p` function
$`w(a)`, and $`v` and $`w` are integrable, then the distributional Laplacian of $`\int v(a) \, da`
is the $`L^p` function $`\int w(a) \, da`
({forward}`MeasureTheory.Lp.laplacian_toTemperedDistribution_integral`,
{forward}`MeasureTheory.Lp.laplacian_toTemperedDistribution_intervalIntegral`). This places
integrals such as the Duhamel integrals of evolution equations in the domain of the Laplacian.
-/

public section

noncomputable section

namespace MeasureTheory.Lp

open SchwartzMap
open scoped ENNReal Interval Laplacian

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {μ : Measure E} [μ.HasTemperateGrowth] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

section NormedSpace

variable [NormedSpace ℝ E]

/-- The tempered distribution of the Bochner integral of an integrable map $`v : \alpha \to L^p`
pairs with a Schwartz function {lean}`φ` as the integral of the pairings of the $`v(a)` with
{lean}`φ`. -/
theorem toTemperedDistribution_integral_apply {v : α → Lp F p μ} (hv : Integrable v ν)
    (φ : 𝓢(E, ℂ)) :
    ((∫ a, v a ∂ν : Lp F p μ) : 𝓢'(E, F)) φ = ∫ a, (v a : 𝓢'(E, F)) φ ∂ν :=
  (((PointwiseConvergenceCLM.evalCLM (.id ℂ) F φ).comp
    (toTemperedDistributionCLM F μ p)).integral_comp_comm hv).symm

/-- The tempered distribution of the interval integral of a map $`v : \mathbb{R} \to L^p` integrable
on $`[a, b]` pairs with a Schwartz function {lean}`φ` as the interval integral of the pairings of
the $`v(s)` with {lean}`φ`. -/
theorem toTemperedDistribution_intervalIntegral_apply {ν : Measure ℝ} {v : ℝ → Lp F p μ}
    {a b : ℝ} (hv : IntervalIntegrable v ν a b) (φ : 𝓢(E, ℂ)) :
    ((∫ s in a..b, v s ∂ν : Lp F p μ) : 𝓢'(E, F)) φ = ∫ s in a..b, (v s : 𝓢'(E, F)) φ ∂ν :=
  (((PointwiseConvergenceCLM.evalCLM (.id ℂ) F φ).comp
    (toTemperedDistributionCLM F μ p)).intervalIntegral_comp_comm hv).symm

end NormedSpace

section Laplacian

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- *The Laplacian passes under the integral.* If $`v, w : \alpha \to L^p` are integrable and the
distributional Laplacian of $`v(a)` is $`w(a)` for almost every $`a`, then the distributional
Laplacian of $`\int v(a) \, da` is $`\int w(a) \, da`. -/
theorem laplacian_toTemperedDistribution_integral {v w : α → Lp F p μ} (hv : Integrable v ν)
    (hw : Integrable w ν) (hvw : ∀ᵐ a ∂ν, Δ (v a : 𝓢'(E, F)) = (w a : 𝓢'(E, F))) :
    Δ ((∫ a, v a ∂ν : Lp F p μ) : 𝓢'(E, F)) = ((∫ a, w a ∂ν : Lp F p μ) : 𝓢'(E, F)) := by
  ext φ
  rw [TemperedDistribution.laplacian_apply_apply, toTemperedDistribution_integral_apply hv,
    toTemperedDistribution_integral_apply hw]
  refine integral_congr_ae (hvw.mono fun a ha ↦ ?_)
  simp only [← TemperedDistribution.laplacian_apply_apply, ha]

/-- *The Laplacian passes under the interval integral.* If $`v, w : \mathbb{R} \to L^p` are
integrable on $`[a, b]` and the distributional Laplacian of $`v(s)` is $`w(s)` for almost every $`s`
between {lean}`a` and {lean}`b`, then the distributional Laplacian of {lean}`∫ s in a..b, v s` is
{lean}`∫ s in a..b, w s`. -/
theorem laplacian_toTemperedDistribution_intervalIntegral {ν : Measure ℝ} {v w : ℝ → Lp F p μ}
    {a b : ℝ} (hv : IntervalIntegrable v ν a b) (hw : IntervalIntegrable w ν a b)
    (hvw : ∀ᵐ s ∂ν, s ∈ Ι a b → Δ (v s : 𝓢'(E, F)) = (w s : 𝓢'(E, F))) :
    Δ ((∫ s in a..b, v s ∂ν : Lp F p μ) : 𝓢'(E, F)) =
      ((∫ s in a..b, w s ∂ν : Lp F p μ) : 𝓢'(E, F)) := by
  ext φ
  rw [TemperedDistribution.laplacian_apply_apply, toTemperedDistribution_intervalIntegral_apply hv,
    toTemperedDistribution_intervalIntegral_apply hw]
  refine intervalIntegral.integral_congr_ae (hvw.mono fun s hs hsab ↦ ?_)
  simp only [← TemperedDistribution.laplacian_apply_apply, hs hsab]

end Laplacian

end MeasureTheory.Lp
