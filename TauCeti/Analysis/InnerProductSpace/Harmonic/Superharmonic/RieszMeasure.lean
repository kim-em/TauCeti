/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.WeaklySubharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.RieszMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# The Riesz measure of a superharmonic function

Let $`E` be a finite-dimensional real inner product space with an additive Haar measure $`\mu`, let
$`\Omega \subseteq E` be open, and let $`s : E \to (-\infty, \top]` be superharmonic on $`\Omega`
({name}`TauCeti.IsSuperharmonicOn`). Its real part is locally integrable on $`\Omega` and finite
almost everywhere there ({name}`TauCeti.IsSuperharmonicOn.locallyIntegrableOn`,
{name}`TauCeti.IsSuperharmonicOn.ae_ne_top`), and at almost every point it dominates its averages
over balls ({name}`TauCeti.IsSuperharmonicOn.ae_setAverage_toReal_le`). So the negative of the real
part is weakly subharmonic ({forward}`TauCeti.IsSuperharmonicOn.weaklySubharmonicOn_neg_toReal`):
the distributional Laplacian of a superharmonic function is a negative measure. Its negative is the
*Riesz measure* $`\nu` $`=` {name}`TauCeti.rieszMeasure` applied to $`\mu`, $`\Omega` and
$`x \mapsto -\operatorname{toReal}(s(x))`, the unique regular measure on $`\Omega` with

$`\int \Delta\varphi \cdot \operatorname{toReal}(s(x)) \, d\mu = -\int \varphi \, d\nu`

for every test function $`\varphi` on $`\Omega`
({forward}`TauCeti.IsSuperharmonicOn.integral_laplacian_mul_toReal_eq`,
{forward}`TauCeti.IsSuperharmonicOn.rieszMeasure_eq`). Its mass on a compact set is bounded by the
$`L^1` norm of $`s` near that set
({forward}`TauCeti.IsSuperharmonicOn.measureReal_rieszMeasure_le`).

In the sign convention of subharmonic functions $`u = -s` this is the statement that $`\Delta u` is
a positive Radon measure $`\mu_u`, the measure in the Riesz representation
$`u = P[u] - \int G(\cdot, y) \, d\mu_u(y)` of $`u` on a ball. A harmonic function has Riesz measure
zero ({name}`TauCeti.WeaklyHarmonicOn.rieszMeasure_eq_zero`), and outside dimension two the
Newtonian kernel with pole $`a`, the fundamental solution of $`-\Delta`, has the Dirac mass at $`a`
({name (scope := "TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian")}`TauCeti.rieszMeasure_neg_newtonianKernel_sub`).

## References

* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter I, §4: Corollary 4.19 for
  the Riesz measure, and the proof of Proposition 4.21 for the mass bound.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, §4.1.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {s : E → EReal}

/-- *A superharmonic function has a nonpositive distributional Laplacian.* The negative of the real
part of a superharmonic function on the open set {lean}`Ω` is weakly subharmonic on {lean}`Ω`. -/
theorem IsSuperharmonicOn.weaklySubharmonicOn_neg_toReal (hs : IsSuperharmonicOn s Ω μ) :
    WeaklySubharmonicOn μ Ω fun x ↦ -(s x).toReal := by
  have hloc : LocallyIntegrableOn (fun x ↦ -(s x).toReal) Ω μ :=
    (hs.locallyIntegrableOn Ω.isOpen).neg
  refine weaklySubharmonicOn_iff.2 ⟨hloc, fun φ hφ ↦ ?_⟩
  have hsub : ∀ᵐ x ∂μ, x ∈ Ω → ∀ r, 0 < r → closedBall x r ⊆ Ω →
      -(s x).toReal ≤ ⨍ y in ball x r, -(s y).toReal ∂μ := by
    filter_upwards [hs.ae_setAverage_toReal_le Ω.isOpen] with x hx hxΩ r hr hrΩ
    rw [setAverage_eq, integral_neg, smul_neg, ← setAverage_eq]
    exact neg_le_neg (hx hxΩ r hr hrΩ)
  simpa only [smul_eq_mul] using integral_laplacian_smul_nonneg_of_le_setAverage_ball hloc hsub hφ

/-- *The Riesz measure of a superharmonic function.* For {lean}`s` superharmonic on {lean}`Ω` and
every test function {lean}`φ` on {lean}`Ω`,
$`\int \Delta\varphi \cdot \operatorname{toReal}(s(x)) \, d\mu = -\int \varphi \, d\nu`, where
$`\nu` is the Riesz measure {lean}`rieszMeasure μ Ω (fun x ↦ -(s x).toReal)`, a regular measure on
{lean}`Ω`. -/
theorem IsSuperharmonicOn.integral_laplacian_mul_toReal_eq (hs : IsSuperharmonicOn s Ω μ)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * (s x).toReal ∂μ =
      -∫ x, φ x ∂rieszMeasure μ Ω fun x ↦ -(s x).toReal := by
  rw [← hs.weaklySubharmonicOn_neg_toReal.integral_laplacian_mul_eq_integral_rieszMeasure,
    ← integral_neg]
  simp only [mul_neg, neg_neg]

/-- *Uniqueness of the Riesz measure of a superharmonic function.* A regular measure {lean}`ν` on
{lean}`Ω` with
$`\int \Delta\varphi \cdot \operatorname{toReal}(s(x)) \, d\mu = -\int \varphi \, d\nu` for every
test function $`\varphi` on {lean}`Ω` is the Riesz measure of the superharmonic function {lean}`s`.
-/
theorem IsSuperharmonicOn.rieszMeasure_eq (hs : IsSuperharmonicOn s Ω μ) {ν : Measure Ω}
    [ν.Regular]
    (hν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x * (s x).toReal ∂μ = -∫ x, φ x ∂ν) :
    rieszMeasure μ Ω (fun x ↦ -(s x).toReal) = ν :=
  hs.weaklySubharmonicOn_neg_toReal.rieszMeasure_eq fun φ ↦ by
    rw [← neg_neg (∫ x, φ x ∂ν), ← hν φ, ← integral_neg]
    simp only [mul_neg]

/-- *The mass bound of the Riesz measure of a superharmonic function.* Let {lean}`s` be
superharmonic on {lean}`Ω`, let {lean}`ψ` be a nonnegative test function on {lean}`Ω` that is at
least one on {lean}`K`, and let $`|\Delta\psi| \le C`. Then the Riesz measure of {lean}`s` gives
{lean}`K` mass at most
$`C \int_{\operatorname{tsupport} \psi} |\operatorname{toReal}(s(x))| \, d\mu`. -/
theorem IsSuperharmonicOn.measureReal_rieszMeasure_le (hs : IsSuperharmonicOn s Ω μ)
    {ψ : 𝓓(Ω, ℝ)} (hψ : ∀ x, 0 ≤ ψ x) {K : Set E} (hK : ∀ x ∈ K, 1 ≤ ψ x) {C : ℝ}
    (hC : ∀ x, |Δ (ψ : E → ℝ) x| ≤ C) :
    (rieszMeasure μ Ω fun x ↦ -(s x).toReal).real (((↑) : Ω → E) ⁻¹' K) ≤
      C * ∫ x in tsupport ψ, |(s x).toReal| ∂μ := by
  simpa only [abs_neg] using
    hs.weaklySubharmonicOn_neg_toReal.measureReal_rieszMeasure_le hψ hK hC

end TauCeti
