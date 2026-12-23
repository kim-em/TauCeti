/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Distribution.SchwartzSpace.Conjugation
public import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
public import TauCeti.Analysis.LocallyConvex.PointwiseConvergence
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation of tempered distributions

A continuous conjugate-linear map $`L` from $`F` to $`G` acts on $`F`-valued tempered distributions
by

$`(L(u))(\varphi) = L(u(\operatorname{conj}(\varphi)))`

({forward}`TemperedDistribution.conjPostcompCLM`). The conjugation of the test function makes $`L u`
again complex-linear in $`\varphi`, and it is what makes this action extend $`f \mapsto L \circ f`
from functions: for a Schwartz function or an $`L^p` function $`f`,
$`L\left(\int \operatorname{conj}(\varphi) \cdot f\right) = \int \varphi \cdot L \circ f`
({forward}`TemperedDistribution.conjPostcompCLM_toTemperedDistributionCLM_eq`,
{forward}`TemperedDistribution.conjPostcompCLM_toTemperedDistribution_eq`). For
$`L = \operatorname{conj}` on $`\mathbb{C}` this is the complex conjugate
$`\operatorname{conj}(u(\operatorname{conj}(\varphi)))` of a scalar distribution.

As on Schwartz functions, $`L` exchanges the Fourier transform and its inverse, and it conjugates
and reflects the symbol of a Fourier multiplier, $`T_g(L u) = L(T_{g'} u)` with
$`g'(\xi) = \operatorname{conj}(g(-\xi))`
({forward}`TemperedDistribution.fourierMultiplierCLM_conjPostcompCLM`). The symbol
$`\langle\xi\rangle^s` of the Bessel potential is real and even, so the Bessel potential of every
real order commutes with $`L` ({forward}`TemperedDistribution.besselPotential_conjPostcompCLM`).
This is the identity that makes $`L` act on the Bessel-potential spaces $`H^{s,p}` for every real
$`s`, including negative orders.

## Main declarations

* {forward}`TemperedDistribution.conjPostcompCLM`: the action
  $`u \mapsto (\varphi \mapsto L(u(\operatorname{conj}(\varphi))))` of a continuous conjugate-linear
  map on tempered distributions.
* {forward}`TemperedDistribution.conjPostcompCLM_toTemperedDistributionCLM_eq`,
  {forward}`TemperedDistribution.conjPostcompCLM_toTemperedDistribution_eq`: it extends
  $`f \mapsto L \circ f` from Schwartz functions and from $`L^p` functions.
* {forward}`TemperedDistribution.conjPostcompCLM_toTemperedDistribution_eq_self_iff`: $`L` fixes an
  $`L^p` function as a distribution exactly when it fixes its values almost everywhere.
* {forward}`TemperedDistribution.mapCLM_re_toDistribution`: on real test functions, the real part of
  a scalar tempered distribution $`u` is $`(u + \operatorname{conj}(u)) / 2`.
* {forward}`TemperedDistribution.fourier_conjPostcompCLM`,
  {forward}`TemperedDistribution.fourierInv_conjPostcompCLM`:
  $`\mathcal{F}(L u) = L(\mathcal{F}^{-1} u)` and $`\mathcal{F}^{-1}(L u) = L(\mathcal{F} u)`.
* {forward}`TemperedDistribution.fourierMultiplierCLM_conjPostcompCLM`: conjugation of Fourier
  multipliers.
* {forward}`TemperedDistribution.besselPotential_conjPostcompCLM`: the Bessel potential commutes
  with $`L`.
-/

public section

noncomputable section

open scoped FourierTransform SchwartzMap ComplexConjugate
open FourierTransform MeasureTheory

namespace TemperedDistribution

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

section NormedSpace

variable [NormedSpace ℝ E]

/-- A continuous conjugate-linear map {lean}`L : F →L⋆[ℂ] G` acting on tempered distributions,
$`(L(u))(\varphi) = L(u(\operatorname{conj}(\varphi)))`. On functions it is $`f \mapsto L \circ f`.
-/
def conjPostcompCLM (L : F →L⋆[ℂ] G) : 𝓢'(E, F) →L⋆[ℂ] 𝓢'(E, G) :=
  (PointwiseConvergenceCLM.postcomp _ L).comp
    (PointwiseConvergenceCLM.precomp F (SchwartzMap.conjCLM (E := E)))

@[simp]
theorem conjPostcompCLM_apply_apply (L : F →L⋆[ℂ] G) (u : 𝓢'(E, F)) (φ : 𝓢(E, ℂ)) :
    conjPostcompCLM L u φ = L (u (SchwartzMap.conjCLM φ)) :=
  (rfl)

/-- Two conjugate-linear maps act on tempered distributions as their complex-linear composite. -/
@[simp]
theorem conjPostcompCLM_conjPostcompCLM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (L' : G →L⋆[ℂ] H) (L : F →L⋆[ℂ] G) (u : 𝓢'(E, F)) :
    conjPostcompCLM L' (conjPostcompCLM L u) =
      PointwiseConvergenceCLM.postcomp _ (L'.comp L) u := by
  ext φ
  simp

/-- *The real part of a tempered distribution.* On the real test functions of an open set {lean}`Ω`,
the real part of a scalar tempered distribution {lean}`u` is the restriction of
{forward_lean}`(u + conj u) / 2`, where $`\operatorname{conj}(u)` is
$`\varphi \mapsto \operatorname{conj}(u(\operatorname{conj}(\varphi)))`. -/
theorem mapCLM_re_toDistribution (Ω : TopologicalSpace.Opens E) (u : 𝓢'(E, ℂ)) :
    Distribution.mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) (toDistribution Ω u) =
      toDistribution Ω ((2⁻¹ : ℂ) •
        (u + conjPostcompCLM (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap u)) := by
  ext φ
  -- A real test function is fixed by the conjugation of Schwartz functions.
  have hφ : SchwartzMap.conjCLM
      (SchwartzMap.postcompCLM Complex.ofRealCLM (TestFunction.toSchwartzMapCLM ℝ φ)) =
      SchwartzMap.postcompCLM Complex.ofRealCLM (TestFunction.toSchwartzMapCLM ℝ φ) := by
    ext x
    simp [SchwartzMap.conjCLM_apply]
  simp [hφ, Complex.re_eq_add_conj]
  ring

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [CompleteSpace G]

/-- On a Schwartz function {lean}`f`, the action of a conjugate-linear map {lean}`L` is
$`f \mapsto L \circ f`. -/
theorem conjPostcompCLM_toTemperedDistributionCLM_eq [SecondCountableTopology E] {μ : Measure E}
    [μ.HasTemperateGrowth] (L : F →L⋆[ℂ] G) (f : 𝓢(E, F)) :
    conjPostcompCLM L (SchwartzMap.toTemperedDistributionCLM E F μ f) =
      SchwartzMap.toTemperedDistributionCLM E G μ (SchwartzMap.conjPostcompCLM L f) := by
  ext φ
  have hφf : Integrable (fun x ↦ SchwartzMap.conjCLM φ x • f x) μ :=
    (SchwartzMap.conjCLM φ).integrable.smul_of_top_left (f.memLp_top μ)
  rw [conjPostcompCLM_apply_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply μ,
    SchwartzMap.toTemperedDistributionCLM_apply_apply μ,
    ← L.integral_comp_commSL (fun r z ↦ by simp) hφf]
  congr 1 with x
  simp

/-- On an $`L^p` function {lean}`f`, the action of a conjugate-linear map {lean}`L` is
$`f \mapsto L \circ f`. -/
theorem conjPostcompCLM_toTemperedDistribution_eq {μ : Measure E} [μ.HasTemperateGrowth]
    {p : ENNReal} [hp : Fact (1 ≤ p)] (L : F →L⋆[ℂ] G) (f : Lp F p μ) :
    conjPostcompCLM L (f : 𝓢'(E, F)) = ((L.compLp f : Lp G p μ) : 𝓢'(E, G)) := by
  ext φ
  have : (1 - p⁻¹)⁻¹.HolderConjugate p :=
    (ENNReal.HolderConjugate.inv_one_sub_inv' hp.out).symm
  have hφf : Integrable (fun x ↦ SchwartzMap.conjCLM φ x • f x) μ :=
    memLp_one_iff_integrable.1
      (((SchwartzMap.conjCLM φ).memLp (1 - p⁻¹)⁻¹
        (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top)) μ).smul (Lp.memLp f))
  rw [conjPostcompCLM_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply, ← L.integral_comp_commSL (fun r z ↦ by simp) hφf]
  refine integral_congr_ae ((L.coeFn_compLp f).mono fun x hx ↦ ?_)
  simp [hx]

/-- A conjugate-linear map {lean}`L : F →L⋆[ℂ] F` fixes the tempered distribution of an $`L^p`
function {lean}`f` exactly when it fixes {lean}`f` pointwise almost everywhere. For complex
conjugation on $`\mathbb{C}` this says that a scalar $`L^p` function is real exactly when its
tempered distribution is. -/
theorem conjPostcompCLM_toTemperedDistribution_eq_self_iff [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.HasTemperateGrowth] {p : ENNReal} [Fact (1 ≤ p)] (L : F →L⋆[ℂ] F)
    (f : Lp F p μ) : conjPostcompCLM L (f : 𝓢'(E, F)) = f ↔ ∀ᵐ x ∂μ, L (f x) = f x := by
  rw [conjPostcompCLM_toTemperedDistribution_eq,
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
  exact ⟨fun h ↦ (L.coeFn_compLp' f).symm.trans h, fun h ↦ (L.coeFn_compLp' f).trans h⟩

end NormedSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Fourier

/-- A conjugate-linear map exchanges the Fourier transform and its inverse on tempered
distributions: $`\mathcal{F}(L u) = L(\mathcal{F}^{-1} u)`. -/
@[simp]
theorem fourier_conjPostcompCLM (L : F →L⋆[ℂ] G) (u : 𝓢'(E, F)) :
    𝓕 (conjPostcompCLM L u) = conjPostcompCLM L (𝓕⁻ u) := by
  ext φ
  simp [fourier_apply, fourierInv_apply, SchwartzMap.conjCLM_fourier]

/-- A conjugate-linear map exchanges the inverse Fourier transform and the Fourier transform on
tempered distributions: $`\mathcal{F}^{-1}(L u) = L(\mathcal{F} u)`. -/
@[simp]
theorem fourierInv_conjPostcompCLM (L : F →L⋆[ℂ] G) (u : 𝓢'(E, F)) :
    𝓕⁻ (conjPostcompCLM L u) = conjPostcompCLM L (𝓕 u) := by
  ext φ
  simp [fourier_apply, fourierInv_apply, SchwartzMap.conjCLM_fourierInv]

/-- *Conjugation of Fourier multipliers.* A conjugate-linear map {lean}`L` conjugates and reflects
the symbol of a Fourier multiplier on tempered distributions: $`T_g(L u) = L(T_{g'} u)` with
$`g'(\xi) = \operatorname{conj}(g(-\xi))`. -/
theorem fourierMultiplierCLM_conjPostcompCLM (L : F →L⋆[ℂ] G) {g : E → ℂ}
    (hg : g.HasTemperateGrowth) (u : 𝓢'(E, F)) :
    fourierMultiplierCLM G g (conjPostcompCLM L u) =
      conjPostcompCLM L (fourierMultiplierCLM F (fun ξ ↦ conj (g (-ξ))) u) := by
  have hg' : (fun ξ ↦ conj (g ξ)).HasTemperateGrowth :=
    (Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth).comp hg
  have hg'' : (fun ξ ↦ conj (g (-ξ))).HasTemperateGrowth :=
    (Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth).comp (by fun_prop)
  -- The multipliers act on the test function through `𝓕 (g • 𝓕⁻ φ) = T_{g (-·)} φ`, and
  -- conjugating the test function turns `T_{g (-·)}` into `T_{conj ∘ g}`.
  ext φ
  rw [fourierMultiplierCLM_apply_apply, conjPostcompCLM_apply_apply, conjPostcompCLM_apply_apply,
    fourierMultiplierCLM_apply_apply, SchwartzMap.fourier_smulLeftCLM_fourierInv_eq hg,
    SchwartzMap.fourier_smulLeftCLM_fourierInv_eq hg'']
  have h : SchwartzMap.conjCLM (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ g (-ξ)) φ) =
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ conj (g (-(-ξ)))) (SchwartzMap.conjCLM φ) := by
    simpa using (SchwartzMap.fourierMultiplierCLM_conjCLM hg' φ).symm
  rw [h]

/-- *The Bessel potential commutes with conjugate-linear maps.* Its symbol $`\langle\xi\rangle^s` is
real and even, so $`J^s(L u) = L(J^s u)` for every real order {lean}`s`. -/
@[simp]
theorem besselPotential_conjPostcompCLM (L : F →L⋆[ℂ] G) (s : ℝ) (u : 𝓢'(E, F)) :
    besselPotential E G s (conjPostcompCLM L u) = conjPostcompCLM L (besselPotential E F s u) := by
  simp only [besselPotential]
  rw [fourierMultiplierCLM_conjPostcompCLM L (by fun_prop)]
  simp [norm_neg]

end Fourier

end TemperedDistribution
