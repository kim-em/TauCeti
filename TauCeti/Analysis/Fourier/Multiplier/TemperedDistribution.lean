/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Fourier.Multiplier.Basic
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier multiplier bounds act on tempered distributions

Let $`X` be a complex Banach space, $`1 \le p < \infty`, and let $`m : V \to \mathbb{C}` be a scalar
symbol. When $`m` has temperate growth, the Fourier multiplier
$`T_m = \mathcal{F}^- (m \mathcal{F} \cdot)` acts on the tempered distributions
$`\mathcal{S}'(V, X)` ({name}`TemperedDistribution.fourierMultiplierCLM`); otherwise this operator
is $`0`. Suppose $`m` satisfies a Fourier multiplier bound
$`\|\mathcal{F}^- (m a)\|_p \le C \|\mathcal{F}^- a\|_p` on the inverse Fourier core of integrable
frequency data ({name}`TauCeti.FourierMultiplierBound`), as the regularized Riesz symbols do
whenever the line Hilbert transform is bounded on $`L^p(\mathbb{R}; X)`
({name (scope := "TauCeti.Analysis.Fourier.RieszTransform.Lp")}`TauCeti.FourierMultiplierBound.regularizedRiesz_of_hilbert`).
Then $`T_m` maps the tempered distribution of every $`f \in L^p(V; X)` to the tempered distribution
of some $`g \in L^p(V; X)` with $`\|g\|_p \le C \|f\|_p`
({forward}`TauCeti.FourierMultiplierBound.exists_fourierMultiplierCLM_eq_and_norm_le`): on Schwartz
functions the distributional multiplier is the multiplier of the core, and the bound passes to
$`L^p` by density ({name}`ContinuousLinearMap.exists_apply_eq_toTemperedDistribution_and_norm_le`).

Since $`T_m` commutes with the Bessel potentials, it then maps every Bessel-potential space
$`H^{s,p}(V, X)` into itself
({forward}`TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_fourierMultiplierBound`). For
Hilbert targets and symbols satisfying Mihlin's condition this is
{name}`TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_norm_iteratedFDeriv_le`; here no
geometric assumption on $`X` is made beyond the multiplier bound itself.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume I_,
  Springer, 2016, §5.3 and §5.6.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : V → ℂ} {C : ℝ≥0}

/-- *A Fourier multiplier bound acts on $`L^p` as tempered distributions.* For $`1 \le p < \infty`
and a scalar symbol {lean}`m` with Fourier multiplier bound {lean}`C` on {lean}`X`-valued functions,
the distributional Fourier multiplier $`T_m` maps the tempered distribution of every
$`f \in L^p(V; X)` to that of some $`g \in L^p(V; X)` with $`\|g\|_p \le C \|f\|_p`.

Temperate growth of {lean}`m` is not assumed: without it $`T_m` is the junk value $`0`
({name}`TemperedDistribution.fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth`), and $`g = 0`.
-/
theorem FourierMultiplierBound.exists_fourierMultiplierCLM_eq_and_norm_le (hp : p ≠ ∞)
    (h : FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) C)
    (f : Lp X p (volume : Measure V)) :
    ∃ g : Lp X p (volume : Measure V),
      fourierMultiplierCLM X m (f : 𝓢'(V, X)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  by_cases hm : m.HasTemperateGrowth
  swap
  · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
    rw [fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth hm, zero_apply]
    exact (map_zero (Lp.toTemperedDistributionCLM X volume p)).symm
  set M : 𝓢(V, X) →L[ℂ] 𝓢(V, X) := SchwartzMap.fourierMultiplierCLM X m
  -- On a Schwartz function `φ`, the multiplier of the core applied to the datum `𝓕 φ` is `M φ`.
  have hM (φ : 𝓢(V, X)) : 𝓕⁻ (fun ξ ↦ (m ξ • ContinuousLinearMap.id ℂ X) (𝓕 (φ : V → X) ξ)) =
      (M φ : V → X) := by
    rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe]
    congr 1
    ext ξ
    simp [SchwartzMap.smulLeftCLM_apply_apply hm, SchwartzMap.fourier_coe]
  refine (fourierMultiplierCLM X m ∘L Lp.toTemperedDistributionCLM X volume p)
    |>.exists_apply_eq_toTemperedDistribution_and_norm_le hp M.toLinearMap (fun φ ↦ ?_)
      (fun φ ↦ ?_) f
  · simp only [M, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_toLp_eq,
      fourierMultiplierCLM_toTemperedDistributionCLM_eq hm]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hφ : 𝓕⁻ (𝓕 (φ : V → X)) = (φ : V → X) := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
    have hbound := (h.memLp_and_eLpNorm_le (a := 𝓕 (φ : V → X))
      (by simpa only [SchwartzMap.fourier_coe] using
      (𝓕 φ).integrable) (by rw [hφ]; exact φ.memLp p hp0 volume)).2
    rw [hM, hφ] at hbound
    rw [ContinuousLinearMap.coe_coe, SchwartzMap.toLp_of_ne_zero (M φ) hp0]
    exact ((M φ).memLp p hp0 volume).norm_toLp_le_of_eLpNorm_le
      (φ.coeFn_toLp hp0 volume).symm hbound

end TauCeti

namespace TemperedDistribution

open TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : V → ℂ} {C : ℝ≥0}

/-- *Fourier multiplier bounds act on $`H^{s,p}`.* For $`1 \le p < \infty`, a scalar symbol
{lean}`m` with a Fourier multiplier bound on {lean}`X`-valued functions maps the Bessel-potential
space $`H^{s,p}(V, X)` into itself, for every real order {lean}`s`. As in
{name}`TauCeti.FourierMultiplierBound.exists_fourierMultiplierCLM_eq_and_norm_le`, temperate growth
of {lean}`m` is not assumed; without it $`T_m` is $`0`. -/
theorem MemSobolev.fourierMultiplierCLM_of_fourierMultiplierBound (hp : p ≠ ∞)
    (h : FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) C) {s : ℝ}
    {f : 𝓢'(V, X)} (hf : MemSobolev s p f) : MemSobolev s p (fourierMultiplierCLM X m f) := by
  by_cases hm : m.HasTemperateGrowth
  swap
  · rw [fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth hm, zero_apply]
    exact mem_sobolevSubmodule.1 (sobolevSubmodule V X s p).zero_mem
  obtain ⟨f', hf'⟩ := hf
  obtain ⟨g, hg, -⟩ := h.exists_fourierMultiplierCLM_eq_and_norm_le hp f'
  exact ⟨g, by rw [besselPotential_fourierMultiplierCLM hm, hf', hg]⟩

end TemperedDistribution
