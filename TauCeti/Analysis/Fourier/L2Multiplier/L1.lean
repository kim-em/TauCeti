/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.MeasureTheory.Function.Lp.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Multipliers with Schwartz symbols from $`L^1` to $`L^{\infty}`

Let $`E` be a finite-dimensional real inner product space and $`\sigma` a Schwartz symbol on $`E`.
The $`L^2` Fourier multiplier $`T_{\sigma} f = \mathcal{F}^- (\sigma \cdot \mathcal{F} f)` is
convolution with the Schwartz kernel $`\mathcal{F}^- \sigma`
({name}`SchwartzMap.coeFn_fourierMultiplierCLM_toLp`). The kernel is bounded, so the same
convolution is defined on every integrable function, and this file packages it as the bounded
operator

the operator {forward}`SchwartzMap.fourierMultiplierL1` applied to $`F` and $`\sigma`, a continuous
$`\mathbb{C}`-linear map from $`L^1(E, F)` to $`L^{\infty}(E, F)`,
$`f \mapsto \left(x \mapsto \int \mathcal{F}^- \sigma(x - y) \cdot f(y) \, dy\right)`,

whose norm is at most any bound $`B` on $`|\mathcal{F}^- \sigma|`
({forward}`SchwartzMap.norm_fourierMultiplierL1_le`). It is the extension of $`T_{\sigma}` to
$`L^1`:

* on functions in $`L^1 \cap L^2` it agrees almost everywhere with the $`L^2` multiplier
  ({forward}`SchwartzMap.fourierMultiplierL1_ae_eq_fourierMultiplierCLM`);
* on every $`f \in L^1` it agrees with Mathlib's multiplier
  {name}`TemperedDistribution.fourierMultiplierCLM` on tempered distributions: the tempered
  distribution $`\sigma(D) f` is the essentially bounded function
  the image of $`f` under {forward}`SchwartzMap.fourierMultiplierL1` applied to $`F` and $`\sigma`
  ({forward}`SchwartzMap.toTemperedDistribution_fourierMultiplierL1`).

This is the form in which the dispersive estimates for frequency-localized propagators, whose
localized symbols are Schwartz functions, hold on all of $`L^1` rather than only on $`L^1 \cap L^2`.

## The argument

The operator is the convolution {name}`MeasureTheory.Lp.convolutionL1Top` from $`L^1` to
$`L^{\infty}` with the class of $`\mathcal{F}^- \sigma` in $`L^{\infty}`. Agreement with the $`L^2`
multiplier is the kernel representation of the latter. The two maps $`L^1 \to \mathcal{S}'`,
$`f \mapsto \sigma(D) f` and $`f \mapsto \mathcal{F}^- \sigma \star f`, are continuous and agree on
Schwartz functions, which lie in $`L^1 \cap L^2`, by the agreement of the $`L^2` multiplier with
Mathlib's multiplier ({name}`MeasureTheory.Lp.fourierMultiplierCLM_toTemperedDistribution_eq`);
Schwartz functions are dense in $`L^1` ({name}`ContinuousLinearMap.ext_schwartzMap_toLp`).

## References

* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., Section 2.5 (convolution operators and
  multipliers).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (F) in
/-- The *Fourier multiplier with Schwartz symbol {lean}`σ` from $`L^1` to $`L^{\infty}`*:
convolution with the Schwartz kernel $`\mathcal{F}^- \sigma`,
$`f \mapsto \left(x \mapsto \int \mathcal{F}^- \sigma(x - y) \cdot f(y) \, dy\right)`. It is the
convolution operator {name}`MeasureTheory.Lp.convolutionL1Top` with the class of
$`\mathcal{F}^- \sigma` in $`L^{\infty}`. For complete {lean}`F` it is the multiplier $`\sigma(D)`
on integrable functions ({forward}`SchwartzMap.fourierMultiplierL1_ae_eq_fourierMultiplierCLM`,
{forward}`SchwartzMap.toTemperedDistribution_fourierMultiplierL1`). For incomplete {lean}`F`, where
every Bochner integral vanishes, it is zero. -/
def fourierMultiplierL1 (σ : 𝓢(E, ℂ)) :
    Lp F 1 (volume : Measure E) →L[ℂ] Lp F ∞ (volume : Measure E) :=
  Lp.convolutionL1Top F ((𝓕⁻ σ).toLp ∞)

/-- $`\sigma(D) f` is the convolution {lean}`fun x ↦ ∫ y, 𝓕⁻ σ (x - y) • f y` almost everywhere. -/
theorem coeFn_fourierMultiplierL1 (σ : 𝓢(E, ℂ)) (f : Lp F 1 (volume : Measure E)) :
    σ.fourierMultiplierL1 F f =ᵐ[volume] fun x ↦ ∫ y, 𝓕⁻ σ (x - y) • f y :=
  Lp.coeFn_convolutionL1Top ((𝓕⁻ σ).coeFn_toLp ENNReal.top_ne_zero volume) f

/-- *The $`L^1 \to L^{\infty}` bound*: if the kernel $`\mathcal{F}^- \sigma` is bounded by
{lean}`B`, then $`\sigma(D)` has norm at most {lean}`B` from $`L^1` to $`L^{\infty}`. -/
theorem norm_fourierMultiplierL1_le (σ : 𝓢(E, ℂ)) {B : ℝ} (hB : ∀ x, ‖𝓕⁻ σ x‖ ≤ B) :
    ‖σ.fourierMultiplierL1 F‖ ≤ B := by
  refine (Lp.norm_convolutionL1Top_le _).trans
    (Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans (hB 0)) ?_)
  filter_upwards [(𝓕⁻ σ).coeFn_toLp ENNReal.top_ne_zero] with x hx
  rw [hx]
  exact hB x

end NormedSpace

/-! ### Agreement with the multiplier on $`L^2` and on tempered distributions -/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- *Agreement with the $`L^2` multiplier.* On a function lying both in $`L^1` and in $`L^2`, the
multiplier with Schwartz symbol {lean}`σ` from $`L^1` to $`L^{\infty}` agrees almost everywhere with
the $`L^2` multiplier {name}`MeasureTheory.Lp.fourierMultiplierCLM` with the same symbol. -/
theorem fourierMultiplierL1_ae_eq_fourierMultiplierCLM (σ : 𝓢(E, ℂ))
    {f : Lp F 1 (volume : Measure E)} {g : Lp F 2 (volume : Measure E)} (hfg : f =ᵐ[volume] g) :
    σ.fourierMultiplierL1 F f =ᵐ[volume] Lp.fourierMultiplierCLM F (σ.toLp ∞) g := by
  filter_upwards [σ.coeFn_fourierMultiplierL1 f, σ.coeFn_fourierMultiplierCLM_toLp g]
    with x h₁ h₂
  rw [h₁, h₂]
  exact integral_congr_ae (hfg.mono fun y hy ↦ by simp only [hy])

/-- *The multiplier of an integrable function.* For a Schwartz symbol {lean}`σ` and
$`f \in L^1(E, F)`, the tempered distribution $`\sigma(D) f`
({name}`TemperedDistribution.fourierMultiplierCLM`) is the essentially bounded function
{lean}`SchwartzMap.fourierMultiplierL1 F σ f`, the convolution of {lean}`f` with
$`\mathcal{F}^- \sigma`. -/
theorem toTemperedDistribution_fourierMultiplierL1 (σ : 𝓢(E, ℂ))
    (f : Lp F 1 (volume : Measure E)) :
    (σ.fourierMultiplierL1 F f : 𝓢'(E, F)) =
      TemperedDistribution.fourierMultiplierCLM F (σ : E → ℂ) (f : 𝓢'(E, F)) := by
  -- Both sides are continuous linear in `f ∈ L¹`, and Schwartz functions are dense in `L¹`.
  refine DFunLike.congr_fun (ContinuousLinearMap.ext_schwartzMap_toLp ENNReal.one_ne_top
    (A := (Lp.toTemperedDistributionCLM F volume ∞).comp (σ.fourierMultiplierL1 F))
    (B := (TemperedDistribution.fourierMultiplierCLM F (σ : E → ℂ)).comp
      (Lp.toTemperedDistributionCLM F volume 1)) fun φ ↦ ?_) f
  -- On a Schwartz function `φ`, both sides are the `L²` multiplier of `φ`.
  have h₁₂ : (φ.toLp 1 : E → F) =ᵐ[volume] φ.toLp 2 :=
    (φ.coeFn_toLp one_ne_zero volume).trans (φ.coeFn_toLp two_ne_zero volume).symm
  simp only [ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply]
  rw [Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 h₁₂,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq _ σ.hasTemperateGrowth
      (σ.memLp ∞ ENNReal.top_ne_zero),
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
  exact σ.fourierMultiplierL1_ae_eq_fourierMultiplierCLM h₁₂

end InnerProductSpace

end SchwartzMap
