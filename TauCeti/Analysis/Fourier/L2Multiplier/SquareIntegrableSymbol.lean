/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.LpSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier multipliers with square-integrable symbols

A Fourier multiplier $`T_m f = \mathcal{F}^- (m \cdot \mathcal{F} f)` on $`L^2(E, F)` with a bounded
symbol $`m` maps $`L^2` to $`L^2`. If the symbol is moreover square integrable, then
$`m \cdot \mathcal{F} f` is integrable for every $`f \in L^2` by the Cauchy–Schwarz inequality, so
$`T_m f` is the inverse Fourier integral of an integrable function and hence essentially bounded:

$`\|T_m f\|_\infty \le \|m\|_2 \|f\|_2`

({forward}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two`). This is how a
multiplier is shown to differ from another one by an operator from $`L^2` to $`L^{\infty}`: the
difference of the symbols only has to be square integrable.

Both this bound and its $`L^1` counterpart for integrable symbols come from the general estimate
$`\|T_m f\|_\infty \le \|\psi \cdot \mathcal{F} f\|_1` whenever $`m = \psi` almost everywhere and
$`\psi \cdot \mathcal{F} f` is integrable
({forward}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_integrable`). It rests on the
identity of $`T_m f` with the inverse Fourier integral of $`\psi \cdot \mathcal{F} f`
({forward}`MeasureTheory.Lp.coeFn_fourierMultiplierCLM_of_integrable`).
-/

public section

noncomputable section

open FourierTransform ENNReal

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- *An integrable multiplied transform is an inverse Fourier integral.* If the bounded symbol
{lean}`m` agrees almost everywhere with {lean}`ψ` and $`\psi \cdot \mathcal{F} f` is integrable,
then $`T_m f` agrees almost everywhere with the inverse Fourier integral of
$`\psi \cdot \mathcal{F} f`. -/
theorem coeFn_fourierMultiplierCLM_of_integrable {m : Lp ℂ ∞ (volume : Measure E)}
    {ψ : E → ℂ} (hm : m =ᵐ[volume] ψ) {f : Lp F 2 (volume : Measure E)}
    (hg : Integrable (fun ξ ↦ ψ ξ • 𝓕 f ξ) volume) :
    fourierMultiplierCLM F m f =ᵐ[volume] 𝓕⁻ (fun ξ ↦ ψ ξ • 𝓕 f ξ) := by
  set g : E → F := fun ξ ↦ ψ ξ • 𝓕 f ξ
  have hgm : ⇑(m • 𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume] g := by
    filter_upwards [coeFn_lpSMul (r := 2) m (𝓕 f), hm] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply', h₂]
  have hg₂ : MemLp g 2 volume := (Lp.memLp _).ae_eq hgm
  have hT : fourierMultiplierCLM F m f = 𝓕⁻ (hg₂.toLp g) := by
    rw [fourierMultiplierCLM_apply]
    exact congrArg 𝓕⁻ (Lp.ext (hgm.trans hg₂.coeFn_toLp.symm))
  rw [hT]
  exact hg.coeFn_fourierInv_toLp hg₂

/-- *The $`L^{\infty}` bound for an integrable multiplied transform.* If the bounded symbol
{lean}`m` agrees almost everywhere with {lean}`ψ` and $`\psi \cdot \mathcal{F} f` is integrable,
then $`T_m f` is the inverse Fourier integral of $`\psi \cdot \mathcal{F} f`, so
$`\|T_m f\|_\infty \le \|\psi \cdot \mathcal{F} f\|_1`. -/
theorem eLpNorm_fourierMultiplierCLM_top_le_of_integrable {m : Lp ℂ ∞ (volume : Measure E)}
    {ψ : E → ℂ} (hm : m =ᵐ[volume] ψ) {f : Lp F 2 (volume : Measure E)}
    (hg : Integrable (fun ξ ↦ ψ ξ • 𝓕 f ξ) volume) :
    eLpNorm (fourierMultiplierCLM F m f) ∞ volume ≤ eLpNorm (fun ξ ↦ ψ ξ • 𝓕 f ξ) 1 volume := by
  set g : E → F := fun ξ ↦ ψ ξ • 𝓕 f ξ
  have hTg : ⇑(fourierMultiplierCLM F m f) =ᵐ[volume] 𝓕 g ∘ Neg.neg := by
    filter_upwards [coeFn_fourierMultiplierCLM_of_integrable hm hg] with x hx
    rw [hx, Real.fourierInv_eq_fourier_neg, Function.comp_apply]
  calc eLpNorm (fourierMultiplierCLM F m f) ∞ volume = eLpNorm (𝓕 g) ∞ volume := by
        rw [eLpNorm_congr_ae hTg, eLpNorm_comp_measurePreserving
          hg.continuous_fourier.aestronglyMeasurable (Measure.measurePreserving_neg volume)]
    _ ≤ eLpNorm g 1 volume := TauCeti.eLpNorm_fourier_top_le g

/-- *The $`L^2 \to L^{\infty}` bound for a square-integrable symbol.* If the bounded symbol
{lean}`m` agrees almost everywhere with a square-integrable {lean}`ψ`, then
$`\|T_m f\|_\infty \le \|\psi\|_2 \|f\|_2` for every $`f \in L^2`. -/
theorem eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two {m : Lp ℂ ∞ (volume : Measure E)}
    {ψ : E → ℂ} (hm : m =ᵐ[volume] ψ) (hψ : MemLp ψ 2 volume) (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fourierMultiplierCLM F m f) ∞ volume ≤ eLpNorm ψ 2 volume * eLpNorm f 2 volume :=
  calc eLpNorm (fourierMultiplierCLM F m f) ∞ volume ≤ eLpNorm (fun ξ ↦ ψ ξ • 𝓕 f ξ) 1 volume :=
        eLpNorm_fourierMultiplierCLM_top_le_of_integrable hm
          (memLp_one_iff_integrable.1 (hψ.smul (r := 1) (Lp.memLp (𝓕 f))))
    _ ≤ eLpNorm ψ 2 volume * eLpNorm (⇑(𝓕 f : Lp F 2 (volume : Measure E))) 2 volume :=
        eLpNorm_smul_le_mul_eLpNorm hψ.aestronglyMeasurable (Lp.aestronglyMeasurable _)
    _ = eLpNorm ψ 2 volume * eLpNorm f 2 volume := by rw [Lp.eLpNorm_fourier_eq, Lp.eNorm_def]

end MeasureTheory.Lp
