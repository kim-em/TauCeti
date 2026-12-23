/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.LpSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier multipliers with integrable symbols

A Fourier multiplier $`T_m f = \mathcal{F}^- (m \cdot \mathcal{F} f)` on $`L^2(E, F)` with a bounded
symbol $`m` maps $`L^2` to $`L^2`. If the symbol is moreover integrable and $`f \in L^1 \cap L^2`,
then $`\mathcal{F} f` is the Fourier integral of $`f`, bounded by $`\|f\|_1`, so
$`m \cdot \mathcal{F} f` is integrable and $`T_m f` is the inverse Fourier integral of an integrable
function. Hence $`T_m f` is essentially bounded:

$`\|T_m f\|_\infty \le \|m\|_1 \|f\|_1`

({forward}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_one`). It is the $`L^1`
counterpart of the bound $`\|T_m f\|_\infty \le \|m\|_2 \|f\|_2` for square-integrable symbols
({name}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two`): a multiplier whose
symbol differs from that of another by an integrable function differs from it, on $`L^1 \cap L^2`,
by an operator from $`L^1` to $`L^{\infty}`. Both are instances of the bound
$`\|T_m f\|_\infty \le \|\psi \cdot \mathcal{F} f\|_1`
({name}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_integrable`).
-/

public section

noncomputable section

open FourierTransform ENNReal

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- *The $`L^1 \to L^{\infty}` bound for an integrable symbol.* If the bounded symbol {lean}`m`
agrees almost everywhere with an integrable {lean}`ψ`, then
$`\|T_m f\|_\infty \le \|\psi\|_1 \|f\|_1` for every $`f \in L^2`. -/
theorem eLpNorm_fourierMultiplierCLM_top_le_of_memLp_one {m : Lp ℂ ∞ (volume : Measure E)}
    {ψ : E → ℂ} (hm : m =ᵐ[volume] ψ) (hψ : MemLp ψ 1 volume) (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fourierMultiplierCLM F m f) ∞ volume ≤ eLpNorm ψ 1 volume * eLpNorm f 1 volume := by
  by_cases hf : MemLp f 1 volume
  swap
  · -- If `f ∉ L¹`, the bound is trivial unless `ψ = 0`, and then `T_m = 0`.
    rw [(memLp_iff_eLpNorm_of_ne_zero one_ne_zero).not.1 hf |> not_lt_top_iff.1]
    by_cases hψ0 : eLpNorm ψ 1 volume = 0
    · have hm0 : m = 0 := Lp.ext <| hm.trans <|
        (eLpNorm_eq_zero_iff one_ne_zero).1 hψ0 |>.trans (Lp.coeFn_zero ℂ ∞ volume).symm
      rw [hm0, fourierMultiplierCLM_zero, zero_apply,
        eLpNorm_congr_ae (Lp.coeFn_zero F 2 volume), eLpNorm_zero]
      exact zero_le
    · rw [ENNReal.mul_top hψ0]
      exact le_top
  -- On `L¹ ∩ L²`, `𝓕 f` is the Fourier integral of `f`, which is bounded by `‖f‖₁`.
  have hfi : Integrable f volume := memLp_one_iff_integrable.1 hf
  have hF : ⇑(𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕 (f : E → F) := by
    simpa only [Lp.toLp_coeFn] using hfi.coeFn_fourier_toLp (Lp.memLp f)
  set g : E → F := fun ξ ↦ ψ ξ • 𝓕 f ξ
  have hgψ : eLpNorm g 1 volume ≤ eLpNorm ψ 1 volume * eLpNorm f 1 volume :=
    calc eLpNorm g 1 volume ≤ eLpNorm ψ 1 volume * eLpNorm (⇑(𝓕 f : Lp F 2 volume)) ∞ volume :=
          eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 1 (Lp.aestronglyMeasurable _)
      _ ≤ eLpNorm ψ 1 volume * eLpNorm f 1 volume := by
          rw [eLpNorm_congr_ae hF]
          gcongr
          exact TauCeti.eLpNorm_fourier_top_le _
  have hg₁ : MemLp g 1 volume := (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 <|
    hgψ.trans_lt (ENNReal.mul_lt_top hψ.eLpNorm_lt_top hf.eLpNorm_lt_top)
  exact (eLpNorm_fourierMultiplierCLM_top_le_of_integrable hm
    (memLp_one_iff_integrable.1 hg₁)).trans hgψ

end MeasureTheory.Lp
