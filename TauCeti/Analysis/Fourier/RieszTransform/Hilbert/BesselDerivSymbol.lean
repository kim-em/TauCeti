/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic
public import Mathlib.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Inner
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplier $`\xi (1 + \xi^2)^{-1/2}` and the Hilbert transform

On the line, the derivative composed with the Bessel potential of order $`-1` is
$`\partial J^{-1} = 2\pi i T`, where $`T` is the Fourier multiplier with the bounded symbol
$`\xi (1 + \xi^2)^{-1/2}` ({forward}`TauCeti.besselDerivSymbol`). At high frequencies this symbol
tends to $`\operatorname{sign}(\xi)`, the symbol of $`i H` with $`H` the Hilbert transform, and the
difference $`\xi (1 + \xi^2)^{-1/2} - \operatorname{sign}(\xi)`
({forward}`TauCeti.besselDerivSymbolSubSign`) is at most $`(1 + \xi^2)^{-1}` in absolute value
({forward}`TauCeti.norm_besselDerivSymbolSubSign_le`). So it is integrable, square integrable and
bounded, and on $`L^2`

$`T = i H + S`

where $`S` is the multiplier with this difference as symbol
({forward}`TauCeti.fourierMultiplierCLM_besselDerivSymbol_eq`). This is how the endpoint behaviour
of $`H` transfers to $`\partial J^{-1}`: $`S` maps $`L^1 \cap L^2` and $`L^2` into $`L^{\infty}`
({name (scope := "TauCeti.Analysis.Fourier.L2Multiplier.IntegrableSymbol")}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_one`,
{name (scope := "TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol")}`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two`).

Since $`J = J^{-1} (1 - (2\pi)^{-2} \partial^2)` on the line, the Bessel potential $`J` of order one
of a tempered distribution $`U` whose derivative is an $`L^2` function $`G` is
$`J U = J^{-1} U - (2\pi)^{-2} (2\pi i) T G`
({forward}`TauCeti.besselPotential_one_eq_of_lineDerivOp_eq`).

## References

* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter V, §3
  (Bessel potentials), and Chapter II, §1 (the Hilbert transform).
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution
open scoped ENNReal Real LineDeriv Laplacian SchwartzMap

namespace TauCeti

/-- The symbol $`\xi (1 + \xi^2)^{-1/2}` of $`(2\pi i)^{-1} \partial J^{-1}` on the line, in the
form in which {name}`TemperedDistribution.besselPotential_neg_one_lineDerivOp_eq` writes it. -/
abbrev besselDerivSymbol (ξ : ℝ) : ℂ :=
  ((inner ℝ ξ (1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)

/-- The symbol $`\xi (1 + \xi^2)^{-1/2}` is bounded by $`1`. -/
theorem memLp_top_besselDerivSymbol : MemLp besselDerivSymbol ∞ volume :=
  (memLp_top_inner_mul_one_add_norm_sq_rpow_neg_half (1 : ℝ) volume).ofReal

/-- The difference $`\xi (1 + \xi^2)^{-1/2} - \operatorname{sign}(\xi)` between
{name}`TauCeti.besselDerivSymbol` and the symbol $`\operatorname{sign}(\xi)` of $`i H`, where $`H`
is the Hilbert transform. -/
def besselDerivSymbolSubSign (ξ : ℝ) : ℂ := besselDerivSymbol ξ - Real.sign ξ

/-- {name}`TauCeti.besselDerivSymbolSubSign` is {name}`TauCeti.besselDerivSymbol` minus
$`\operatorname{sign}(\xi)`. -/
theorem besselDerivSymbolSubSign_apply (ξ : ℝ) :
    besselDerivSymbolSubSign ξ = besselDerivSymbol ξ - Real.sign ξ :=
  (rfl)

/-- {name}`TauCeti.besselDerivSymbolSubSign` is the complexification of the real function estimated
in {name}`TauCeti.abs_inner_mul_one_add_norm_sq_rpow_neg_half_sub_mul_sign_le` at $`v = 1`. -/
private theorem besselDerivSymbolSubSign_eq_ofReal (ξ : ℝ) :
    besselDerivSymbolSubSign ξ =
      ((inner ℝ ξ (1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) - 1 * Real.sign ξ : ℝ) : ℂ) := by
  rw [besselDerivSymbolSubSign_apply, besselDerivSymbol]
  push_cast
  ring

/-- The symbol $`\xi (1 + \xi^2)^{-1/2}` differs from $`\operatorname{sign}(\xi)` by at most
$`(1 + \xi^2)^{-1}`. -/
theorem norm_besselDerivSymbolSubSign_le (ξ : ℝ) :
    ‖besselDerivSymbolSubSign ξ‖ ≤ (1 + ξ ^ 2)⁻¹ := by
  rw [besselDerivSymbolSubSign_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
  simpa using abs_inner_mul_one_add_norm_sq_rpow_neg_half_sub_mul_sign_le 1 ξ

/-- The difference $`\xi (1 + \xi^2)^{-1/2} - \operatorname{sign}(\xi)` is integrable. -/
theorem memLp_one_besselDerivSymbolSubSign : MemLp besselDerivSymbolSubSign 1 volume := by
  rw [funext besselDerivSymbolSubSign_eq_ofReal]
  exact memLp_one_iff_integrable.2
    (integrable_inner_mul_one_add_norm_sq_rpow_neg_half_sub_mul_sign 1).ofReal

/-- The difference $`\xi (1 + \xi^2)^{-1/2} - \operatorname{sign}(\xi)` is bounded by $`1`. -/
theorem memLp_top_besselDerivSymbolSubSign : MemLp besselDerivSymbolSubSign ∞ volume :=
  memLp_top_of_bound memLp_one_besselDerivSymbolSubSign.aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ (norm_besselDerivSymbolSubSign_le ξ).trans
      (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ξ])))

/-- The difference $`\xi (1 + \xi^2)^{-1/2} - \operatorname{sign}(\xi)` is square integrable. -/
theorem memLp_two_besselDerivSymbolSubSign : MemLp besselDerivSymbolSubSign 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    memLp_one_besselDerivSymbolSubSign.aestronglyMeasurable).2
      (integrable_inv_one_add_sq.mono'
        (memLp_one_besselDerivSymbolSubSign.aestronglyMeasurable.norm.pow 2)
        (ae_of_all _ fun ξ ↦ ?_))
  have h := norm_besselDerivSymbolSubSign_le ξ
  have h₁ : (1 + ξ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ξ])
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.trans h₁)).trans h

/-- *$`T = i H + S`.* On $`L^2(\mathbb{R})`, the multiplier with symbol $`\xi (1 + \xi^2)^{-1/2}` is
$`i` times the Hilbert transform plus the multiplier with the integrable symbol
{name}`TauCeti.besselDerivSymbolSubSign`. -/
theorem fourierMultiplierCLM_besselDerivSymbol_eq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbol.toLp _) f =
      Complex.I • rieszTransform ℂ (1 : ℝ) f +
        Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbolSubSign.toLp _) f := by
  have hσ : memLp_top_besselDerivSymbol.toLp _ =
      Complex.I • rieszSymbolLp (1 : ℝ) + memLp_top_besselDerivSymbolSubSign.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [memLp_top_besselDerivSymbol.coeFn_toLp,
      Lp.coeFn_add (Complex.I • rieszSymbolLp 1) (memLp_top_besselDerivSymbolSubSign.toLp _),
      Lp.coeFn_smul Complex.I (rieszSymbolLp (1 : ℝ)), coeFn_rieszSymbolLp (1 : ℝ),
      memLp_top_besselDerivSymbolSubSign.coeFn_toLp] with ξ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, Pi.smul_apply, h₄, h₅, besselDerivSymbolSubSign_apply,
      rieszSymbol_real, smul_eq_mul]
    push_cast
    linear_combination (Real.sign ξ : ℂ) * Complex.I_sq
  rw [hσ, Lp.fourierMultiplierCLM_add, Lp.fourierMultiplierCLM_smul, rieszTransform_def,
    add_apply, smul_apply]

/-- *$`J` through $`J^{-1}` and $`T` on the line.* If the derivative of a tempered distribution
{lean}`U` on $`\mathbb{R}` is an $`L^2` function {lean}`G`, then
$`J U = J^{-1} U - (2\pi)^{-2} (2\pi i) T G`, where $`J` is the Bessel potential of order one and
$`T` is the multiplier with symbol $`\xi (1 + \xi^2)^{-1/2}`: on the line
$`J = J^{-1} (1 - (2\pi)^{-2} \partial^2)` and $`J^{-1} \partial = 2\pi i T`. -/
theorem besselPotential_one_eq_of_lineDerivOp_eq {U : 𝓢'(ℝ, ℂ)}
    {G : Lp ℂ 2 (volume : Measure ℝ)} (hU : ∂_{(1 : ℝ)} U = G) :
    besselPotential ℝ ℂ 1 U = besselPotential ℝ ℂ (-1) U - ((2 * π) ^ 2)⁻¹ •
      (2 * π * Complex.I) •
        (Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbol.toLp _) G : 𝓢'(ℝ, ℂ)) := by
  have hΔ : Δ U = ∂_{(1 : ℝ)} (G : 𝓢'(ℝ, ℂ)) := by
    simp [laplacian_eq_sum (OrthonormalBasis.singleton (Fin 1) ℝ), hU]
  have hJ : besselPotential ℝ ℂ 1 U = besselPotential ℝ ℂ (-1) (besselPotential ℝ ℂ 2 U) := by
    rw [besselPotential_besselPotential_apply]
    norm_num
  rw [hJ, besselPotential_two_eq_sub_laplacian, map_sub, hΔ,
    ContinuousLinearMap.map_smul_of_tower, besselPotential_neg_one_lineDerivOp_eq,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq (F := ℂ) (g := besselDerivSymbol)
      (hg := by fun_prop) (hg' := memLp_top_besselDerivSymbol) (f := G)]

end TauCeti
