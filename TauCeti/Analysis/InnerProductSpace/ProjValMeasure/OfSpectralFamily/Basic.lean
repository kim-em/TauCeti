/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralFamily
public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagonal Lebesgue–Stieltjes measures of a spectral family

This file starts the inverse construction, from a spectral family $`E`
({name}`TauCeti.SpectralFamily`) to a projection-valued measure, with its scalar part. Increasing
projections satisfy $`E(s) E(t) = E(s)` for $`s \le t`
({name}`TauCeti.SpectralFamily.mul_eq_left_of_le`), so $`t \mapsto \|E(t) \xi\|^2` is increasing; it
is right-continuous, hence a Stieltjes function ({forward}`TauCeti.SpectralFamily.stieltjes`). Its
Lebesgue–Stieltjes measure is the *diagonal measure* $`\mu_{\xi}` of $`E`
({forward}`TauCeti.SpectralFamily.diag`), with

* $`\mu_{\xi}((a, b]) = \|E(b) \xi\|^2 - \|E(a) \xi\|^2`
  ({forward}`TauCeti.SpectralFamily.diag_Ioc`),
* $`\mu_{\xi}((-\infty, t]) = \|E(t) \xi\|^2` ({forward}`TauCeti.SpectralFamily.diag_Iic`),
* total mass $`\|\xi\|^2` ({forward}`TauCeti.SpectralFamily.diag_univ`,
  {forward}`TauCeti.SpectralFamily.diag_real_univ`),
* $`\mu_{c \xi} = |c|^2 \mu_{\xi}` ({forward}`TauCeti.SpectralFamily.diag_smul`).

For the spectral family $`E(t) = P((-\infty, t])` of a projection-valued measure $`P` on
$`\mathbb{R}` ({name}`TauCeti.ProjValMeasure.spectralFamily`) these are the diagonal measures of
$`P` ({forward}`TauCeti.ProjValMeasure.diag_spectralFamily`).

## References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, 2009, §3.1, equation (3.14) and the
  inverse construction on p. 89.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

namespace SpectralFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (E : SpectralFamily H)

/-- The *diagonal Stieltjes function* $`t \mapsto \|E(t) \xi\|^2` of a spectral family. -/
noncomputable def stieltjes (ξ : H) : StieltjesFunction ℝ where
  toFun t := ‖E t ξ‖ ^ 2
  mono' := E.monotone_norm_sq_apply ξ
  right_continuous' t := continuousWithinAt_Ioi_iff_Ici.1 <|
    ((continuous_norm.tendsto _).pow 2).comp (E.tendsto_nhdsGT t ξ)

/-- The diagonal Stieltjes function at {lean}`t` is $`\|E(t) \xi\|^2`. -/
@[simp]
theorem stieltjes_apply (ξ : H) (t : ℝ) : E.stieltjes ξ t = ‖E t ξ‖ ^ 2 :=
  (rfl)

/-- The diagonal Stieltjes function is $`t \mapsto \|E(t) \xi\|^2`. -/
theorem coe_stieltjes (ξ : H) : ⇑(E.stieltjes ξ) = fun t ↦ ‖E t ξ‖ ^ 2 :=
  funext (E.stieltjes_apply ξ)

/-- The diagonal Stieltjes function tends to $`0` at $`-\infty`. -/
theorem tendsto_stieltjes_atBot (ξ : H) : Tendsto (E.stieltjes ξ) atBot (𝓝 0) := by
  rw [coe_stieltjes]
  simpa [Function.comp_def] using ((continuous_norm.tendsto (0 : H)).pow 2).comp (E.tendsto_atBot ξ)

/-- The diagonal Stieltjes function tends to $`\|\xi\|^2` at $`+\infty`. -/
theorem tendsto_stieltjes_atTop (ξ : H) : Tendsto (E.stieltjes ξ) atTop (𝓝 (‖ξ‖ ^ 2)) := by
  rw [coe_stieltjes]
  exact ((continuous_norm.tendsto _).pow 2).comp (E.tendsto_atTop ξ)

/-- The *diagonal measure* $`\mu_{\xi}` of a spectral family: the Lebesgue–Stieltjes measure of
$`t \mapsto \|E(t) \xi\|^2`. -/
noncomputable def diag (ξ : H) : Measure ℝ :=
  (E.stieltjes ξ).measure

/-- The diagonal measure $`\mu_{\xi}` is the Lebesgue–Stieltjes measure of
$`t \mapsto \|E(t) \xi\|^2`. -/
theorem diag_def (ξ : H) : E.diag ξ = (E.stieltjes ξ).measure :=
  (rfl)

/-- $`\mu_{\xi}((a, b]) = \|E(b) \xi\|^2 - \|E(a) \xi\|^2`. -/
@[simp]
theorem diag_Ioc (ξ : H) (a b : ℝ) :
    E.diag ξ (Ioc a b) = ENNReal.ofReal (‖E b ξ‖ ^ 2 - ‖E a ξ‖ ^ 2) :=
  (E.stieltjes ξ).measure_Ioc a b

/-- $`\mu_{\xi}((-\infty, t]) = \|E(t) \xi\|^2`. -/
@[simp]
theorem diag_Iic (ξ : H) (t : ℝ) : E.diag ξ (Iic t) = ‖E t ξ‖ₑ ^ 2 := by
  rw [diag_def, (E.stieltjes ξ).measure_Iic (E.tendsto_stieltjes_atBot ξ), stieltjes_apply,
    sub_zero, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The total mass of the diagonal measure $`\mu_{\xi}` as a real number is $`\|\xi\|^2`. -/
@[simp]
theorem diag_real_univ (ξ : H) : (E.diag ξ).real univ = ‖ξ‖ ^ 2 := by
  rw [measureReal_def, diag_def, (E.stieltjes ξ).measure_univ (E.tendsto_stieltjes_atBot ξ)
    (E.tendsto_stieltjes_atTop ξ), sub_zero, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The diagonal measure $`\mu_{\xi}` has total mass $`\|\xi\|^2`. -/
@[simp]
theorem diag_univ (ξ : H) : E.diag ξ univ = ‖ξ‖ₑ ^ 2 := by
  rw [diag_def, (E.stieltjes ξ).measure_univ (E.tendsto_stieltjes_atBot ξ)
    (E.tendsto_stieltjes_atTop ξ), sub_zero, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

instance instIsFiniteMeasureDiag (ξ : H) : IsFiniteMeasure (E.diag ξ) :=
  ⟨by simp⟩

/-- The diagonal measure at {lean}`t` as a real number: $`\mu_{\xi}((-\infty, t]) = \|E(t) \xi\|^2`.
-/
theorem diag_real_Iic (ξ : H) (t : ℝ) : (E.diag ξ).real (Iic t) = ‖E t ξ‖ ^ 2 := by
  rw [measureReal_def, diag_Iic, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The diagonal measures are at most the total mass: $`\mu_{\xi}(B) \le \|\xi\|^2`. -/
theorem diag_real_le (ξ : H) (B : Set ℝ) : (E.diag ξ).real B ≤ ‖ξ‖ ^ 2 :=
  (measureReal_mono (subset_univ B)).trans_eq (E.diag_real_univ ξ)

/-- $`\mu_{c \xi} = |c|^2 \mu_{\xi}`. -/
theorem diag_smul (c : ℂ) (ξ : H) : E.diag (c • ξ) = (‖c‖ₑ ^ 2) • E.diag ξ := by
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [_root_.smul_apply, diag_Iic, diag_Iic, map_smul, eNorm_smul, mul_pow, smul_eq_mul]

/-- $`\mu_{c \xi} = \mu_{\xi}` for a unimodular scalar {lean}`c`. -/
theorem diag_smul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) (ξ : H) : E.diag (c • ξ) = E.diag ξ := by
  rw [diag_smul, ← ofReal_norm, hc, ENNReal.ofReal_one, one_pow, one_smul]

/-- $`\mu_{-\xi} = \mu_{\xi}`. -/
@[simp]
theorem diag_neg (ξ : H) : E.diag (-ξ) = E.diag ξ := by
  simpa using E.diag_smul_of_norm_eq_one (c := -1) (by simp) ξ

end SpectralFamily

namespace ProjValMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : ProjValMeasure ℝ H)

/-- The diagonal measures of the spectral family of {lean}`P` are the diagonal measures of
{lean}`P`. -/
@[simp]
theorem diag_spectralFamily (ξ : H) : P.spectralFamily.diag ξ = P.diag ξ := by
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [SpectralFamily.diag_Iic, spectralFamily_apply, P.enorm_sq_proj_apply]

end ProjValMeasure

end TauCeti
