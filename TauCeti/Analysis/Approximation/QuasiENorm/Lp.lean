/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Approximation.QuasiENorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^p` quasi-norms

For every exponent $`p`, including the quasi-normed range $`0 < p < 1`, the seminorm
{name}`MeasureTheory.eLpNorm` is a quasi-norm on $`\operatorname{Lp}(E, p, \mu)`
({forward}`TauCeti.lpQuasiENorm`), whose quasi-triangle constant is at most Mathlib's
{forward_lean}`ENNReal.LpAddConst p`, that is $`2^{1 / p - 1}` for $`0 < p < 1` and $`1` otherwise
({forward}`TauCeti.K_lpQuasiENorm_le`). It is a $`\rho`-norm for $`\rho = \min 1 p`
({forward}`TauCeti.isRhoNorm_lpQuasiENorm`), and it is definite for $`p \ne 0`
({forward}`TauCeti.isDefinite_lpQuasiENorm`). With the counting measure on $`\mathbb{N}` this is the
quasi-norm of the sequence space $`\mathcal{l}^q`, for every $`0 < q \le \infty`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} (𝕜 : Type*) [MeasurableSpace α] [NormedField 𝕜] (E : Type*)
  [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] (p : ℝ≥0∞) (μ : Measure α)

/-- The *$`L^p` quasi-norm* $`f \mapsto \|f\|_{L^p}` on {lean}`Lp E p μ`, for every exponent
{lean}`p`. For $`0 < p < 1` it is not a norm, but it satisfies the quasi-triangle inequality with
Mathlib's constant {lean}`ENNReal.LpAddConst p` and the $`\rho`-triangle inequality with
$`\rho = \min 1 p`. -/
def lpQuasiENorm : QuasiENorm 𝕜 (Lp E p μ) where
  toFun f := eLpNorm f p μ
  map_smul' c f := by
    rw [eLpNorm_congr_ae (Lp.coeFn_smul c f)]
    exact eLpNorm_const_smul c f p μ
  exists_add_le' := ⟨(ENNReal.LpAddConst p).toNNReal, fun f g => by
    rw [eLpNorm_congr_ae (Lp.coeFn_add f g), ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top p).ne]
    exact eLpNorm_add_le' p⟩

variable {𝕜 E p μ}

@[simp]
theorem lpQuasiENorm_apply (f : Lp E p μ) : lpQuasiENorm 𝕜 E p μ f = eLpNorm f p μ :=
  (rfl)

/-- The quasi-triangle constant of the $`L^p` quasi-norm is at most {lean}`ENNReal.LpAddConst p`. -/
theorem K_lpQuasiENorm_le : ((lpQuasiENorm 𝕜 E p μ).K : ℝ≥0∞) ≤ ENNReal.LpAddConst p :=
  QuasiENorm.K_le _ (ENNReal.one_le_LpAddConst p) fun f g => by
    simp only [lpQuasiENorm_apply]
    rw [eLpNorm_congr_ae (Lp.coeFn_add f g)]
    exact eLpNorm_add_le' p

/-- The $`L^p` quasi-norm is a $`\rho`-norm for $`\rho = \min 1 p`. -/
theorem isRhoNorm_lpQuasiENorm : (lpQuasiENorm 𝕜 E p μ).IsRhoNorm (min 1 p).toReal := by
  refine (QuasiENorm.isRhoNorm_iff _).2 fun f g => ?_
  simp only [lpQuasiENorm_apply]
  rw [eLpNorm_congr_ae (Lp.coeFn_add f g)]
  exact eLpNorm_add_rpow_min_le _ _

/-- The $`L^p` quasi-norm is definite for $`p \ne 0`. -/
theorem isDefinite_lpQuasiENorm (hp : p ≠ 0) : (lpQuasiENorm 𝕜 E p μ).IsDefinite := by
  refine (QuasiENorm.isDefinite_iff _).2 fun f hf => ?_
  rw [lpQuasiENorm_apply, eLpNorm_eq_zero_iff hp] at hf
  exact Lp.eq_zero_iff_ae_eq_zero.2 hf

end TauCeti
