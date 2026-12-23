/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Extended Schatten gauges of diagonal operators

On $`\mathcal{l}^2(\mathbb{N})` the diagonal operator with decreasing nonnegative coefficients $`c`
has approximation numbers $`a_n = c_n` ({name}`lp.singularValue_diagonalCLM_ofAntitone`), so its
extended Schatten gauge is $`(\Sigma c_n^p)^{1/p}` for $`p < \infty`
({forward}`TauCeti.schattenGauge_diagonalCLM_ofAntitone_of_ne_top`), with $`p`-th power
$`\Sigma c_n^p` ({forward}`TauCeti.rpow_schattenGauge_diagonalCLM_ofAntitone_of_ne_top`); at
$`p = \infty` it is $`c_0` when $`c_n \to 0`, the operator being compact
({forward}`TauCeti.schattenGauge_top_diagonalCLM_ofAntitone_of_tendsto`), and $`\infty` otherwise
({forward}`TauCeti.schattenGauge_top_diagonalCLM_ofAntitone_of_not_tendsto`).
-/

public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology lp

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] {c : ℕ → ℝ≥0}

/-- For $`p < \infty`, the extended Schatten {lean}`p`-gauge of the diagonal operator on
$`\mathcal{l}^2(\mathbb{N})` with decreasing coefficients {lean}`c` is $`(\Sigma' c_n^p)^{1/p}`. -/
theorem schattenGauge_diagonalCLM_ofAntitone_of_ne_top (hc : Antitone c) (hp' : p ≠ ∞) :
    schattenGauge p (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) =
      (∑' n, (c n : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
  simp only [schattenGauge_eq_tsum_of_ne_top p hp', lp.singularValue_diagonalCLM_ofAntitone]

/-- For $`p < \infty`, the {lean}`p`-th power of the extended Schatten {lean}`p`-gauge of the
diagonal operator on $`\mathcal{l}^2(\mathbb{N})` with decreasing coefficients {lean}`c` is
$`\Sigma' c_n^p`. -/
theorem rpow_schattenGauge_diagonalCLM_ofAntitone_of_ne_top (hc : Antitone c) (hp' : p ≠ ∞) :
    schattenGauge p (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) ^ p.toReal =
      ∑' n, (c n : ℝ≥0∞) ^ p.toReal := by
  simp only [rpow_schattenGauge_of_ne_top p hp', lp.singularValue_diagonalCLM_ofAntitone]

/-- If decreasing coefficients {lean}`c` tend to zero, the extended Schatten $`\infty`-gauge of the
diagonal operator on $`\mathcal{l}^2(\mathbb{N})` with coefficients {lean}`c` is $`c_0`, its
operator norm. -/
theorem schattenGauge_top_diagonalCLM_ofAntitone_of_tendsto (hc : Antitone c)
    (h : Tendsto c atTop (𝓝 0)) :
    schattenGauge ∞ (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) = c 0 := by
  have hd : Tendsto (fun n ↦ ‖lp.ofAntitone 𝕜 hc n‖) cofinite (𝓝 0) := by
    simpa [lp.norm_ofAntitone_apply, Nat.cofinite_eq_atTop] using NNReal.tendsto_coe.2 h
  rw [schattenGauge_top_of_isCompactOperator (lp.isCompactOperator_diagonalCLM _ hd),
    eNorm_eq_nnNorm, ← ContinuousLinearMap.singularValue_zero,
    lp.singularValue_diagonalCLM_ofAntitone]

/-- If decreasing coefficients {lean}`c` do not tend to zero, the diagonal operator on
$`\mathcal{l}^2(\mathbb{N})` with coefficients {lean}`c` is not compact, so its extended Schatten
$`\infty`-gauge is $`\infty`. -/
theorem schattenGauge_top_diagonalCLM_ofAntitone_of_not_tendsto (hc : Antitone c)
    (h : ¬Tendsto c atTop (𝓝 0)) :
    schattenGauge ∞ (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) = ∞ := by
  have hs : (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)).singularValue = c :=
    funext (lp.singularValue_diagonalCLM_ofAntitone hc)
  exact schattenGauge_top_of_not_isCompactOperator fun hK ↦ h (hs ▸ hK.tendsto_singularValue)

end TauCeti
