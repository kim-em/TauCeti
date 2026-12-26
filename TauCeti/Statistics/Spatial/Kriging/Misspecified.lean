/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Simple
import scripts.DocRoles

set_option doc.verso true

/-!
# Prediction under a misspecified second-order structure

Let the observations $`Y` and the predictand $`\psi` be centred and square integrable under a true
law $`P_0` and a presumed law $`P_1`, and let the second moments under the two laws be comparable on
the linear span of $`\psi` and $`Y`: $`a E_0 h^2 \le E_1 h^2 \le b E_0 h^2` with $`a > 0`. Write
$`e_0` and $`e_1` for the errors of the best affine predictors computed under $`P_0` and $`P_1`.
Assume $`E_0 e_0^2 > 0`. Then

* $`E_0 e_1^2 = E_0 e_0^2 + E_0 (e_1 - e_0)^2` (Pythagoras: $`e_1 - e_0` is a combination of the
  observations);
* $`E_0 e_1^2 / E_0 e_0^2 \le 1 + (b - a)^2 / (4ab)` (Cleveland's bound on the loss of efficiency);
* $`a \le E_1 e_1^2 / E_0 e_1^2 \le b` (the presumed mean squared error of the presumed predictor is
  comparable with its true one).

If instead $`E_1 h^2 \le E_0 h^2` on the span (with $`Y` and $`\psi` centred under $`P_0`), then
$`E_1 e_1^2 \le E_1 e_0^2 \le E_0 e_0^2 \le E_0 e_1^2`; and if the two laws have the same null
combinations in the span, then $`E_0 e_0^2 = 0` exactly when $`E_0 e_1^2`, $`E_1 e_0^2` and
$`E_1 e_1^2` all vanish.

## Main results

* {forward}`TauCeti.misspecified_prediction_bounds`: the three statements for the prediction errors.
* {forward}`TauCeti.misspecified_prediction_chain`: the ordered comparison of the two errors under
  the two laws.
* {forward}`TauCeti.misspecified_prediction_eq_zero_iff`: $`E_0 e_0^2 = 0` exactly when
  $`E_0 e_1^2`, $`E_1 e_0^2` and $`E_1 e_1^2` all vanish.

## References

* M. L. Stein, _Interpolation of Spatial Data: Some Theory for Kriging_, Springer Series in
  Statistics, Springer, 1999, §3.2: (1), p. 58; (3)–(4), p. 59; Theorem 1, (5), p. 60, with its
  proof on pp. 60–61; the chain before (6), p. 61, and Exercise 1, p. 61.

## Provenance

{forward}`TauCeti.misspecified_prediction_bounds` is adapted from
[MSSS/Geostatistics/Equivalence.lean](https://github.com/bjbraams/lean-MSSS/blob/main/MSSS/Geostatistics/Equivalence.lean)
in B. Braams, [lean-MSSS](https://github.com/bjbraams/lean-MSSS)
({url}`https://github.com/bjbraams/lean-MSSS`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P₀ P₁ : Measure Ω}

variable {ι : Type*} [Fintype ι]

/-- *Pythagoras, Cleveland's bound and the presumed-error bounds.* Let the observations {lean}`Y`
and the predictand {lean}`ψ` be centred and square integrable under the true law {lean}`P₀` and the
presumed law {lean}`P₁`, and let $`a \le E_1 h^2 / E_0 h^2 \le b` for every $`h` in their linear
span with $`E_0 h^2 > 0`. With $`e_j` the error of the best affine predictor computed under $`P_j`,
assume $`a > 0` and $`E_0 e_0^2 > 0`. Then
$`1 \le E_0 e_1^2 / E_0 e_0^2 = 1 + E_0 (e_1 - e_0)^2 / E_0 e_0^2 \le 1 + (b - a)^2 / (4ab)` and
$`a \le E_1 e_1^2 / E_0 e_1^2 \le b`. -/
theorem misspecified_prediction_bounds [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Y : ι → Ω → ℝ} {ψ : Ω → ℝ} (hY₀ : ∀ i, MemLp (Y i) 2 P₀) (hY₁ : ∀ i, MemLp (Y i) 2 P₁)
    (hψ₀ : MemLp ψ 2 P₀) (hψ₁ : MemLp ψ 2 P₁) (hcY₀ : ∀ i, P₀[Y i] = 0)
    (hcY₁ : ∀ i, P₁[Y i] = 0) (hcψ₀ : P₀[ψ] = 0) (hcψ₁ : P₁[ψ] = 0) {a b : ℝ} (ha : 0 < a)
    (hcomp : ∀ (c₀ : ℝ) (c : ι → ℝ),
      0 < ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₀ →
        a * ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₀ ≤
            ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₁ ∧
          ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₁ ≤
            b * ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₀)
    (he : 0 < ∫ ω, predictionError P₀ Y ψ ω ^ 2 ∂P₀) :
    let e₀ := predictionError P₀ Y ψ
    let e₁ := predictionError P₁ Y ψ
    1 ≤ (∫ ω, e₁ ω ^ 2 ∂P₀) / ∫ ω, e₀ ω ^ 2 ∂P₀ ∧
      (∫ ω, e₁ ω ^ 2 ∂P₀) / (∫ ω, e₀ ω ^ 2 ∂P₀) =
        1 + (∫ ω, (e₁ ω - e₀ ω) ^ 2 ∂P₀) / ∫ ω, e₀ ω ^ 2 ∂P₀ ∧
      (∫ ω, e₁ ω ^ 2 ∂P₀) / (∫ ω, e₀ ω ^ 2 ∂P₀) ≤ 1 + (b - a) ^ 2 / (4 * a * b) ∧
      a ≤ (∫ ω, e₁ ω ^ 2 ∂P₁) / ∫ ω, e₁ ω ^ 2 ∂P₀ ∧
      (∫ ω, e₁ ω ^ 2 ∂P₁) / (∫ ω, e₁ ω ^ 2 ∂P₀) ≤ b := by
  dsimp only
  -- `e₁ = e₀ + d`, where `d` is the difference of the two predictors.
  let u : ι → ℝ := (bestAffineWeights P₀ Y ψ).2 - (bestAffineWeights P₁ Y ψ).2
  have he₀ := predictionError_apply_of_integral_eq_zero hY₀ hψ₀ hcY₀ hcψ₀
  have hrel (ω : Ω) :
      predictionError P₁ Y ψ ω = predictionError P₀ Y ψ ω + (0 + ∑ i, u i * Y i ω) := by
    simp only [u, he₀, predictionError_apply_of_integral_eq_zero hY₁ hψ₁ hcY₁ hcψ₁,
      Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have hLp₀ := memLp_predictionError hY₀ hψ₀ P₀
  have hor₀ := integral_predictionError_mul hY₀ hψ₀ 0 u
  have hor₁ := integral_predictionError_mul hY₁ hψ₁ 0 u
  simp only [hrel] at hor₁
  have key := hLp₀.integral_add_sq_div_bounds (b := b) (memLp_predictionError hY₁ hψ₁ P₀)
    (memLp_const_add_sum_mul hY₀ 0 u) (memLp_const_add_sum_mul hY₁ 0 u) hor₀ hor₁ ha he fun t ↦ ?_
  · simpa only [hrel, add_sub_cancel_left] using key
  · have hspan (ω : Ω) : predictionError P₀ Y ψ ω + t * (0 + ∑ i, u i * Y i ω) =
        1 * ψ ω + ∑ i, (t * u i - (bestAffineWeights P₀ Y ψ).2 i) * Y i ω := by
      simp only [he₀, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    simp only [hspan]
    refine hcomp 1 _ ?_
    simp only [← hspan]
    rw [hLp₀.integral_add_const_mul_sq (memLp_const_add_sum_mul hY₀ 0 u), hor₀, mul_zero, add_zero]
    exact add_pos_of_pos_of_nonneg he
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- *Ordered comparison of the two predictors.* Let the observations {lean}`Y` and the predictand
{lean}`ψ` be square integrable under the true law {lean}`P₀` and the presumed law {lean}`P₁`, and
centred under {lean}`P₀`, and let the presumed second moments be at most the true ones on the linear
span of {lean}`ψ` and {lean}`Y`: $`E_1 h^2 \le E_0 h^2`. With $`e_j` the error of the best affine
predictor computed under $`P_j`, $`E_1 e_1^2 \le E_1 e_0^2 \le E_0 e_0^2 \le E_0 e_1^2`. -/
theorem misspecified_prediction_chain [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Y : ι → Ω → ℝ} {ψ : Ω → ℝ} (hY₀ : ∀ i, MemLp (Y i) 2 P₀) (hY₁ : ∀ i, MemLp (Y i) 2 P₁)
    (hψ₀ : MemLp ψ 2 P₀) (hψ₁ : MemLp ψ 2 P₁) (hcY₀ : ∀ i, P₀[Y i] = 0) (hcψ₀ : P₀[ψ] = 0)
    (hle : ∀ (c₀ : ℝ) (c : ι → ℝ),
      ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₁ ≤
        ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₀) :
    let e₀ := predictionError P₀ Y ψ
    let e₁ := predictionError P₁ Y ψ
    ∫ ω, e₁ ω ^ 2 ∂P₁ ≤ ∫ ω, e₀ ω ^ 2 ∂P₁ ∧ ∫ ω, e₀ ω ^ 2 ∂P₁ ≤ ∫ ω, e₀ ω ^ 2 ∂P₀ ∧
      ∫ ω, e₀ ω ^ 2 ∂P₀ ≤ ∫ ω, e₁ ω ^ 2 ∂P₀ := by
  dsimp only
  obtain ⟨c, hc⟩ := exists_predictionError_eq_add_sum hY₀ hψ₀ hcY₀ hcψ₀
  -- The middle inequality is the comparison at `h = e₀`, which lies in the span.
  refine ⟨integral_predictionError_sq_le hY₁ hψ₁ P₀, ?_, integral_predictionError_sq_le hY₀ hψ₀ P₁⟩
  simpa only [one_mul, ← hc] using hle 1 c

/-- *Perfect prediction under both laws.* Let the observations {lean}`Y` and the predictand
{lean}`ψ` be centred and square integrable under the true law {lean}`P₀` and the presumed law
{lean}`P₁`, and let the two laws have the same null combinations in the linear span of {lean}`ψ` and
{lean}`Y`: $`E_0 h^2 = 0` exactly when $`E_1 h^2 = 0`. With $`e_j` the error of the best affine
predictor computed under $`P_j`, $`E_0 e_0^2 = 0` if and only if $`E_0 e_1^2`, $`E_1 e_0^2` and
$`E_1 e_1^2` all vanish. -/
theorem misspecified_prediction_eq_zero_iff [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Y : ι → Ω → ℝ} {ψ : Ω → ℝ} (hY₀ : ∀ i, MemLp (Y i) 2 P₀) (hY₁ : ∀ i, MemLp (Y i) 2 P₁)
    (hψ₀ : MemLp ψ 2 P₀) (hψ₁ : MemLp ψ 2 P₁) (hcY₀ : ∀ i, P₀[Y i] = 0)
    (hcY₁ : ∀ i, P₁[Y i] = 0) (hcψ₀ : P₀[ψ] = 0) (hcψ₁ : P₁[ψ] = 0)
    (hnull : ∀ (c₀ : ℝ) (c : ι → ℝ),
      ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₀ = 0 ↔
        ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₁ = 0) :
    let e₀ := predictionError P₀ Y ψ
    let e₁ := predictionError P₁ Y ψ
    ∫ ω, e₀ ω ^ 2 ∂P₀ = 0 ↔
      ∫ ω, e₁ ω ^ 2 ∂P₀ = 0 ∧ ∫ ω, e₀ ω ^ 2 ∂P₁ = 0 ∧ ∫ ω, e₁ ω ^ 2 ∂P₁ = 0 := by
  dsimp only
  obtain ⟨c₀, hc₀⟩ := exists_predictionError_eq_add_sum hY₀ hψ₀ hcY₀ hcψ₀
  obtain ⟨c₁, hc₁⟩ := exists_predictionError_eq_add_sum hY₁ hψ₁ hcY₁ hcψ₁
  -- Both errors lie in the span, so the null-combination hypothesis applies to them.
  have hn₀ := hnull 1 c₀
  have hn₁ := hnull 1 c₁
  simp only [one_mul, ← hc₀, ← hc₁] at hn₀ hn₁
  have hsq (Q : Measure Ω) (e : Ω → ℝ) : 0 ≤ ∫ ω, e ω ^ 2 ∂Q :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm
    ((integral_predictionError_sq_le hY₀ hψ₀ P₁).trans h.1.le) (hsq _ _)⟩
  have h₁ : ∫ ω, predictionError P₁ Y ψ ω ^ 2 ∂P₁ = 0 := le_antisymm
    ((integral_predictionError_sq_le hY₁ hψ₁ P₀).trans (hn₀.1 h).le) (hsq _ _)
  exact ⟨hn₁.2 h₁, hn₀.1 h, h₁⟩

end TauCeti
