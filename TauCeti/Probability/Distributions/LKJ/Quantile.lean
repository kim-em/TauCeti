/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import TauCeti.Probability.Distributions.LKJ.Marginal
public import TauCeti.Probability.Distributions.Beta.Quantile

import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Dirac
import scripts.DocRoles

set_option doc.verso true

/-!
# Quantiles of LKJ entries and partial correlations

For $`\eta > 0` and $`i \ne j`, the off-diagonal entry $`R_{ij}` of a $`p \times p` LKJ matrix of
shape $`\eta` is $`-1 + 2 \cdot X` with $`X \sim \operatorname{Beta}(\alpha, \alpha)` and
$`\alpha = \eta + (p - 2) / 2` ({name}`TauCeti.Probability.map_coe_apply_lkjMeasure_of_ne`). Its
quantile at an interior level $`u` is therefore
{forward_lean (ns := TauCeti.Probability)}`-1 + 2 * inverseRegularizedIncompleteBeta α α u`, and
these quantiles tend to the endpoints $`-1` and $`1` of the entry's support as $`u` tends to $`0`
and $`1`. Diagonal entries are almost surely one, so their interior quantiles are one.

For a partial-correlation coordinate of shape
$`a = \operatorname{lkjPartialCorrelationShape}(p, \eta, ij)`, the interior quantile is
{forward_lean (ns := TauCeti.Probability)}`-1 + 2 * inverseRegularizedIncompleteBeta a a u`. Its
one-sided endpoint limits are $`-1` and $`1`. The quantile formulas use the native-matrix laws in
{module}`TauCeti.Probability.Distributions.LKJ.PartialCorrelation`.

## Main results

* {forward}`TauCeti.Probability.quantile_map_coe_apply_lkjMeasure_of_ne`: the off-diagonal quantile;
* {forward}`TauCeti.Probability.tendsto_quantile_map_coe_apply_lkjMeasure_of_ne_nhdsGT_zero` and
  {forward}`TauCeti.Probability.tendsto_quantile_map_coe_apply_lkjMeasure_of_ne_nhdsLT_one`: its
  endpoint limits;
* {forward}`TauCeti.Probability.quantile_map_coe_apply_self_lkjMeasure`: the diagonal quantile;
* {forward}`TauCeti.Probability.quantile_map_eval_partialCorrelationOfCorrelationCoordinates_lkjMeasure`:
  the partial-correlation quantile;
* {forward (full := TauCeti.Probability.tendsto_quantile_map_eval_partialCorrelationOfCorrelationCoordinates_lkjMeasure_nhdsGT_zero)}`tendsto_quantile_map_eval_partialCorrelationOfCorrelationCoordinates_lkjMeasure_nhdsGT_zero`
  and
  {forward (full := TauCeti.Probability.tendsto_quantile_map_eval_partialCorrelationOfCorrelationCoordinates_lkjMeasure_nhdsLT_one)}`tendsto_quantile_map_eval_partialCorrelationOfCorrelationCoordinates_lkjMeasure_nhdsLT_one`:
  its endpoint limits.

## References

* D. Lewandowski, D. Kurowicka, H. Joe, *Generating random correlation matrices based on vines
  and extended onion method*, J. Multivariate Anal. 100 (2009), 1989–2001.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace TauCeti.Probability

variable {p : ℕ} {η : ℝ}

/-- The common shape $`\eta + (p - 2) / 2` of the off-diagonal entries is positive. -/
private theorem entry_shape_pos (hη : 0 < η) {i j : Fin p} (hij : i ≠ j) :
    0 < η + ((p : ℝ) - 2) / 2 := by
  have hp : 2 ≤ p := by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    simp only [ne_eq, Fin.mk.injEq] at hij
    omega
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

/-- *Quantiles of an off-diagonal LKJ entry.* For $`\eta > 0`, $`i \ne j` and an interior level
{lean}`u`, the quantile of the entry $`R_{ij}` of a $`p \times p` LKJ matrix of shape {lean}`η` is
{forward_lean}`-1 + 2 * inverseRegularizedIncompleteBeta α α u` with $`\alpha = \eta + (p - 2) / 2`.
-/
theorem quantile_map_coe_apply_lkjMeasure_of_ne (hη : 0 < η) {i j : Fin p} (hij : i ≠ j)
    {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ((lkjMeasure p η).map (fun R : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (R : Matrix (Fin p) (Fin p) ℝ) i j)).quantile u =
      -1 + 2 * inverseRegularizedIncompleteBeta (η + ((p : ℝ) - 2) / 2)
        (η + ((p : ℝ) - 2) / 2) u := by
  have ha := entry_shape_pos hη hij
  have := isProbabilityMeasureBeta ha ha
  rw [map_coe_apply_lkjMeasure_of_ne hη hij, quantile_map_affine_pos two_pos hu.1 hu.2,
    quantile_betaMeasure ha ha hu]

/-- Off-diagonal LKJ entry quantiles tend to the lower support endpoint $`-1`. -/
theorem tendsto_quantile_map_coe_apply_lkjMeasure_of_ne_nhdsGT_zero (hη : 0 < η) {i j : Fin p}
    (hij : i ≠ j) :
    Tendsto ((lkjMeasure p η).map
        (fun R : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (R : Matrix (Fin p) (Fin p) ℝ) i j)).quantile (𝓝[>] 0) (𝓝 (-1)) := by
  have h := ((tendsto_inverseRegularizedIncompleteBeta_zero (η + ((p : ℝ) - 2) / 2)
    (η + ((p : ℝ) - 2) / 2)).const_mul 2).const_add (-1)
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  exact (quantile_map_coe_apply_lkjMeasure_of_ne hη hij hu).symm

/-- Off-diagonal LKJ entry quantiles tend to the upper support endpoint $`1`. -/
theorem tendsto_quantile_map_coe_apply_lkjMeasure_of_ne_nhdsLT_one (hη : 0 < η) {i j : Fin p}
    (hij : i ≠ j) :
    Tendsto ((lkjMeasure p η).map
        (fun R : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (R : Matrix (Fin p) (Fin p) ℝ) i j)).quantile (𝓝[<] 1) (𝓝 1) := by
  have ha := entry_shape_pos hη hij
  have h := ((tendsto_inverseRegularizedIncompleteBeta_one ha ha).const_mul 2).const_add (-1)
  norm_num only [mul_one, neg_add_cancel_left] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
  exact (quantile_map_coe_apply_lkjMeasure_of_ne hη hij hu).symm

/-- *Quantiles of a diagonal LKJ entry.* For $`\eta > 0`, every interior quantile of a diagonal
entry of an LKJ matrix is one. -/
theorem quantile_map_coe_apply_self_lkjMeasure (hη : 0 < η) (i : Fin p) {u : ℝ}
    (hu : u ∈ Ioo 0 1) :
    ((lkjMeasure p η).map (fun R : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (R : Matrix (Fin p) (Fin p) ℝ) i i)).quantile u = 1 := by
  rw [map_coe_apply_self_lkjMeasure hη i, Measure.quantile_dirac 1 hu.1 hu.2.le]

/-- An interior quantile of an LKJ partial correlation is the centered inverse-Beta quantile
with the shape of its column. -/
@[simp]
theorem quantile_map_eval_partialCorrelationOfCorrelationCoordinates_lkjMeasure (hη : 0 < η)
    (ij : strictLowerTriangle p) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ((lkjMeasure p η).map
      (fun R ↦ partialCorrelationOfCorrelationCoordinates (correlationCoordinates p R) ij)).quantile
        u = -1 + 2 * inverseRegularizedIncompleteBeta (lkjPartialCorrelationShape p η ij)
          (lkjPartialCorrelationShape p η ij) u := by
  have ha := lkjPartialCorrelationShape_pos hη ij
  let _ := isProbabilityMeasureBeta ha ha
  rw [map_eval_partialCorrelationOfCorrelationCoordinates_lkjMeasure hη ij,
    quantile_map_affine_pos (by norm_num) hu.1 hu.2, quantile_betaMeasure ha ha hu]

/-- LKJ partial-correlation quantiles tend to the lower support endpoint $`-1`. -/
theorem tendsto_quantile_map_eval_partialCorrelationOfCorrelationCoordinates_lkjMeasure_nhdsGT_zero
    (hη : 0 < η) (ij : strictLowerTriangle p) :
    Tendsto ((lkjMeasure p η).map
      (fun R ↦ partialCorrelationOfCorrelationCoordinates (correlationCoordinates p R) ij)).quantile
        (𝓝[>] 0) (𝓝 (-1)) := by
  have h := ((tendsto_inverseRegularizedIncompleteBeta_zero (lkjPartialCorrelationShape p η ij)
    (lkjPartialCorrelationShape p η ij)).const_mul 2).const_add (-1)
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  exact (quantile_map_eval_partialCorrelationOfCorrelationCoordinates_lkjMeasure hη ij hu).symm

/-- LKJ partial-correlation quantiles tend to the upper support endpoint $`1`. -/
theorem tendsto_quantile_map_eval_partialCorrelationOfCorrelationCoordinates_lkjMeasure_nhdsLT_one
    (hη : 0 < η) (ij : strictLowerTriangle p) :
    Tendsto ((lkjMeasure p η).map
      (fun R ↦ partialCorrelationOfCorrelationCoordinates (correlationCoordinates p R) ij)).quantile
        (𝓝[<] 1) (𝓝 1) := by
  have ha := lkjPartialCorrelationShape_pos hη ij
  have h := ((tendsto_inverseRegularizedIncompleteBeta_one ha ha).const_mul 2).const_add (-1)
  norm_num only [mul_one, neg_add_cancel_left] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
  exact (quantile_map_eval_partialCorrelationOfCorrelationCoordinates_lkjMeasure hη ij hu).symm

end TauCeti.Probability
