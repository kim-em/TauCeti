/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Group.NearbyNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sobolev spaces $`W^{1,p}` of the pair of pants and their Sobolev embedding

The nonlinear Floer operator on the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` is defined on
increments of a map that are continuous, so that they can be inserted into the nonlinear
coefficients $`J(u)` and $`X_K(u)`; its Sobolev setting is therefore $`W^{1,p}` with $`p > 2`, in
the metric that is cylindrical on the three ends. In the coordinate $`w` of $`\mathbb{C}` this
metric is $`\rho \, |dw|^2` for the cylindrical weight $`\rho(w) = |w|^{-2} + |w - 1|^{-2}`
({name}`TauCeti.Floer.cylindricalWeight`).

This file proves that this weight has bounded geometry
({forward}`TauCeti.Floer.hasBoundedGeometry_cylindricalWeight`): the ball of radius
$`1 / (4 \sqrt{\rho z})` about a point $`z` of $`S` stays in $`S`, and on it $`\rho` stays within
the factor $`4` of $`\rho z`. Indeed $`1 / \sqrt{\rho z}` is at most the distance from $`z` to each
of the punctures $`0` and $`1`
({name}`TauCeti.Floer.inv_sqrt_cylindricalWeight_le_norm_sub_endCenter`), so on the ball the
distances to $`0` and to $`1` change by at most half. Consequently the Sobolev space
{name}`TauCeti.ConformalSobolev.W1p` of $`V`-valued maps on
{name}`TauCeti.Floer.thricePuncturedSphereReal` with weight
{name}`TauCeti.Floer.cylindricalWeight` and exponent $`p` of
{module}`TauCeti.Analysis.Sobolev.Conformal.W1p` embeds continuously into the bounded continuous
functions for $`2 < p < \infty`, and the value of each of its elements has the continuous
representative {name}`TauCeti.ConformalSobolev.continuousValue` applied to $`p` and
{forward}`TauCeti.Floer.hasBoundedGeometry_cylindricalWeight`
({name}`TauCeti.ConformalSobolev.fst_ae_eq_continuousValue`). This is the hypothesis under which the
quasilinear section
{name (scope := "TauCeti.Analysis.Sobolev.QuasilinearSection")}`TauCeti.quasilinearSection`
describes the Floer operator near a map of the pair of pants.

Sections of the cylinder are moved into $`W^{1,p}_0` of the pair of pants along the end charts
({name}`TauCeti.Floer.positiveEndBandChart`) by the $`W^{1,p}` transfer
({name}`TauCeti.ConformalBandChart.transferW1p`). Read in an end chart, the conformal factor
$`r \sqrt{\rho}` of the cylindrical metric is at least $`2\pi`
({name}`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`), so for
$`p \ge 2` the $`W^{1,p}` jet coefficient of the transfer is at most the jet coefficient of the
$`W^{1,2}` transfer ({forward}`TauCeti.Floer.norm_areaTransferCoeff_positiveEndBandChart_le`). With
the end cutoff at the height $`1` this gives the *far-end transfer on $`W^{1,p}`*
({forward}`TauCeti.Floer.farEndTransferW1p`), for $`2 \le p < \infty`, bounded by any bound of the
jet coefficient of the $`W^{1,2}` far-end transfer {name}`TauCeti.Floer.farEndTransfer`,
independently of $`p` ({forward}`TauCeti.Floer.norm_farEndTransferW1p_apply_le`).

Conversely, $`L^p` norms of orthonormal jets on an end are read in its end chart
({name}`TauCeti.ConformalBandChart.eLpNorm_indicator_orthonormalJet_le`). On the part $`s \ge 0` of
the chart the conformal factor $`r \sqrt{\rho}` lies between $`2\pi` and $`5\pi`
({name}`TauCeti.Floer.positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_five_mul_pi`). Hence
beyond a height $`T \ge 0` of the end, the $`L^p(S, \rho ds dt)` norm of the orthonormal jet of $`f`
is at most $`5\pi (5\pi + 2)` times the $`L^p` norm on the strip of the jet of $`f \circ \varphi'_q`
beyond $`T`, for $`1 \le p < \infty` ({forward}`TauCeti.Floer.eLpNorm_indicator_orthonormalJet_le`).
Together with the truncation $`S_T`, these parts of the three ends cover $`S`, so for $`1 \le p` the
$`L^p(S, \rho ds dt)` norm of any function is at most its norm on $`S_T` plus its norms beyond the
height $`T` on the three ends ({forward}`TauCeti.Floer.eLpNorm_le_indicator_truncation_add_sum`).

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Appendix B.1,
  on the Sobolev embedding $`W^{1,p} \subset C^0` for $`p > 2` on surfaces, and Section 3.1, on
  Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

open Metric Set MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Real

namespace TauCeti.Floer

/-- *The cylindrical weight of the pair of pants has bounded geometry*: the ball of radius
$`1 / (4 \sqrt{\rho z})` about a point $`z` of $`S = \mathbb{C} \setminus \{0, 1\}` lies in $`S`,
and on it the weight $`\rho(w) = |w|^{-2} + |w - 1|^{-2}` stays within the factor $`4` of $`\rho z`.
-/
theorem hasBoundedGeometry_cylindricalWeight :
    ConformalSobolev.HasBoundedGeometry thricePuncturedSphereReal cylindricalWeight where
  isWeight := isWeight_cylindricalWeight
  exists_ball := by
    refine ⟨1 / 4, by norm_num, 4, fun z hz y hy ↦ ?_⟩
    obtain ⟨h₀, h₁⟩ := mem_thricePuncturedSphereReal_iff.1 hz
    set w := Complex.equivRealProdCLM.symm z
    set w' := Complex.equivRealProdCLM.symm y
    -- The complex distance between the two points is at most `(√(ρ z))⁻¹ / 2`.
    have hd : ‖w' - w‖ ≤ (√(cylindricalWeight z))⁻¹ / 2 :=
      (norm_equivRealProdCLM_symm_sub_lt_two_mul_of_mem_ball hy).le.trans_eq (by ring)
    have hr₀ : (√(cylindricalWeight z))⁻¹ ≤ ‖w‖ := by
      simpa only [endCenter_zero, sub_zero] using
        inv_sqrt_cylindricalWeight_le_norm_sub_endCenter zero (z := z)
          (by rw [endCenter_zero]; exact h₀)
    have hr₁ : (√(cylindricalWeight z))⁻¹ ≤ ‖w - 1‖ := by
      simpa only [endCenter_one] using
        inv_sqrt_cylindricalWeight_le_norm_sub_endCenter one (z := z)
          (by rw [endCenter_one]; exact h₁)
    have hw₀ : 0 < ‖w‖ := norm_pos_iff.2 h₀
    have hw₁ : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h₁)
    have hd₀ : ‖w' - w‖ ≤ ‖w‖ / 2 := by linarith
    have hd₁ : ‖(w' - 1) - (w - 1)‖ ≤ ‖w - 1‖ / 2 := by rw [sub_sub_sub_cancel_right]; linarith
    have := inv_norm_sq_le_four_mul_inv_norm_sq_of_norm_sub_le_half hd₀
    have := inv_four_mul_inv_norm_sq_le_inv_norm_sq_of_norm_sub_le_half hd₀
    have := inv_norm_sq_le_four_mul_inv_norm_sq_of_norm_sub_le_half hd₁
    have := inv_four_mul_inv_norm_sq_le_inv_norm_sq_of_norm_sub_le_half hd₁
    have hp₀ := (half_pos hw₀).trans_le (half_norm_le_norm_of_norm_sub_le_half hd₀)
    have hp₁ := (half_pos hw₁).trans_le (half_norm_le_norm_of_norm_sub_le_half hd₁)
    refine ⟨mem_thricePuncturedSphereReal_iff.2 ⟨norm_pos_iff.1 hp₀,
      sub_ne_zero.1 (norm_pos_iff.1 hp₁)⟩, ?_, ?_⟩ <;>
    · simp only [cylindricalWeight_apply, Complex.normSq_eq_norm_sq]
      linarith

/-! ### The far-end transfer on $`W^{1,p}` -/

section FarEndTransferW1p

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- For $`p \ge 2`, the $`W^{1,p}` jet coefficient of the transfer along an end chart of the pair of
pants is at most the jet coefficient of the transfer, since the conformal factor of the cylindrical
metric read in the chart is at least $`2\pi`. -/
theorem norm_areaTransferCoeff_positiveEndBandChart_le (q : Puncture) (hp : 2 ≤ p)
    (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    ‖(positiveEndBandChart q).areaTransferCoeff (V := V) p cylindricalWeight β ζ‖ ≤
      ‖(positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight β ζ‖ := by
  simpa using (positiveEndBandChart q).norm_areaTransferCoeff_le_mul_norm_transferCoeff hp β
    one_pos ((by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * π).trans
      (two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ))

/-- For $`p \ge 2`, the $`W^{1,p}` jet coefficient of the transfer with the end cutoff at a height
$`T \ge 1` is essentially bounded. -/
theorem memLp_areaTransferCoeff_endCutoff (q : Puncture) (hp : 2 ≤ p) {T : ℝ} (hT : 1 ≤ T) :
    MemLp ((positiveEndBandChart q).areaTransferCoeff (V := V) p cylindricalWeight
      (endCutoff q T)) ∞ StripSobolev.stripMeasure :=
  (positiveEndBandChart q).memLp_areaTransferCoeff_of_le isWeight_cylindricalWeight hp
    (memLp_transferCoeff_endCutoff q hT) (by positivity : (0 : ℝ) < 2 * π)
    (ae_of_all _ (two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q))

/-- Beyond the height $`T + 1` of the end chart of {lean}`q`, the $`W^{1,p}` jet coefficient of the
transfer with the end cutoff at the height {lean}`T` is that of the cutoff $`1`. -/
theorem areaTransferCoeff_endCutoff_of_add_one_le {q : Puncture} {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : T + 1 ≤ ζ.1) :
    (positiveEndBandChart q).areaTransferCoeff (V := V) p cylindricalWeight (endCutoff q T) ζ =
      (positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ := by
  rw [ConformalBandChart.areaTransferCoeff_def, ConformalBandChart.areaTransferCoeff_def,
    transferCoeff_endCutoff_of_add_one_le hζ]

variable [Fact (1 ≤ p)]

/-- *The far-end transfer on $`W^{1,p}`.* For $`2 \le p < \infty`, the $`W^{1,p}` transfer along the
end chart of {lean}`q` with the end cutoff at the height $`1`, which vanishes below the height $`0`
of the end chart and is $`1` beyond the height $`2`, as a bounded operator from $`W^{1,p}` of the
cylinder to $`W^{1,p}_0(S)` for the cylindrical metric. -/
noncomputable def farEndTransferW1p (q : Puncture) (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    CylinderSobolev.W1p V p →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p :=
  (positiveEndBandChart q).transferW1p isWeight_cylindricalWeight hpt
    (fun _ hF hFp _ hz ↦ positiveEndBandChart_bandCoord q ▸
      contDiffAt_comp_endBandCoord q hF hFp (ne_positiveEndBandChart_center_iff.1 hz))
    (contDiff_endCutoff q 1)
    (fun _ hz hc ↦ mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff q le_rfl hz
      (ne_positiveEndBandChart_center_iff.1 hc))
    (memLp_areaTransferCoeff_endCutoff q hp le_rfl)

/-- As an $`L^p` jet, the far-end transfer on $`W^{1,p}` is the $`W^{1,p}` transfer with the end
cutoff at the height $`1`. -/
@[simp]
theorem coe_farEndTransferW1p (q : Puncture) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    (x : CylinderSobolev.W1p V p) :
    (farEndTransferW1p q hp hpt x : Lp (V × V × V) p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)) =
      (positiveEndBandChart q).areaTransfer isWeight_cylindricalWeight hpt (endCutoff q 1)
        (x : Lp (V × V × V) p StripSobolev.stripMeasure) :=
  ConformalBandChart.coe_transferW1p _ _ _ _ _ _ _ x

/-- The far-end transfer on $`W^{1,p}`, $`2 \le p < \infty`, is bounded by any bound of the jet
coefficient of the $`W^{1,2}` far-end transfer, independently of {lean}`p`. -/
theorem norm_farEndTransferW1p_apply_le {q : Puncture} (hp : 2 ≤ p) (hpt : p ≠ ∞) {τ : ℝ}
    (hτ : ∀ ζ,
      ‖(positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight (endCutoff q 1) ζ‖ ≤ τ)
    (x : CylinderSobolev.W1p V p) :
    ‖farEndTransferW1p q hp hpt x‖ ≤ τ * ‖x‖ := by
  rw [← Submodule.norm_coe (farEndTransferW1p q hp hpt x), ← Submodule.norm_coe x,
    coe_farEndTransferW1p]
  exact (positiveEndBandChart q).norm_areaTransfer_apply_le isWeight_cylindricalWeight hpt
    (memLp_areaTransferCoeff_endCutoff q hp le_rfl)
    (ae_of_all _ fun ζ ↦ (norm_areaTransferCoeff_positiveEndBandChart_le q hp _ ζ).trans (hτ ζ)) _

end FarEndTransferW1p

/-! ### Orthonormal jets read in an end chart -/

section EndChart

open Filter Topology Function ContinuousLinearMap
open TauCeti.StripSobolev (jet stripMeasure)
open TauCeti.ConformalSobolev (orthonormalJet orthonormalJet_apply areaMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- *$`L^p` norms on an end, from the strip.* Far out on the end {lean}`q`, beyond the height
$`T \ge 0`, the $`L^p(S, \rho ds dt)` norm of the orthonormal jet of {lean}`f` is at most
$`5\pi (5\pi + 2)` times the $`L^p` norm on the strip of the jet of $`f \circ \varphi'_q` beyond the
same height, for $`1 \le p < \infty`. -/
theorem eLpNorm_indicator_orthonormalJet_le (q : Puncture) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {T : ℝ} (hT : 0 ≤ T) {f : ℝ × ℝ → V}
    (hfm : AEStronglyMeasurable (orthonormalJet cylindricalWeight f)
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hf : ∀ ζ : ℝ × ℝ, T < ζ.1 → DifferentiableAt ℝ f (positiveEndChart q ζ)) :
    eLpNorm ({z | T < (positiveEndCoord q z).1}.indicator
        (orthonormalJet cylindricalWeight f)) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight) ≤
      ENNReal.ofReal (5 * π * (5 * π + 2)) *
        eLpNorm ({ζ : ℝ × ℝ | T < ζ.1}.indicator (jet (f ∘ positiveEndChart q))) p
          stripMeasure := by
  rw [← positiveEndBandChart_chart q] at hf ⊢
  -- The chart reads the part of the end beyond the height `T` as the part `s > T` of the strip,
  -- where the conformal factor `r √ρ` lies between `2π` and `5π`.
  refine (positiveEndBandChart q).eLpNorm_indicator_orthonormalJet_le isWeight_cylindricalWeight hp
    (measurableSet_lt measurable_const (measurable_positiveEndCoord q).fst)
    (fun ζ ↦ by rw [Set.mem_ofPred_eq, positiveEndBandChart_chart,
      fst_positiveEndCoord_positiveEndChart]) (fun ζ hζ ↦ ⟨?_, ?_⟩) hfm hf
  · exact one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ
  · exact positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_five_mul_pi q (hT.trans hζ.le)

/-- *The core and the ends cover the pair of pants*: for a function {lean}`F` on $`S`, the $`L^p(S)`
norm of {lean}`F` is at most the sum of its $`L^p(S)` norms on the truncation $`S_T` and beyond the
height {lean}`T` on each of the three ends, for $`1 \le p`. -/
theorem eLpNorm_le_indicator_truncation_add_sum {E : Type*} [NormedAddCommGroup E]
    (F : ℝ × ℝ → E) {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : ℝ) :
    eLpNorm F p (areaMeasure thricePuncturedSphereReal cylindricalWeight) ≤
      eLpNorm ((Complex.equivRealProdCLM.symm ⁻¹' truncation T).indicator F) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) +
        ∑ r, eLpNorm ({z | T < (positiveEndCoord r z).1}.indicator F) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) := by
  set μ := areaMeasure thricePuncturedSphereReal cylindricalWeight
  set K := Complex.equivRealProdCLM.symm ⁻¹' truncation T
  set D : Puncture → Set (ℝ × ℝ) := fun r ↦ {z | T < (positiveEndCoord r z).1}
  have hKm : MeasurableSet K := (isCompact_preimage_truncation T).isClosed.measurableSet
  have hDm (r : Puncture) : MeasurableSet (D r) :=
    measurableSet_lt measurable_const (measurable_positiveEndCoord r).fst
  -- Every point of `S` lies in `S_T` or beyond the height `T` on some end.
  have hcover : thricePuncturedSphereReal ⊆ ⋃ i : Option Puncture, i.elim K D := fun z hz ↦ by
    by_cases hzK : z ∈ K
    · exact mem_iUnion.2 ⟨none, hzK⟩
    · obtain ⟨r, hr⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzK
      exact mem_iUnion.2 ⟨some r, hr⟩
  have hμ : μ.restrict thricePuncturedSphereReal = μ := Measure.restrict_eq_self_of_ae_mem
    (ConformalSobolev.ae_areaMeasure_mem isOpen_thricePuncturedSphereReal.measurableSet)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hKm.nullMeasurableSet]
  have hD (r : Puncture) : eLpNorm ({z | T < (positiveEndCoord r z).1}.indicator F) p μ =
      eLpNorm F p (μ.restrict (D r)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict (hDm r).nullMeasurableSet
  simp only [hD]
  simpa only [hμ, Fintype.sum_option, Option.elim_none, Option.elim_some] using
    eLpNorm_restrict_le_sum_of_subset_iUnion (μ := μ) F Fact.out hcover

end EndChart

end TauCeti.Floer
