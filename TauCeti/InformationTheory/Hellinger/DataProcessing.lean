/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.InformationTheory.Hellinger.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Data processing for the Hellinger integral

For finite measures $`P` and $`Q` and a map $`g` that is almost everywhere measurable for $`P` and
$`Q`, the Hellinger integral of order $`\alpha` does not increase under $`g` when $`\alpha \ge 1` or
$`\alpha \le 0`, and does not decrease when $`0 \le \alpha \le 1`. For a Markov kernel $`\kappa`,
the joint laws $`P \otimes_m \kappa` and $`Q \otimes_m \kappa` have the Hellinger integral of $`P`
and $`Q`.

For $`\alpha > 1` and $`P \ll Q`, the Hellinger integral is $`\int^{-} (dP/dQ)^{\alpha} \, dQ`. If
this integral is infinite, the inequality is trivial. If it is finite, $`(dP/dQ)^{\alpha}` is
$`Q`-integrable, the Hellinger integral is the real integral $`\int (dP/dQ)^{\alpha} \, dQ`
({name}`TauCeti.hellingerIntegral_eq_ofReal_integral`), and Jensen's inequality for the convex
function $`t \mapsto t^{\alpha}` ({name}`ConvexOn.integral_comp_rnDeriv_map_le`) gives the
inequality. For $`0 \le \alpha < 1`, the Hellinger integral only sees the part $`(dP/dQ) \cdot Q` of
$`P` that is absolutely continuous with respect to $`Q`. Jensen's inequality for the convex function
$`t \mapsto -t^{\alpha}` applies to that part, and the Hellinger integral is monotone in the first
measure ({name}`TauCeti.hellingerIntegral_mono_left`). Orders $`\alpha \le 0` reduce to the order
$`1 - \alpha \ge 1` by skew symmetry.

## Main statements

* {forward}`TauCeti.hellingerIntegral_one_map`: the Hellinger integral of order $`1` does not change
  under a map.
* {forward}`TauCeti.hellingerIntegral_map_le`:
  $`H_{\alpha}(\operatorname{map}(g, P), \operatorname{map}(g, Q)) \le H_{\alpha}(P, Q)` for
  $`1 \le \alpha`.
* {forward}`TauCeti.hellingerIntegral_map_le_of_nonpos`: the same for $`\alpha \le 0`.
* {forward}`TauCeti.hellingerIntegral_le_hellingerIntegral_map`:
  $`H_{\alpha}(P, Q) \le H_{\alpha}(\operatorname{map}(g, P), \operatorname{map}(g, Q))` for
  $`0 \le \alpha \le 1`.
* {forward}`TauCeti.hellingerIntegral_compProd_left`:
  $`H_{\alpha}(P \otimes_m \kappa, Q \otimes_m \kappa) = H_{\alpha}(P, Q)` for a Markov kernel
  $`\kappa`.

## References

* Tim van Erven and Peter Harremoës, _Rényi divergence and Kullback-Leibler divergence_,
  arXiv:1206.2459, version 2 (2014), published in IEEE Transactions on Information Theory 60
  (2014): Theorem 1, p. 4, and Example 2, p. 5 (data processing for the Rényi divergence).
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {α : ℝ}

/-- For finite measures {lean}`P` and {lean}`Q` and a Markov kernel {lean}`κ`, the joint laws
{lean}`P ⊗ₘ κ` and {lean}`Q ⊗ₘ κ` have the Hellinger integral of {lean}`P` and {lean}`Q`: the
density of {lean}`P ⊗ₘ κ` with respect to {lean}`(P + Q) ⊗ₘ κ` is the density of {lean}`P` with
respect to $`P + Q`, composed with {name}`Prod.fst`. -/
@[simp]
theorem hellingerIntegral_compProd_left (α : ℝ) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
    hellingerIntegral α (P ⊗ₘ κ) (Q ⊗ₘ κ) = hellingerIntegral α P Q := by
  rw [hellingerIntegral_def, hellingerIntegral_def, ← Measure.compProd_add_left]
  calc ∫⁻ z, (P ⊗ₘ κ).rnDeriv ((P + Q) ⊗ₘ κ) z ^ α * (Q ⊗ₘ κ).rnDeriv ((P + Q) ⊗ₘ κ) z ^ (1 - α)
        ∂((P + Q) ⊗ₘ κ)
      = ∫⁻ z, P.rnDeriv (P + Q) z.1 ^ α * Q.rnDeriv (P + Q) z.1 ^ (1 - α) ∂((P + Q) ⊗ₘ κ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_measure_compProd_left P (P + Q) κ,
          rnDeriv_measure_compProd_left Q (P + Q) κ] with z hPz hQz
        rw [hPz, hQz]
    _ = ∫⁻ x, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) ∂(P + Q) := by
        rw [Measure.lintegral_compProd (by fun_prop)]
        simp only [lintegral_const, measure_univ, mul_one]

variable {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q] {g : X → Y}

/-- At order $`1`, the Hellinger integral of finite measures does not change under a map that is
almost everywhere measurable for {lean}`P`: both sides are the total mass of {lean}`P`. -/
theorem hellingerIntegral_one_map (hgP : AEMeasurable g P) :
    hellingerIntegral 1 (P.map g) (Q.map g) = hellingerIntegral 1 P Q := by
  rw [hellingerIntegral_one, hellingerIntegral_one,
    Measure.map_apply_of_aemeasurable hgP MeasurableSet.univ, preimage_univ]

/-- *Data processing* for the Hellinger integral of order $`\alpha \ge 1`: a map that is almost
everywhere measurable for {lean}`P` and {lean}`Q` does not increase it,
$`H_{\alpha}(\operatorname{map}(g, P), \operatorname{map}(g, Q)) \le H_{\alpha}(P, Q)` for finite
measures {lean}`P` and {lean}`Q`. -/
theorem hellingerIntegral_map_le (hα : 1 ≤ α) (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    hellingerIntegral α (P.map g) (Q.map g) ≤ hellingerIntegral α P Q := by
  rcases hα.eq_or_lt with rfl | hα
  · exact (hellingerIntegral_one_map hgP).le
  -- Replace `g` by a measurable map that agrees with it almost everywhere for `P + Q`.
  obtain ⟨g', hg, hgg'⟩ := hgP.add_measure hgQ
  rw [Measure.map_congr ((Measure.absolutelyContinuous_self_add P Q).ae_le hgg'),
    Measure.map_congr ((Measure.absolutelyContinuous_add_self P Q).ae_le hgg')]
  by_cases hPQ : P ≪ Q
  swap
  · rw [hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hPQ]
    exact le_top
  by_cases hH : hellingerIntegral α P Q = ∞
  · rw [hH]
    exact le_top
  have hint := integrable_toReal_rnDeriv_rpow hH
  have hcont := Real.continuous_rpow_const (q := α) (by linarith)
  have hcvx := convexOn_rpow hα.le
  rw [hellingerIntegral_eq_ofReal_integral (by linarith) (.inr (hPQ.map hg))
      (ConvexOn.integrable_comp_rnDeriv_map hPQ hg hcont.stronglyMeasurable hcvx
        hcont.continuousWithinAt hint),
    hellingerIntegral_eq_ofReal_integral (by linarith) (.inr hPQ) hint]
  exact ENNReal.ofReal_le_ofReal
    (ConvexOn.integral_comp_rnDeriv_map_le hcvx hPQ hg hcont.stronglyMeasurable
      hcont.continuousWithinAt hint)

/-- *Data processing* for the Hellinger integral of order $`\alpha \le 0`: a map that is almost
everywhere measurable for {lean}`P` and {lean}`Q` does not increase it,
$`H_{\alpha}(\operatorname{map}(g, P), \operatorname{map}(g, Q)) \le H_{\alpha}(P, Q)` for finite
measures {lean}`P` and {lean}`Q`. -/
theorem hellingerIntegral_map_le_of_nonpos (hα : α ≤ 0) (hgP : AEMeasurable g P)
    (hgQ : AEMeasurable g Q) :
    hellingerIntegral α (P.map g) (Q.map g) ≤ hellingerIntegral α P Q := by
  have h := hellingerIntegral_map_le (α := 1 - α) (by linarith) hgQ hgP
  rwa [hellingerIntegral_one_sub, hellingerIntegral_one_sub] at h

/-- The case $`P \ll Q` of {forward}`hellingerIntegral_le_hellingerIntegral_map`, for
$`0 \le \alpha < 1`: Jensen's inequality for the convex function $`t \mapsto -t^{\alpha}`. -/
private lemma hellingerIntegral_le_hellingerIntegral_map_of_absolutelyContinuous (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hPQ : P ≪ Q) (hg : Measurable g) :
    hellingerIntegral α P Q ≤ hellingerIntegral α (P.map g) (Q.map g) := by
  have hint := integrable_toReal_rnDeriv_rpow
    (hellingerIntegral_lt_top (P := P) (Q := Q) hα0 hα1.le).ne
  have hint' := integrable_toReal_rnDeriv_rpow (P := P.map g) (Q := Q.map g)
    (hellingerIntegral_lt_top hα0 hα1.le).ne
  have hcont := (Real.continuous_rpow_const (q := α) hα0).neg
  have hJ := ConvexOn.integral_comp_rnDeriv_map_le (Real.concaveOn_rpow hα0 hα1.le).neg hPQ hg
    hcont.stronglyMeasurable hcont.continuousWithinAt hint.neg
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff] at hJ
  rw [hellingerIntegral_eq_ofReal_integral hα0 (.inl hα1) hint,
    hellingerIntegral_eq_ofReal_integral hα0 (.inl hα1) hint']
  exact ENNReal.ofReal_le_ofReal hJ

/-- *Data processing* for the Hellinger integral of order $`0 \le \alpha \le 1`: a map that is
almost everywhere measurable for {lean}`P` and {lean}`Q` does not decrease it,
$`H_{\alpha}(P, Q) \le H_{\alpha}(\operatorname{map}(g, P), \operatorname{map}(g, Q))` for finite
measures {lean}`P` and {lean}`Q`. -/
theorem hellingerIntegral_le_hellingerIntegral_map (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    hellingerIntegral α P Q ≤ hellingerIntegral α (P.map g) (Q.map g) := by
  rcases hα1.eq_or_lt with rfl | hα1
  · exact (hellingerIntegral_one_map hgP).ge
  -- Replace `g` by a measurable map that agrees with it almost everywhere for `P + Q`.
  obtain ⟨g', hg, hgg'⟩ := hgP.add_measure hgQ
  rw [Measure.map_congr ((Measure.absolutelyContinuous_self_add P Q).ae_le hgg'),
    Measure.map_congr ((Measure.absolutelyContinuous_add_self P Q).ae_le hgg')]
  -- Only the part `Q.withDensity (dP/dQ)` of `P` that is absolutely continuous with respect to
  -- `Q` contributes to the Hellinger integral of order `α < 1`.
  calc hellingerIntegral α P Q = hellingerIntegral α (Q.withDensity (P.rnDeriv Q)) Q := by
        rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα1),
          hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα1)]
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_withDensity Q (P.measurable_rnDeriv Q)] with x hx
        rw [hx]
    _ ≤ hellingerIntegral α ((Q.withDensity (P.rnDeriv Q)).map g') (Q.map g') :=
        hellingerIntegral_le_hellingerIntegral_map_of_absolutelyContinuous hα0 hα1
          (withDensity_absolutelyContinuous Q _) hg
    _ ≤ hellingerIntegral α (P.map g') (Q.map g') :=
        hellingerIntegral_mono_left hα0 (Measure.map_mono (Measure.withDensity_rnDeriv_le P Q) hg)

end TauCeti
