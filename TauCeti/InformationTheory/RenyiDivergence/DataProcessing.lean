/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.DataProcessing
import scripts.DocRoles

set_option doc.verso true

/-!
# Data processing for the Rényi divergence

For probability measures $`P` and $`Q` on $`X`, a Markov kernel $`\kappa` from $`X` to $`Y` and an
order $`\alpha` with $`0 < \alpha`, $`\alpha \ne 1`, the Rényi divergence does not increase under
$`\kappa`: $`D_\alpha(\kappa \circ_m P \parallel \kappa \circ_m Q) \le D_\alpha(P \parallel Q)` (van
Erven and Harremoës, Theorem 1 and Example 2). A measurable map $`g` is a deterministic kernel, so
$`D_\alpha(\operatorname{map}(g, P) \parallel \operatorname{map}(g, Q)) \le D_\alpha(P \parallel Q)`.

The statements for probability measures carry no hypothesis on the order, and those for finite
measures only $`0 \le \alpha`. So they also cover the orders $`\alpha = 1` and $`\alpha \le 0`,
where {name}`TauCeti.renyiDiv` takes conventional values, and at these orders they are not the data
processing inequality of the source. For probability measures both sides are $`0` at the orders $`0`
and $`1`, whereas the source's divergences of these orders are $`-\log Q(p > 0)` and the
Kullback–Leibler divergence (its Theorem 9 covers them). For $`\alpha < 0` both sides are $`0` or
$`\infty`, whereas the source's divergences of negative orders are nonpositive and satisfy the
reversed inequality (its Section V).

The map form follows from the data processing inequalities for the Hellinger integral
({name}`TauCeti.hellingerIntegral_map_le`,
{name}`TauCeti.hellingerIntegral_le_hellingerIntegral_map` and
{name}`TauCeti.hellingerIntegral_map_le_of_nonpos`), because $`\log H / (\alpha - 1)` increases with
$`H` for $`\alpha > 1` and decreases with $`H` for $`\alpha < 1`. For orders $`\alpha \ge 0` finite
measures are sufficient. For $`\alpha < 0` a finite divergence of probability measures is $`0`. The
kernel form applies the map form to the second marginals of the joint laws $`P \otimes_m \kappa` and
$`Q \otimes_m \kappa`, whose divergence is that of $`P` and $`Q`.

## Main statements

* {forward}`TauCeti.renyiDiv_map_le_of_nonneg`, {forward}`TauCeti.renyiDiv_comp_right_le_of_nonneg`:
  the map and kernel forms below for finite measures and orders $`\alpha \ge 0`.
* {forward}`TauCeti.renyiDiv_map_le`:
  $`D_\alpha(\operatorname{map}(g, P) \parallel \operatorname{map}(g, Q)) \le D_\alpha(P \parallel Q)`
  for a map $`g` that is almost everywhere measurable for $`P` and $`Q`.
* {forward}`TauCeti.renyiDiv_compProd_left`:
  $`D_\alpha(P \otimes_m \kappa \parallel Q \otimes_m \kappa) = D_\alpha(P \parallel Q)` for a
  Markov kernel $`\kappa`.
* {forward}`TauCeti.renyiDiv_comp_right_le`:
  $`D_\alpha(\kappa \circ_m P \parallel \kappa \circ_m Q) \le D_\alpha(P \parallel Q)` for a Markov
  kernel $`\kappa`.

## References

* Tim van Erven and Peter Harremoës, _Rényi divergence and Kullback-Leibler divergence_,
  arXiv:1206.2459, version 2 (2014), published in IEEE Transactions on Information Theory 60
  (2014): Theorem 1, p. 4, and Example 2, p. 5; for the other orders, the summary on p. 3,
  Theorem 9, p. 8, and Section V, pp. 21–22.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- *Data processing inequality* for the Rényi divergence of finite measures and a map, for
$`\alpha \ge 0`: for a map {lean}`g` that is almost everywhere measurable for {lean}`P` and
{lean}`Q`,
$`D_\alpha(\operatorname{map}(g, P) \parallel \operatorname{map}(g, Q)) \le D_\alpha(P \parallel Q)`.
At $`\alpha = 0` and $`\alpha = 1` it concerns the conventional values of {name}`renyiDiv`, not the
source's divergences of these orders. -/
theorem renyiDiv_map_le_of_nonneg {α : ℝ} (hα : 0 ≤ α) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] {g : X → Y} (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    renyiDiv α (P.map g) (Q.map g) ≤ renyiDiv α P Q := by
  by_cases hD : renyiDiv α P Q = ∞
  · rw [hD]
    exact le_top
  obtain ⟨h0, htop⟩ := renyiDiv_ne_top_iff.mp hD
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop]
  rcases le_or_gt α 1 with hα1 | hα1
  · -- For `0 ≤ α ≤ 1`, `H ≤ H'` and `α - 1 ≤ 0`.
    have hle := hellingerIntegral_le_hellingerIntegral_map (P := P) (Q := Q) hα hα1 hgP hgQ
    have htop' := (hellingerIntegral_lt_top (P := P.map g) (Q := Q.map g) hα hα1).ne
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top
      ((pos_iff_ne_zero.mpr h0).trans_le hle).ne' htop']
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonpos_of_le (by linarith)
      (Real.log_le_log (ENNReal.toReal_pos h0 htop) (ENNReal.toReal_mono htop' hle)))
  · -- For `α > 1`, `H' ≤ H`, `H' ≠ 0` because `P ≠ 0`, and `α - 1 > 0`.
    have hle := hellingerIntegral_map_le (P := P) (Q := Q) hα1.le hgP hgQ
    have h0' : hellingerIntegral α (P.map g) (Q.map g) ≠ 0 := by
      rwa [ne_eq, hellingerIntegral_eq_zero_iff_of_one_le hα1.le, Measure.map_eq_zero_iff hgP,
        ← hellingerIntegral_eq_zero_iff_of_one_le (Q := Q) hα1.le]
    have htop' := ne_top_of_le_ne_top htop hle
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0' htop']
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.log_le_log (ENNReal.toReal_pos h0' htop') (ENNReal.toReal_mono htop hle))
      (by linarith))

/-- *Data processing inequality* for the Rényi divergence and a map: for probability measures
{lean}`P` and {lean}`Q` and a map {lean}`g` that is almost everywhere measurable for {lean}`P` and
{lean}`Q`,
$`D_\alpha(\operatorname{map}(g, P) \parallel \operatorname{map}(g, Q)) \le D_\alpha(P \parallel Q)`.
This is the data processing inequality of van Erven and Harremoës for $`0 < \alpha`,
$`\alpha \ne 1`. At $`\alpha = 1` and $`\alpha \le 0` it concerns the conventional values of
{name}`renyiDiv`, not the source's inequality: at $`\alpha = 0` and $`\alpha = 1` both sides are
$`0`. -/
theorem renyiDiv_map_le (α : ℝ) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {g : X → Y} (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    renyiDiv α (P.map g) (Q.map g) ≤ renyiDiv α P Q := by
  rcases le_or_gt 0 α with hα0 | hα0
  · exact renyiDiv_map_le_of_nonneg hα0 P Q hgP hgQ
  by_cases hD : renyiDiv α P Q = ∞
  · rw [hD]
    exact le_top
  obtain ⟨-, htop⟩ := renyiDiv_ne_top_iff.mp hD
  have : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hgP).mpr ‹_›
  have : IsProbabilityMeasure (Q.map g) :=
    (Measure.isProbabilityMeasure_map_iff hgQ).mpr ‹_›
  -- For `α < 0`, `1 ≤ H` for the images, so their finite divergence is `0`.
  have hle := hellingerIntegral_map_le_of_nonpos (P := P) (Q := Q) hα0.le hgP hgQ
  have h1 : 1 ≤ hellingerIntegral α (P.map g) (Q.map g) := by
    rw [← sub_sub_cancel 1 α, hellingerIntegral_one_sub]
    exact one_le_hellingerIntegral (by linarith)
  have htop' := ne_top_of_le_ne_top htop hle
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (zero_lt_one.trans_le h1).ne' htop',
    ENNReal.ofReal_eq_zero.mpr]
  · exact zero_le
  refine div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg ?_) (by linarith)
  simpa using ENNReal.toReal_mono htop' h1

/-- For finite measures {lean}`P` and {lean}`Q` and a Markov kernel {lean}`κ`, the joint laws
{lean}`P ⊗ₘ κ` and {lean}`Q ⊗ₘ κ` have the Rényi divergence of {lean}`P` and {lean}`Q`, for every
order {lean}`α`. -/
@[simp]
theorem renyiDiv_compProd_left (α : ℝ) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
    renyiDiv α (P ⊗ₘ κ) (Q ⊗ₘ κ) = renyiDiv α P Q := by
  have h := hellingerIntegral_compProd_left α P Q κ
  by_cases hH : hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞
  · rw [renyiDiv_eq_top_iff.mpr hH, renyiDiv_eq_top_iff.mpr (by rwa [h])]
  obtain ⟨h0, htop⟩ := not_or.mp hH
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (by rwa [h]) (by rwa [h]), h]

/-- *Data processing inequality* for the Rényi divergence of finite measures and a Markov kernel,
for $`\alpha \ge 0`:
$`D_\alpha(\kappa \circ_m P \parallel \kappa \circ_m Q) \le D_\alpha(P \parallel Q)`. At
$`\alpha = 0` and $`\alpha = 1` it concerns the conventional values of {name}`renyiDiv`, not the
source's divergences of these orders.
-/
theorem renyiDiv_comp_right_le_of_nonneg {α : ℝ} (hα : 0 ≤ α) (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
    renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) ≤ renyiDiv α P Q := by
  rw [← Measure.snd_compProd, ← Measure.snd_compProd, ← renyiDiv_compProd_left α P Q κ]
  exact renyiDiv_map_le_of_nonneg hα _ _ measurable_snd.aemeasurable measurable_snd.aemeasurable

/-- *Data processing inequality* for the Rényi divergence and a Markov kernel: for probability
measures {lean}`P` and {lean}`Q`,
$`D_\alpha(\kappa \circ_m P \parallel \kappa \circ_m Q) \le D_\alpha(P \parallel Q)`. This is the
data processing inequality of van Erven and Harremoës (Theorem 1 and Example 2) for $`0 < \alpha`,
$`\alpha \ne 1`. At $`\alpha = 1` and $`\alpha \le 0` it concerns the conventional values of
{name}`renyiDiv`, not the source's inequality: at $`\alpha = 0` and $`\alpha = 1` both sides are
$`0`. -/
theorem renyiDiv_comp_right_le (α : ℝ) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
    renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) ≤ renyiDiv α P Q := by
  rw [← Measure.snd_compProd, ← Measure.snd_compProd, ← renyiDiv_compProd_left α P Q κ]
  exact renyiDiv_map_le α _ _ measurable_snd.aemeasurable measurable_snd.aemeasurable

end TauCeti
