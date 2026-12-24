/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.Measurable
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: strong continuity of the pullback representation of a measurable action

Checks for {name}`TauCeti.continuous_lpKoopman_apply_of_measurableSMul₂` and
{name}`TauCeti.tendsto_measure_preimage_inv_smul_symmDiff`, on the translations $`x \mapsto t + x`
of $`\mathbb{R}` with Lebesgue measure, read as the action of {lean}`Multiplicative ℝ`:

* for $`1 \le p < \infty` the orbit $`t \mapsto \pi(t) 1_{[0,1]}` is continuous in $`L^p`, although
  in $`L^{\infty}` it is not continuous at $`0`
  ({name (scope := "TauCeti.Examples.RepresentationTheory.Continuous.LpKoopman")}`TauCeti.Examples.LpKoopman.not_continuousAt_lpKoopman_unitIcc_top`);
* $`\operatorname{volume}([t, t + 1] \mathbin{\Delta} [0, 1]) \to 0` as $`t \to 0`.
-/

public section

open MeasureTheory TauCeti Set Filter Topology
open scoped ENNReal symmDiff

namespace TauCeti.Examples.LpKoopmanMeasurable

/-- The translations of $`\mathbb{R}`, as the action of {lean}`Multiplicative ℝ`, preserve Lebesgue
measure. -/
theorem measurePreserving_translate (t : Multiplicative ℝ) :
    MeasurePreserving (t • · : ℝ → ℝ) volume volume :=
  measurePreserving_multiplicative_smul volume t

/-- *Check.* For $`1 \le p < \infty`, the orbit $`t \mapsto \pi(t) 1_{[0,1]}` of the translations of
$`\mathbb{R}` is continuous in $`L^p`. -/
theorem continuous_lpKoopman_indicator_Icc (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Continuous fun t : ℝ ↦ lpKoopman ℂ ℂ p volume measurePreserving_translate
      (Multiplicative.ofAdd t)
      (indicatorConstLp p (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (by simp) (1 : ℂ)) :=
  (continuous_lpKoopman_apply_of_measurableSMul₂ measurePreserving_translate hp _).comp
    continuous_ofAdd

/-- *Check.* The measure of {forward_lean}`[t, t + 1] ∆ [0, 1]` tends to $`0` as $`t \to 0`. -/
theorem tendsto_volume_Icc_symmDiff :
    Tendsto (fun t : ℝ ↦ volume (Icc t (t + 1) ∆ Icc 0 1)) (𝓝 0) (𝓝 0) := by
  have h := (tendsto_measure_preimage_inv_smul_symmDiff measurePreserving_translate
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (by simp) 1).comp
    (continuous_ofAdd.tendsto (0 : ℝ))
  refine h.congr fun t ↦ congrArg volume ?_
  ext x
  simp only [inv_one, one_smul, preimage_id', mem_symmDiff, mem_preimage, mem_Icc]
  rw [← ofAdd_neg, ofAdd_smul, vadd_eq_add]
  constructor <;> rintro (⟨⟨h₁, h₂⟩, h₃⟩ | ⟨⟨h₁, h₂⟩, h₃⟩) <;>
    [left; right; left; right] <;> refine ⟨⟨by linarith, by linarith⟩, fun h ↦ h₃ ⟨?_, ?_⟩⟩ <;>
    linarith [h.1, h.2]

end TauCeti.Examples.LpKoopmanMeasurable
