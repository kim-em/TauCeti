/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import TauCeti.Analysis.Meromorphic.Basic
import TauCeti.MeasureTheory.Integral.Circle.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Cartan's single-circle integral presentation of the proximity function

Mathlib proves Cartan's iterated circle-average formula for
{forward_lean (ns := MeromorphicOn)}`ValueDistribution.proximity (f : ℂ → ℂ) ⊤ R` under a global
{forward_lean (ns := MeromorphicOn)}`Meromorphic (f : ℂ → ℂ)` hypothesis on $`\mathbb{C}`. However,
for a fixed radius $`R`, $`\operatorname{proximity}(f) \top R` depends only on the values of $`f`
along {forward_lean (ns := MeromorphicOn)}`Metric.sphere (0 : ℂ) |R|`. Functions meromorphic only on
a disc (such as the unit disc $`\operatorname{ball}(0, 1)`, where unit-circle singularities may
prevent any global meromorphic extension) still satisfy
{forward_lean (ns := MeromorphicOn)}`MeromorphicOn (f : ℂ → ℂ) (Metric.sphere (0 : ℂ) |R|)` on every
interior circle.

This file localizes Cartan's product-integrability and iterated circle-average theorems to a single
circle {forward_lean (ns := MeromorphicOn)}`Metric.sphere (0 : ℂ) |R|` (for single-circle
arithmetic, translation, and reciprocal properties of {name}`ValueDistribution.proximity`, see
{module -checked}`TauCeti.Analysis.Complex.ValueDistribution.Proximity.Basic`):

* {forward}`MeromorphicOn.integrableOn_log_norm_circleMap_sub`: product integrability of the Cartan
  kernel
  {forward_lean (ns := MeromorphicOn)}`fun ((α, β) : ℝ × ℝ) ↦ Real.log ‖(f : ℂ → ℂ) (circleMap 0 R β) - circleMap 0 1 α‖`
  on $`(0, 2\pi] \times (0, 2\pi]`.
* {forward}`MeromorphicOn.circleIntegrable_circleAverage_log_norm_sub`: circle integrability of
  {forward_lean (ns := MeromorphicOn)}`fun a ↦ Real.circleAverage (Real.log ‖(f : ℂ → ℂ) · - a‖) 0 R`
  on the unit circle.
* {forward}`MeromorphicOn.circleAverage_circleAverage_eq_proximity_top`: for
  $`f : \mathbb{C} \to \mathbb{C}` meromorphic on
  {forward_lean (ns := MeromorphicOn)}`Metric.sphere (0 : ℂ) |R|`,
  {forward_lean (ns := MeromorphicOn)}`Real.circleAverage (fun a ↦ Real.circleAverage (Real.log ‖(f : ℂ → ℂ) · - a‖) 0 R) 0 1 = ValueDistribution.proximity f ⊤ R`.

## Implementation notes

The product-integrability and Fubini arguments localize
{name (scope := "Mathlib.Analysis.Complex.ValueDistribution.Proximity.IntegralPresentation")}`ValueDistribution.Cartan.integrableOn_cartanKernel`,
{name (scope := "Mathlib.Analysis.Complex.ValueDistribution.Proximity.IntegralPresentation")}`ValueDistribution.circleIntegrable_circleAverage_log_norm_sub`,
and
{name (scope := "Mathlib.Analysis.Complex.ValueDistribution.Proximity.IntegralPresentation")}`ValueDistribution.circleAverage_circleAverage_eq_proximity_top`
in {module -checked}`Mathlib.Analysis.Complex.ValueDistribution.Proximity.IntegralPresentation` (by
Matteo Cipollina and Stefan Kebekus) from global
{forward_lean (ns := MeromorphicOn)}`Meromorphic (f : ℂ → ℂ)` to
{forward_lean (ns := MeromorphicOn)}`MeromorphicOn (f : ℂ → ℂ) (Metric.sphere (0 : ℂ) |R|)`. Because
{name (scope := "Mathlib.Analysis.Complex.ValueDistribution.Proximity.IntegralPresentation")}`ValueDistribution.Cartan.cartanKernel`
in Mathlib is unexposed in a {syntax command}`public section` without an unfolding lemma, we state
the public integrability theorem directly for the uncurried kernel. Given that product
integrability, the two iterated circle-average results are instances of the circle-average Fubini
lemmas {name}`MeasureTheory.IntegrableOn.circleIntegrable_circleAverage` and
{name}`TauCeti.circleAverage_circleAverage_swap`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, _The unbounded denominators conjecture_, J. Amer. Math. Soc.
  *38* (2025), 627–702, §6.1.
* S. Lang, _Introduction to Complex Hyperbolic Spaces_, Springer, 1987, §VI.2.
-/

public section

open Filter MeasureTheory Metric Real Set

namespace MeromorphicOn

variable {f : ℂ → ℂ} {R : ℝ}

/-- Private local alias for the Cartan kernel {lean}`log ‖f (circleMap 0 R β) - circleMap 0 1 α‖`
({name (scope := "Mathlib.Analysis.Complex.ValueDistribution.Proximity.IntegralPresentation")}`ValueDistribution.Cartan.cartanKernel`
in Mathlib is unexposed in a {syntax command}`public section`). -/
private noncomputable def localCartanKernel (f : ℂ → ℂ) (R α β : ℝ) : ℝ :=
  Real.log ‖f (circleMap 0 R β) - circleMap 0 1 α‖

private lemma integrableOn_localCartanKernel_left (f : ℂ → ℂ) (R β : ℝ) :
    IntegrableOn (localCartanKernel f R · β) (Ioc 0 (2 * π)) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1
  have h : CircleIntegrable (fun z ↦ Real.log ‖z - f (circleMap 0 R β)‖) 0 1 := by fun_prop
  simpa [localCartanKernel, norm_sub_rev, CircleIntegrable] using h

private lemma measurable_localCartanKernel (hf : MeromorphicOn f (sphere 0 |R|)) :
    Measurable (fun p : ℝ × ℝ ↦ localCartanKernel f R p.1 p.2) := by
  have hf_circle : Measurable (fun β : ℝ ↦ f (circleMap 0 R β)) :=
    hf.measurable_comp (continuous_circleMap 0 R).measurable (circleMap_mem_sphere' 0 R)
  exact Real.measurable_log.comp
    (((hf_circle.comp measurable_snd).sub
      ((continuous_circleMap 0 1).measurable.comp measurable_fst)).norm)

/-- Formula for the angular $`L^1` norm of a slice of the Cartan kernel. Adapted from
{module -checked}`Mathlib.Analysis.Complex.ValueDistribution.Proximity.IntegralPresentation` (Matteo
Cipollina and Stefan Kebekus). -/
private lemma integral_norm_localCartanKernel_eq (f : ℂ → ℂ) (R β : ℝ) :
    ∫ α in Ioc 0 (2 * π), ‖localCartanKernel f R α β‖ =
      2 * (∫ α, (localCartanKernel f R α β)⁺
            ∂(volume.restrict (Ioc 0 (2 * π)))) -
        (2 * π) * log⁺ ‖f (circleMap 0 R β)‖ := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  calc ∫ α, ‖localCartanKernel f R α β‖ ∂μ
    _ = 2 * (∫ α, (localCartanKernel f R α β)⁺ ∂μ) -
          ∫ α, localCartanKernel f R α β ∂μ :=
      integral_abs_eq_two_mul_integral_posPart_sub_integral
        (integrableOn_localCartanKernel_left f R β)
    _ = 2 * (∫ α, (localCartanKernel f R α β)⁺ ∂μ) -
          2 * π * log⁺ ‖f (circleMap 0 R β)‖ := by
      congr
      set z := f (circleMap 0 R β)
      suffices h_avg : circleAverage (Real.log ‖z - ·‖) 0 1 = log⁺ ‖z‖ by
        convert congr(2 * π * $h_avg)
        simp [circleAverage_def, field, localCartanKernel,
          intervalIntegral.integral_of_le two_pi_pos.le]
      simp [norm_sub_rev]

/-- If {lean}`f` is meromorphic on {lean}`sphere 0 |R|`, then the Cartan kernel
{lean}`fun ((α, β) : ℝ × ℝ) ↦ log ‖f (circleMap 0 R β) - circleMap 0 1 α‖` is integrable on
$`(0, 2\pi] \times (0, 2\pi]`. Localizes
{name (scope := "Mathlib.Analysis.Complex.ValueDistribution.Proximity.IntegralPresentation")}`ValueDistribution.Cartan.integrableOn_cartanKernel`
(Matteo Cipollina and Stefan Kebekus) from global {lean}`Meromorphic f` to
{lean}`MeromorphicOn f (sphere 0 |R|)`. -/
theorem integrableOn_log_norm_circleMap_sub (hf : MeromorphicOn f (sphere 0 |R|)) :
    IntegrableOn
      (Function.uncurry fun α β ↦ Real.log ‖f (circleMap 0 R β) - circleMap 0 1 α‖)
      (uIoc 0 (2 * π) ×ˢ uIoc 0 (2 * π)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have hK_meas : Measurable (fun p : ℝ × ℝ ↦ localCartanKernel f R p.1 p.2) :=
    hf.measurable_localCartanKernel
  have hK_pos_meas :
      Measurable (fun p : ℝ × ℝ ↦ (localCartanKernel f R p.1 p.2)⁺) :=
    (_root_.continuous_posPart.measurable).comp hK_meas
  have h_int_posLog : Integrable (fun β ↦ log⁺ ‖f (circleMap 0 R β)‖) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1 hf.circleIntegrable_posLog_norm
  have h_int_bound : Integrable (fun β ↦ log⁺ ‖f (circleMap 0 R β)‖ + Real.log 2) μ :=
    h_int_posLog.add (integrable_const _)
  have h_int_pos :
      Integrable (fun β ↦ ∫ α, (localCartanKernel f R α β)⁺ ∂μ) μ := by
    refine Integrable.mono (h_int_bound.const_mul (2 * π))
      hK_pos_meas.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards with β
    have h_nonneg : 0 ≤ ∫ α, (localCartanKernel f R α β)⁺ ∂μ := by positivity
    have h_b_nonneg : 0 ≤ (2 * π) * (log⁺ ‖f (circleMap 0 R β)‖ + Real.log 2) := by
      positivity [posLog_nonneg (x := ‖f (circleMap 0 R β)‖)]
    rw [Real.norm_of_nonneg h_nonneg, Real.norm_of_nonneg h_b_nonneg]
    have hle : ∫ α, (localCartanKernel f R α β)⁺ ∂μ ≤
        ∫ _, log⁺ ‖f (circleMap 0 R β)‖ + Real.log 2 ∂μ := by
      refine integral_mono_of_nonneg (.of_forall (by simp [posPart])) (integrable_const _)
        (.of_forall fun α ↦ ?_)
      calc (localCartanKernel f R α β)⁺
        _ = log⁺ ‖f (circleMap 0 R β) + (-circleMap 0 1 α)‖ := by
          simp [localCartanKernel, posLog_def, posPart, max_comm, sub_eq_add_neg]
        _ ≤ log⁺ ‖f (circleMap 0 R β)‖ + log⁺ ‖-circleMap 0 1 α‖ + Real.log 2 :=
          posLog_norm_add_le (f (circleMap 0 R β)) (-circleMap 0 1 α)
        _ = log⁺ ‖f (circleMap 0 R β)‖ + Real.log 2 := by
          simp [norm_circleMap_zero, add_comm]
    simp [μ, Real.volume_real_Ioc_of_le two_pi_pos.le] at hle
    linarith
  have h_slice :
      Integrable (fun β ↦ ∫ α, ‖localCartanKernel f R α β‖ ∂μ) μ :=
    Integrable.congr ((h_int_pos.const_mul 2).sub (h_int_posLog.const_mul (2 * π)))
      (Eventually.of_forall fun β ↦ (integral_norm_localCartanKernel_eq f R β).symm)
  rw [Function.uncurry_def, uIoc_of_le two_pi_pos.le, IntegrableOn, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  simpa only [localCartanKernel] using (integrable_prod_iff' hK_meas.aestronglyMeasurable).2
    ⟨Eventually.of_forall (integrableOn_localCartanKernel_left f R), h_slice⟩

/-- Local version of
{name (scope := "Mathlib.Analysis.Complex.ValueDistribution.Proximity.IntegralPresentation")}`ValueDistribution.circleIntegrable_circleAverage_log_norm_sub`:
if {lean}`f` is meromorphic on {lean}`sphere 0 |R|`, then
{forward_lean (ns := MeromorphicOn)}`fun a ↦ Real.circleAverage (Real.log ‖(f : ℂ → ℂ) · - a‖) 0 R`
is circle integrable on the unit circle. -/
theorem circleIntegrable_circleAverage_log_norm_sub (hf : MeromorphicOn f (sphere 0 |R|)) :
    CircleIntegrable (fun a ↦ circleAverage (fun z ↦ Real.log ‖f z - a‖) 0 R) 0 1 :=
  hf.integrableOn_log_norm_circleMap_sub.circleIntegrable_circleAverage
    (F := fun a z ↦ Real.log ‖f z - a‖)

/-- Local version of
{name (scope := "Mathlib.Analysis.Complex.ValueDistribution.Proximity.IntegralPresentation")}`ValueDistribution.circleAverage_circleAverage_eq_proximity_top`:
if {lean}`f` is meromorphic on {lean}`sphere 0 |R|`, then the unit-circle average over $`a` of
$`\operatorname{circleAverage}(\log \lVert f(\cdot) - a \rVert, 0, R)` equals
{lean}`ValueDistribution.proximity f ⊤ R`. -/
theorem circleAverage_circleAverage_eq_proximity_top (hf : MeromorphicOn f (sphere 0 |R|)) :
    circleAverage (fun a ↦ circleAverage (fun z ↦ Real.log ‖f z - a‖) 0 R) 0 1 =
      ValueDistribution.proximity f ⊤ R := by
  rw [TauCeti.circleAverage_circleAverage_swap (F := fun a z ↦ Real.log ‖f z - a‖)
    hf.integrableOn_log_norm_circleMap_sub, ValueDistribution.proximity_top]
  simp [norm_sub_rev]

end MeromorphicOn
