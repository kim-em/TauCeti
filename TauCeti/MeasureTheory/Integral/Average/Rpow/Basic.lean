/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Averages of real powers

Monotonicity, dominated convergence, and vanishing for averages of real powers $`f^p` and
$`(f + \delta)^p` of nonnegative functions.

## Main results

* {forward}`TauCeti.integrable_and_average_rpow_le`: if $`(f + \delta)^s` is integrable then so is
  $`f^s`, with a smaller average.
* {forward}`TauCeti.tendsto_average_add_rpow`: dominated convergence for the averages of
  $`(f + \delta k)^p` for $`f` in $`L^p` on a finite measure space and $`\delta k \ge 0` tending to
  $`0`.
* {forward}`TauCeti.ae_eq_zero_of_setAverage_rpow_eq_zero`: a nonnegative $`L^q` function whose
  $`p`-th power has vanishing average over a set of finite positive measure vanishes almost
  everywhere there.
* {forward}`TauCeti.average_rpow_le_average_add_const_rpow`: for $`f \ge 0` in $`L^p` on a finite
  measure space, the average of $`f^p` is at most that of $`(f + \delta)^p`.
-/

public section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal

/-- If $`f \ge 0` and $`(f + \delta)^s` is integrable, with $`\delta \ge 0` and $`s \ge 0`, then so
is $`f^s`, and its average is at most that of $`(f + \delta)^s`. -/
theorem integrable_and_average_rpow_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {δ s : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hf0 : ∀ᵐ y ∂μ, 0 ≤ f y) (hint' : Integrable (fun y => (f y + δ) ^ s) μ) :
    Integrable (fun y => f y ^ s) μ ∧ ⨍ y, f y ^ s ∂μ ≤ ⨍ y, (f y + δ) ^ s ∂μ := by
  -- For `s = 0` both powers are identically `1`.
  rcases hs.eq_or_lt with rfl | hs
  · simpa using hint'
  -- Measurability of `f` is recovered from that of `(f + δ) ^ s` by inverting the power.
  have hf : AEStronglyMeasurable f μ :=
    (((hint'.aemeasurable.pow_const s⁻¹).sub_const δ).aestronglyMeasurable).congr <| by
      filter_upwards [hf0] with y hy
      rw [Real.rpow_rpow_inv (by linarith) hs.ne']
      ring
  have hle : ∀ᵐ y ∂μ, f y ^ s ≤ (f y + δ) ^ s :=
    hf0.mono fun y hy => Real.rpow_le_rpow hy (by linarith) hs.le
  have hint : Integrable (fun y => f y ^ s) μ := by
    refine hint'.mono' (hf.aemeasurable.pow_const s).aestronglyMeasurable ?_
    filter_upwards [hf0, hle] with y hy hyle
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hy _)]
  refine ⟨hint, ?_⟩
  rw [average_eq, average_eq]
  exact smul_le_smul_of_nonneg_left (integral_mono_ae hint hint' hle) (by positivity)

/-- Dominated convergence for the averages of $`(f + \delta k)^p`, for $`f \ge 0` in $`L^p` on a
finite measure space, $`0 < p` and $`\delta k \ge 0` tending to $`0`:
$`⨍ (f + \delta k)^p \to ⨍ f^p`. -/
theorem tendsto_average_add_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {p : ℝ} {δ : ℕ → ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hf0 : ∀ᵐ y ∂μ, 0 ≤ f y)
    (hδ0 : ∀ k, 0 ≤ δ k) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ => ⨍ y, (f y + δ k) ^ p ∂μ)
      Filter.atTop (nhds (⨍ y, f y ^ p ∂μ)) := by
  -- Eventually `0 ≤ δ ≤ 1`, so `(f + δ)^p ≤ (f + 1)^p`, which is integrable since `f ∈ Lᵖ`.
  have hbound : Integrable (fun y => (f y + 1) ^ p) μ :=
    (hf.add (memLp_const 1)).integrable_rpow hp
  have hlim : Filter.Tendsto (fun k : ℕ => ∫ y, (f y + δ k) ^ p ∂μ)
      Filter.atTop (nhds (∫ y, f y ^ p ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Filter.Eventually.of_forall fun k => ?_) ?_ hbound ?_
    · exact ((hf.aestronglyMeasurable.aemeasurable.add_const _).pow_const p).aestronglyMeasurable
    · filter_upwards [hδ.eventually (ge_mem_nhds one_pos)] with k hk
      filter_upwards [hf0] with y hy
      have := hδ0 k
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hp.le
    · refine Filter.Eventually.of_forall fun y => ?_
      have hδ' := (tendsto_const_nhds (x := f y)).add hδ
      rw [add_zero] at hδ'
      exact (Real.continuousAt_rpow_const _ p (Or.inr hp.le)).tendsto.comp hδ'
  simp only [average_eq, smul_eq_mul]
  exact hlim.const_mul _

/-- If a nonnegative function in $`L^q` of a set of finite positive measure has vanishing average of
its {lean}`p`-th power, for $`0 < p \le q`, then it vanishes almost everywhere on the set. -/
theorem ae_eq_zero_of_setAverage_rpow_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {p : ℝ} {q : ℝ≥0∞} {g : α → ℝ} (hp : 0 < p)
    (hpq : ENNReal.ofReal p ≤ q) (hs0 : μ s ≠ 0) (hs : μ s ≠ ⊤)
    (hg : MemLp g q (μ.restrict s)) (hg0 : ∀ᵐ x ∂μ.restrict s, 0 ≤ g x)
    (havg : ⨍ x in s, g x ^ p ∂μ = 0) : ∀ᵐ x ∂μ.restrict s, g x = 0 := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hint : IntegrableOn (fun x => g x ^ p) s μ := by
    refine ((hg.mono_exponent hpq).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne'
      ENNReal.ofReal_ne_top).congr ?_
    filter_upwards [hg0] with x hx
    rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hx]
  rw [setAverage_eq, smul_eq_mul, mul_eq_zero, inv_eq_zero] at havg
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (hg0.mono fun x hx => Real.rpow_nonneg hx _) hint).1
    (havg.resolve_left (ENNReal.toReal_pos hs0 hs).ne')
  filter_upwards [hzero, hg0] with x h1 h2
  exact (Real.rpow_eq_zero h2 hp.ne').1 h1

/-- For $`f \ge 0` in $`L^p` on a finite measure space and $`p > 0`, the average of $`f^p` is at
most that of $`(f + \delta)^p` for $`\delta \ge 0`. -/
theorem average_rpow_le_average_add_const_rpow {α : Type*} [MeasurableSpace α]
    {m : Measure α} [IsFiniteMeasure m] {f : α → ℝ} {p δ : ℝ} (hp : 0 < p)
    (hδ : 0 ≤ δ) (hf : MemLp f (ENNReal.ofReal p) m) (hf0 : ∀ᵐ y ∂m, 0 ≤ f y) :
    ⨍ y, f y ^ p ∂m ≤ ⨍ y, (f y + δ) ^ p ∂m := by
  exact (integrable_and_average_rpow_le hp.le hδ hf0
    ((hf.add (memLp_const δ)).integrable_rpow hp)).2

end TauCeti
