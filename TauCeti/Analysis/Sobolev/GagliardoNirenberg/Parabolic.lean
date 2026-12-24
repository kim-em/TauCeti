/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import scripts.DocRoles

set_option doc.verso true

/-!
# From interpolation in space to parabolic interpolation

Let $`u(t)` be a family in $`W^{1,2}_0(\Omega)`, indexed by a measure space, with
$`u \in L^{\infty}(L^2)` and $`\nabla u \in L^2(L^2)`. For the time interval $`(0, T)` this is the
energy class of a parabolic equation. An interpolation inequality in space bounds some quantity
$`g(t)`, such as $`\|u(t)\|_q`, by $`C \|u(t)\|_2^{1 - \theta} \|\nabla u(t)\|_2^{\theta}` at each
time. By Hölder's inequality in time, $`g` is then in $`L^r` for $`1 / r = \theta / 2`, with

$`\|g\|_{L^r} \le C \|u\|_{L^{\infty}(L^2)}^{1 - \theta} \|\nabla u\|_{L^2(L^2)}^{\theta}`.

The dimension of the space plays no role in this step. It enters through the inequality in space,
which is the Gagliardo–Nirenberg inequality of
{module -checked}`TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2` in dimension at least three, and
of {module -checked}`TauCeti.Analysis.Sobolev.GagliardoNirenberg.Planar` in dimension two.

## Main results

* {forward}`TauCeti.W1p0.eLpNorm_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow_of_ae_le`: the
  bound.
* {forward}`TauCeti.W1p0.memLp_of_ae_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow`: $`g \in L^r`.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- *Hölder's inequality in time for the energy class.* Let $`0 \le \theta \le 1` and
$`1 / r = \theta / 2`. Let {lean}`u` be an almost everywhere strongly measurable family in
$`W^{1,2}_0(\Omega)`, indexed by a measure space. If
$`\|g(t)\| \le C \|u(t)\|_2^{1 - \theta} \|\nabla(u(t))\|_2^{\theta}` for almost every $`t`, then

$`\|g\|_{L^r} \le C \|u\|_{L^{\infty}(L^2)}^{1 - \theta} \|\nabla u\|_{L^2(L^2)}^{\theta}`.

This turns an interpolation inequality in space into a parabolic interpolation inequality. It is
the case $`p_0 = \infty`, $`p_1 = 2` of
{name}`MeasureTheory.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le`. -/
theorem W1p0.eLpNorm_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow_of_ae_le
    {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε] [ContinuousENorm ε] {ν : Measure α}
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {r : ℝ≥0∞} (hr : r⁻¹ = ENNReal.ofReal (θ / 2)) {C : ℝ≥0}
    {Ω : Opens E} {u : α → W1p0 (volume : Measure E) Ω 2} (hu : AEStronglyMeasurable u ν)
    {g : α → ε} (hg : AEStronglyMeasurable g ν)
    (h : ∀ᵐ t ∂ν, ‖g t‖ₑ ≤ C * ‖W1p.value (u t : W1p volume Ω 2)‖ₑ ^ (1 - θ) *
      ‖W1p.gradient (u t : W1p volume Ω 2)‖ₑ ^ θ) :
    eLpNorm g r ν ≤ C * eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ^ (1 - θ) *
      eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ^ θ := by
  refine eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le hθ ?_ hg
    (W1p0.aestronglyMeasurable_value hu) (W1p0.aestronglyMeasurable_gradient hu) h
  simpa [hr, div_eq_mul_inv] using ENNReal.ofReal_div_of_pos (x := θ) two_pos

/-- A function {lean}`g` of time with
$`\|g(t)\| \le C \|u(t)\|_2^{1 - \theta} \|\nabla(u(t))\|_2^{\theta}`, where {lean}`u` is a family
in $`W^{1,2}_0(\Omega)`, lies in $`L^r`, $`1 / r = \theta / 2`, provided $`u \in L^{\infty}(L^2)`
when $`\theta < 1` and $`\nabla u \in L^2(L^2)` when $`0 < \theta`. -/
theorem W1p0.memLp_of_ae_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow
    {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε] [ContinuousENorm ε] {ν : Measure α}
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {r : ℝ≥0∞} (hr : r⁻¹ = ENNReal.ofReal (θ / 2)) {C : ℝ≥0}
    {Ω : Opens E} {u : α → W1p0 (volume : Measure E) Ω 2} (hu : AEStronglyMeasurable u ν)
    {g : α → ε} (hg : AEStronglyMeasurable g ν)
    (h : ∀ᵐ t ∂ν, ‖g t‖ₑ ≤ C * ‖W1p.value (u t : W1p volume Ω 2)‖ₑ ^ (1 - θ) *
      ‖W1p.gradient (u t : W1p volume Ω 2)‖ₑ ^ θ)
    (hvalue : θ < 1 → eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ≠ ∞)
    (hgradient : 0 < θ → eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ≠ ∞) :
    MemLp g r ν := by
  have hfin {x : ℝ≥0∞} {e : ℝ} (he : 0 ≤ e) (hx : 0 < e → x ≠ ∞) : x ^ e ≠ ∞ := by
    rcases he.eq_or_lt with rfl | he'
    · simp
    · exact ENNReal.rpow_ne_top_of_nonneg he (hx he')
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  refine (memLp_iff_eLpNorm_of_ne_zero hr0).mpr
    ((W1p0.eLpNorm_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow_of_ae_le
    hθ hr hu hg h).trans_lt ?_)
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (hfin (sub_nonneg.2 hθ.2) fun h ↦ hvalue (by linarith)).lt_top) (hfin hθ.1 hgradient).lt_top

end TauCeti
