/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.Topology.MetricSpace.Dilation
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Measure.SeparableMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# Separability of Bochner spaces

A measure $`\mu` is separable ({name}`MeasureTheory.IsSeparable` μ) when a countable family of
measurable sets approximates every measurable set of finite measure, in the measure of the symmetric
difference. For $`1 \le p < \infty`, Mathlib shows that $`L^p(\mu; E)` is second countable when
$`\mu` and $`E` are separable ({name}`MeasureTheory.Lp.SecondCountableTopology`). This file proves
the converse: a nonzero Bochner space $`L^p(\mu; E)` with $`1 \le p < \infty` is separable exactly
when $`E` and $`\mu` are separable.

Both necessary conditions come from indicator classes. For a measurable set $`s` of finite positive
measure, $`c \mapsto [𝟙_s c]` multiplies distances by $`\mu(s)^{1 / p}`
({name}`TauCeti.dist_indicatorConstLp_eq_dist_mul`), so it embeds $`E` into $`L^p(\mu; E)`; for
$`p = \infty` and $`\mu \ne 0` the constant classes $`c \mapsto [c]` embed $`E` isometrically,
whatever the measure of the measurable sets. For a fixed $`x \ne 0`, finite $`p` and measurable sets
$`s`, $`t` of finite measure, the distance between $`[𝟙_s x]` and $`[𝟙_t x]` is
$`\|x\| \, \mu(s \mathbin{\Delta} t)^{1 / p}`; for $`p = \infty` it is $`0` when
$`s \mathbin{\Delta} t` is null and $`\|x\|` otherwise. Either way, closeness of these classes
forces $`\mu(s \mathbin{\Delta} t)` to be small
({name}`TauCeti.exists_measure_symmDiff_lt_of_dist_indicatorConstLp_lt`), so a countable dense
subset of them yields a countable dense subset of the measurable sets of finite measure with the
pseudo-distance $`\mu(s \mathbin{\Delta} t)`, that is, separability of $`\mu`
({name}`TauCeti.isSeparable_iff_separableSpace_measuredSets_measure_ne_top`). These two arguments
work for every $`1 \le p \le \infty`.

The approach follows Mathlib's {name}`MeasureTheory.completeSpace_of_completeSpace_Lp`, and the
scalar space $`L^p(\mu; \mathbb{R})` is nonzero as soon as $`L^p(\mu; E)` is, by Mathlib's
{name}`MeasureTheory.nontrivial_Lp_real_of_nontrivial_Lp`. The nontriviality criterion
{name}`TauCeti.nontrivial_Lp_iff`, which locates the set of finite positive measure for finite $`p`,
is in {module}`TauCeti.MeasureTheory.Function.Lp.Basic`.

## Main results

* {forward}`TauCeti.separableSpace_of_separableSpace_Lp`: if $`L^p(\mu; E)` is separable and
  $`L^p(\mu; \mathbb{R})` is nonzero, then $`E` is separable.
* {forward}`TauCeti.isSeparable_of_separableSpace_Lp`: if $`L^p(\mu; E)` is separable and $`E` is
  nonzero, then $`\mu` is separable.
* {forward}`TauCeti.separableSpace_Lp_iff`: for $`1 \le p < \infty` and nonzero $`L^p(\mu; E)`,
  separability of $`L^p(\mu; E)` is equivalent to separability of $`E` and of $`\mu`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Definition 1.2.27 and Proposition 1.2.29.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal symmDiff

namespace TauCeti

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]

variable (μ p) in
/-- For $`1 \le p \le \infty`, separability of a Bochner space $`L^p(\mu; E)` forces separability of
{lean}`E`, as soon as the scalar space $`L^p(\mu; \mathbb{R})` is nonzero. -/
theorem separableSpace_of_separableSpace_Lp [Fact (1 ≤ p)] [SeparableSpace (Lp E p μ)]
    [Nontrivial (Lp ℝ p μ)] : SeparableSpace E := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  suffices h : ∃ f : E → Lp E p μ, ∃ r : ℝ≥0, r ≠ 0 ∧ ∀ a b, dist (f a) (f b) = r * dist a b by
    obtain ⟨f, h⟩ := h
    rw [← isSeparable_univ_iff, ← preimage_univ (f := Dilation.mkOfDistEq f h)]
    exact (Dilation.isUniformInducing _).isInducing.isSeparable_preimage
      (.of_separableSpace univ)
  rcases eq_or_ne p ∞ with rfl | hp
  · have hμ : μ ≠ 0 := by
      rintro rfl
      exact not_nontrivial (Lp ℝ ∞ (0 : Measure α)) inferInstance
    refine ⟨fun c ↦ (memLp_top_const c).toLp _, 1, one_ne_zero, fun a b ↦ ?_⟩
    simp only [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, NNReal.coe_one, one_mul, Pi.sub_def]
    simp [eLpNorm_const _ ENNReal.top_ne_zero hμ]
  · obtain ⟨-, s, hs, hμs0, hμs⟩ := (nontrivial_Lp_iff (E := ℝ) (μ := μ) hp).1 inferInstance
    have hC : 0 < μ.real s ^ (1 / p.toReal) :=
      Real.rpow_pos_of_pos (measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff hμs).2 hμs0)) _
    refine ⟨indicatorConstLp p hs hμs, Real.toNNReal _, (Real.toNNReal_pos.2 hC).ne',
      fun a b ↦ ?_⟩
    rw [dist_indicatorConstLp_eq_dist_mul hp0 hs hμs hμs0, Real.coe_toNNReal _ hC.le, mul_comm]

variable (E p) in
/-- For $`1 \le p \le \infty`, separability of a Bochner space $`L^p(\mu; E)` with nonzero {lean}`E`
forces separability of the measure {lean}`μ`. -/
theorem isSeparable_of_separableSpace_Lp [Fact (1 ≤ p)] [Nontrivial E]
    [SeparableSpace (Lp E p μ)] : IsSeparable μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let F : {s : MeasuredSets μ // μ s ≠ ∞} → Lp E p μ :=
    fun s ↦ indicatorConstLp p s.val.property s.property x
  obtain ⟨D, hDF, hDc, hFD⟩ :=
    (IsSeparable.of_separableSpace (range F)).exists_countable_dense_subset
  obtain ⟨U, -, hUi, hUD⟩ :=
    (show SurjOn F univ D from fun d hd ↦ by simpa using hDF hd).exists_subset_injOn_image_eq
  refine isSeparable_iff_separableSpace_measuredSets_measure_ne_top.2
    ⟨U, (mapsTo_image F U).countable_of_injOn hUi (hUD ▸ hDc), fun s ↦ ?_⟩
  refine mem_closure_iff_measure_symmDiff_lt.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_measure_symmDiff_lt_of_dist_indicatorConstLp_lt (μ := μ) hp0 hx hε
  obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.1 (hFD ⟨s, rfl⟩) δ hδ
  rw [← hUD] at hdD
  obtain ⟨t, htU, rfl⟩ := hdD
  exact ⟨t, htU, hδε _ _ _ _ hd⟩

/-- *Separability of Bochner spaces.* For $`1 \le p < \infty`, a nonzero Bochner space
$`L^p(\mu; E)` is separable exactly when {lean}`E` is separable and the measure {lean}`μ` is
separable. -/
theorem separableSpace_Lp_iff [Fact (1 ≤ p)] (hp : p ≠ ∞) [Nontrivial (Lp E p μ)] :
    SeparableSpace (Lp E p μ) ↔ SeparableSpace E ∧ IsSeparable μ := by
  have := ((nontrivial_Lp_iff (E := E) (μ := μ) hp).1 inferInstance).1
  have := nontrivial_Lp_real_of_nontrivial_Lp E p μ
  constructor
  · intro _
    exact ⟨separableSpace_of_separableSpace_Lp μ p, isSeparable_of_separableSpace_Lp E p⟩
  · rintro ⟨_, _⟩
    have : Fact (p ≠ ∞) := ⟨hp⟩
    infer_instance

end TauCeti
