/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.UniformIntegrable
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.StronglyMeasurable.CountablyValued
import scripts.DocRoles

set_option doc.verso true

/-!
# Common simple approximation of compatible pairs of functions

Let $`i_0 : X \to Z` and $`i_1 : Y \to Z` be maps preserving zero, for instance the embeddings of
the two spaces of a compatible couple of Banach spaces into a common ambient space. Let
$`f_0 \in L^{p_0}(X)` with $`1 \le p_0 < \infty`, and let $`f_1 : \alpha \to Y` be almost everywhere
strongly measurable with $`i_0 \circ f_0 = i_1 \circ f_1` almost everywhere, so that the pair
$`(f_0, f_1)` takes its values in the intersection of the fibres. This file approximates $`f_0` and
$`f_1` by the _same_ simple functions with values in that intersection:

{forward}`MeasureTheory.MemLp.exists_compatible_simpleFunc_tendsto_eLpNorm_sub` gives simple
functions $`u_n : \alpha \to X` and $`v_n : \alpha \to Y` with $`i_0 \circ u_n = i_1 \circ v_n`
everywhere and supports of finite measure, such that $`u_n \to f_0` in $`L^{p_0}` while
$`\|v_n - f_1\|_{p_1} \le \|f_1\|_{p_1} + 1/n`. Here the exponent $`1 \le p_1 \le \infty` is fixed
in advance: for each such $`p_1` there exist such sequences, which may depend on $`p_1`.

At an infinite exponent $`p_1` the second error need not tend to zero, since simple functions are
not dense in Banach-valued $`L^\infty`. When $`\|f_1\|_{p_1} < \infty`, that is when
$`f_1 \in L^{p_1}`, the bound shows that the second error stays bounded, and this is what
interpolation needs: an error that tends to zero in the first endpoint norm and stays bounded in the
second tends to zero in every norm dominated by a geometric mean
$`\|g\|_{p_0}^{1-\theta} \|g\|_{p_1}^{\theta}` of the two, $`0 < \theta < 1`, such as the
$`L^{p_{\theta}}` norm by Hölder's inequality. This is the density step for identifying the
interpolation spaces of a couple of Bochner spaces $`L^{p_0}(X_0)` and $`L^{p_1}(X_1)` with Bochner
spaces of interpolated fibres.

## Implementation notes

The approximants live on the sets $`\{\|f_0\| \ge 1/n\}`, which have finite measure by Chebyshev's
inequality. On each of them the pair $`(f_0, f_1)` is approximated uniformly outside a small set by
a simple function with values in the set $`\{(x, y) \mid i_0(x) = i_1(y)\}`
({name}`MeasureTheory.AEStronglyMeasurable.exists_simpleFunc_measure_inter_dist_ge_lt`), which is
then cut down to the set where the uniform bound holds. Absolute continuity of the $`L^{p_0}` norm
of $`f_0` makes the discarded part small in $`L^{p_0}`, and there the error in the second coordinate
is just $`\|f_1\|`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Section 2.2 (interpolation of Bochner spaces).
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {α X Y Z F₀ F₁ : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [Zero Z]
  [FunLike F₀ X Z] [ZeroHomClass F₀ X Z] [FunLike F₁ Y Z] [ZeroHomClass F₁ Y Z]
  {i₀ : F₀} {i₁ : F₁}

/-- One approximation step on a set {lean}`B` of finite measure: compatible simple functions $`u`
and $`v`, vanishing outside a measurable $`C \subseteq B` with $`\mu(B \setminus C) < \delta`, are
{lean}`ε`-close to {lean}`g₀` and {lean}`g₁` on $`C`. -/
private lemma exists_compatible_simpleFunc_step {g₀ : α → X} {g₁ : α → Y}
    (hg₀ : StronglyMeasurable g₀) (hg₁ : StronglyMeasurable g₁)
    (hc : ∀ᵐ x ∂μ, i₀ (g₀ x) = i₁ (g₁ x)) {B : Set α} (hB : MeasurableSet B) (hμB : μ B ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (C : Set α) (u : SimpleFunc α X) (v : SimpleFunc α Y), MeasurableSet C ∧ C ⊆ B ∧
      μ (B \ C) < δ ∧ (∀ x, i₀ (u x) = i₁ (v x)) ∧
      (∀ x ∈ C, ‖u x - g₀ x‖ < ε ∧ ‖v x - g₁ x‖ < ε) ∧ ∀ x ∉ C, u x = 0 ∧ v x = 0 := by
  set G : α → X × Y := fun x ↦ (g₀ x, g₁ x)
  have hG : StronglyMeasurable G := hg₀.prodMk hg₁
  -- Approximate the pair by a simple function with values in the fibre intersection.
  obtain ⟨φ, hφK, -, hφ⟩ := hG.aestronglyMeasurable.exists_simpleFunc_measure_inter_dist_ge_lt
    (K := {z : X × Y | i₀ z.1 = i₁ z.2}) hc hμB hε hδ
  set C := B ∩ {x | dist (G x) (φ x) < ε}
  have hC : MeasurableSet C := hB.inter <|
    measurableSet_lt (hG.dist φ.stronglyMeasurable).measurable measurable_const
  have hψ (x : α) : φ.restrict C x = C.indicator φ x := SimpleFunc.restrict_apply φ hC x
  have hBC : μ (B \ C) ≤ μ (B ∩ {x | ε ≤ dist (G x) (φ x)}) :=
    measure_mono fun x ⟨hxB, hxC⟩ ↦
      ⟨hxB, (le_of_not_gt fun h ↦ hxC ⟨hxB, h⟩ : ε ≤ dist (G x) (φ x))⟩
  refine ⟨C, (φ.restrict C).map Prod.fst, (φ.restrict C).map Prod.snd, hC, inter_subset_left,
    hBC.trans_lt hφ, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [SimpleFunc.map_apply, hψ]
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      rcases hφK ⟨x, rfl⟩ with h | h
      · simp [h]
      · exact h
    · simp [indicator_of_notMem hx]
  · simp only [SimpleFunc.map_apply, hψ, indicator_of_mem hx, ← dist_eq_norm]
    have h : dist (φ x) (G x) < ε := dist_comm (G x) (φ x) ▸ hx.2
    rw [Prod.dist_eq] at h
    exact ⟨(le_max_left _ _).trans_lt h, (le_max_right _ _).trans_lt h⟩
  · simp [hψ, indicator_of_notMem hx]

variable {p₀ p₁ : ℝ≥0∞}

/-- The approximation at level {lean}`n`: compatible simple functions vanishing outside the set
$`\{\|g_0\| \ge 1/n\}`, whose errors are at most the $`L^{p_0}` norm of {lean}`g₀` outside that set
plus $`2/n`, respectively the $`L^{p_1}` norm of {lean}`g₁` plus $`1/n`. -/
private lemma exists_compatible_simpleFunc_level {g₀ : α → X} {g₁ : α → Y}
    (hg₀ : StronglyMeasurable g₀) (hg₁ : StronglyMeasurable g₁) (hg₀p : MemLp g₀ p₀ μ)
    (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≠ ∞) (hp₁ : 1 ≤ p₁) (hc : ∀ᵐ x ∂μ, i₀ (g₀ x) = i₁ (g₁ x))
    (n : ℕ) :
    ∃ (u : SimpleFunc α X) (v : SimpleFunc α Y), (∀ x, i₀ (u x) = i₁ (v x)) ∧
      μ (support u) < ∞ ∧ μ (support v) < ∞ ∧
      eLpNorm (⇑u - g₀) p₀ μ ≤
        eLpNorm ({x | (n : ℝ≥0∞)⁻¹ ≤ ‖g₀ x‖ₑ}ᶜ.indicator g₀) p₀ μ + 2 * (n : ℝ≥0∞)⁻¹ ∧
      eLpNorm (⇑v - g₁) p₁ μ ≤ eLpNorm g₁ p₁ μ + (n : ℝ≥0∞)⁻¹ := by
  -- The set `B = {‖g₀‖ ≥ 1/n}` has finite measure by Chebyshev's inequality.
  set B : Set α := {x | (n : ℝ≥0∞)⁻¹ ≤ ‖g₀ x‖ₑ}
  have hB : MeasurableSet B := measurableSet_le measurable_const hg₀.eNorm
  have hμB : μ B ≠ ∞ :=
    (hg₀p.meas_ge_lt_top'_eNorm (zero_lt_one.trans_le hp₀).ne' hp₀' (by simp) (by simp)).ne
  have hn : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
  -- The tolerance `ε` keeps the uniform error on `B` below `1/n` in both norms, and sets of
  -- measure at most `δ` carry `L^{p₀}` mass of `g₀` at most `1/n`.
  have hM : μ B ^ (1 / p₀.toReal) + μ B ^ (1 / p₁.toReal) ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) hμB,
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hμB⟩
  obtain ⟨ε, hε0, hεM⟩ := ENNReal.exists_nnreal_pos_mul_lt hM hn
  obtain ⟨δ, hδ0, hδ⟩ := hg₀p.eLpNorm_indicator_le hp₀ hp₀' (pos_iff_ne_zero.2 hn)
  obtain ⟨C, u, v, hC, hCB, hμC, huv, hgood, hbad⟩ :=
    exists_compatible_simpleFunc_step hg₀ hg₁ hc hB hμB (NNReal.coe_pos.2 hε0) hδ0.ne'
  have hsupp {s : Set α} (hs : ∀ x ∉ C, x ∉ s) : μ s < ∞ :=
    (measure_mono fun x hx ↦ hCB (not_not.1 fun h ↦ hs x h hx)).trans_lt hμB.lt_top
  -- Outside `C` the first error is `g₀`, which splits into its parts off `B` and on `B \ C`.
  have hsplit : eLpNorm (Cᶜ.indicator g₀) p₀ μ ≤ eLpNorm (Bᶜ.indicator g₀) p₀ μ + (n : ℝ≥0∞)⁻¹ := by
    have hCc : Cᶜ = Bᶜ ∪ (B \ C) := by
      ext x
      by_cases hx : x ∈ B
      · simp [hx]
      · have hxC : x ∉ C := fun h ↦ hx (hCB h)
        simp [hx, hxC]
    rw [hCc, indicator_union_of_disjoint (disjoint_compl_left.mono_right sdiff_subset)]
    exact (eLpNorm_add_le hp₀).trans
      (add_le_add_right (hδ _ (hB.diff hC).nullMeasurableSet hμC.le) _)
  -- The uniform error on `C ⊆ B` is controlled by the choice of `ε`.
  have hC₀ : μ C ^ (1 / p₀.toReal) ≤ μ B ^ (1 / p₀.toReal) + μ B ^ (1 / p₁.toReal) :=
    (ENNReal.rpow_le_rpow (measure_mono hCB) (by positivity)).trans le_self_add
  have hC₁ : μ C ^ (1 / p₁.toReal) ≤ μ B ^ (1 / p₀.toReal) + μ B ^ (1 / p₁.toReal) :=
    (ENNReal.rpow_le_rpow (measure_mono hCB) (by positivity)).trans le_add_self
  refine ⟨u, v, huv, hsupp fun x hx ↦ notMem_support.2 (hbad x hx).1,
    hsupp fun x hx ↦ notMem_support.2 (hbad x hx).2, ?_, ?_⟩
  · refine (TauCeti.eLpNorm_sub_le_of_forall_mem hC u.aestronglyMeasurable
      hg₀.aestronglyMeasurable hp₀ (fun x hx ↦ (hgood x hx).1.le) fun x hx ↦ (hbad x hx).1).trans
      ((add_le_add (le_trans (by gcongr) hεM.le) hsplit).trans_eq ?_)
    ring
  · rw [add_comm]
    exact (TauCeti.eLpNorm_sub_le_of_forall_mem hC v.aestronglyMeasurable
      hg₁.aestronglyMeasurable hp₁ (fun x hx ↦ (hgood x hx).2.le) fun x hx ↦ (hbad x hx).2).trans
      (add_le_add (le_trans (by gcongr) hεM.le)
        (eLpNorm_indicator_le _ hC.compl.nullMeasurableSet))

variable {f₀ : α → X} {f₁ : α → Y}

/-- *Common simple approximation of a compatible pair.* Let $`i_0 : X \to Z` and $`i_1 : Y \to Z`
preserve zero, let $`f_0 \in L^{p_0}` with $`1 \le p_0 < \infty`, and let {lean}`f₁` be almost
everywhere strongly measurable with $`i_0 \circ f_0 = i_1 \circ f_1` almost everywhere. Then for
each fixed $`1 \le p_1 \le \infty` there are simple functions $`u_n` and $`v_n` with
$`i_0 \circ u_n = i_1 \circ v_n` everywhere and supports of finite measure, such that $`u_n \to f_0`
in $`L^{p_0}` and $`\|v_n - f_1\|_{p_1} \le \|f_1\|_{p_1} + 1/n`; in particular the errors
$`v_n - f_1` are bounded in $`L^{p_1}` when $`f_1 \in L^{p_1}`. -/
theorem MemLp.exists_compatible_simpleFunc_tendsto_eLpNorm_sub (hf₀ : MemLp f₀ p₀ μ)
    (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≠ ∞) (hp₁ : 1 ≤ p₁) (hf₁ : AEStronglyMeasurable f₁ μ)
    (hc : ∀ᵐ x ∂μ, i₀ (f₀ x) = i₁ (f₁ x)) :
    ∃ (u : ℕ → SimpleFunc α X) (v : ℕ → SimpleFunc α Y), (∀ n x, i₀ (u n x) = i₁ (v n x)) ∧
      (∀ n, μ (support (u n)) < ∞ ∧ μ (support (v n)) < ∞) ∧
      Tendsto (fun n ↦ eLpNorm (⇑(u n) - f₀) p₀ μ) atTop (𝓝 0) ∧
      ∀ n, eLpNorm (⇑(v n) - f₁) p₁ μ ≤ eLpNorm f₁ p₁ μ + (n : ℝ≥0∞)⁻¹ := by
  -- Strongly measurable representatives `g₀` and `g₁`.
  set g₀ := hf₀.aestronglyMeasurable.mk f₀
  set g₁ := hf₁.mk f₁
  have hg₀ : StronglyMeasurable g₀ := hf₀.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg₀ : f₀ =ᵐ[μ] g₀ := hf₀.aestronglyMeasurable.ae_eq_mk
  have hfg₁ : f₁ =ᵐ[μ] g₁ := hf₁.ae_eq_mk
  have hg₀p : MemLp g₀ p₀ μ := hf₀.ae_eq hfg₀
  have hcg : ∀ᵐ x ∂μ, i₀ (g₀ x) = i₁ (g₁ x) := by
    filter_upwards [hc, hfg₀, hfg₁] with x hx h₀ h₁
    rwa [← h₀, ← h₁]
  choose u v huv hu hv hu₀ hv₁ using exists_compatible_simpleFunc_level hg₀
    hf₁.stronglyMeasurable_mk hg₀p hp₀ hp₀' hp₁ hcg
  refine ⟨u, v, huv, fun n ↦ ⟨hu n, hv n⟩, ?_, fun n ↦ ?_⟩
  · -- The part of `g₀` where `‖g₀‖ < 1/n` tends to zero in `L^{p₀}` by dominated convergence.
    have hoff : Tendsto (fun n : ℕ ↦
        eLpNorm ({x | (n : ℝ≥0∞)⁻¹ ≤ ‖g₀ x‖ₑ}ᶜ.indicator g₀) p₀ μ) atTop (𝓝 0) := by
      have := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (l := atTop) hp₀'
        (f := fun n : ℕ ↦ {x | (n : ℝ≥0∞)⁻¹ ≤ ‖g₀ x‖ₑ}ᶜ.indicator g₀) (g := 0)
        (.of_forall fun n ↦ hg₀.aestronglyMeasurable.indicator
          (measurableSet_le measurable_const hg₀.eNorm).compl) hg₀p (C := 1)
        (.of_forall fun n ↦ .of_forall fun x ↦ by simpa using eNorm_indicator_le_eNorm_self _ _)
        (.of_forall fun x ↦ ?_)
      · simpa using this
      by_cases hx : g₀ x = 0
      · simp [hx]
      obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt (eNorm_ne_zero.2 hx)
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      have hxB : (n : ℝ≥0∞)⁻¹ ≤ ‖g₀ x‖ₑ :=
        le_trans (ENNReal.inv_le_inv' (by exact_mod_cast hn)) hN.le
      simp [hxB]
    have hlim : Tendsto (fun n : ℕ ↦ eLpNorm ({x | (n : ℝ≥0∞)⁻¹ ≤ ‖g₀ x‖ₑ}ᶜ.indicator g₀) p₀ μ +
        2 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      simpa using hoff.add (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
        (.inr ENNReal.ofNat_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ ?_
    rw [eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub hfg₀)]
    exact hu₀ n
  · rw [eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub hfg₁), eLpNorm_congr_ae hfg₁]
    exact hv₁ n

end MeasureTheory
