/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.WeakDeriv.NormRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm powers in $`W^{1,p}` and the sharpness of the Sobolev exponent

Let $`E` be a real inner product space of finite dimension $`n \ge 1` with an additive Haar measure,
and let $`\Omega` be a bounded open neighbourhood of the origin, such as the unit ball. This file
decides exactly when the norm power $`x \mapsto \|x\|^s` lies in $`W^{1,p}(\Omega)`,
$`1 \le p < \infty`, and uses it to show that the Sobolev exponent $`p^\star = np / (n - p)` of the
embedding $`W^{1,p} \hookrightarrow L^{p^\star}` cannot be improved.

For $`s \ne 0`, $`\|x\|^s` is in $`W^{1,p}(\Omega)` exactly when $`(s - 1) p > -n`
({forward}`TauCeti.exists_w1p_value_ae_eq_norm_rpow_iff`). Its weak gradient is then the classical
one, $`s \|x\|^{s - 2} x`, of norm $`|s| \|x\|^{s - 1}`
({forward}`TauCeti.exists_w1p_value_ae_eq_norm_rpow`); conversely a weak gradient agrees with the
classical one away from the origin, so it cannot be $`p`-integrable when $`(s - 1) p \le -n`
({forward}`TauCeti.not_exists_w1p_value_ae_eq_norm_rpow`, from
{name}`TauCeti.HasWeakFDerivOn.neg_finrank_lt_sub_one_mul_of_integrableOn`). With $`s = -a`,
$`a > 0`, the condition reads $`(a + 1) p < n`.

On the other hand $`\|x\|^s` is in $`L^{p^\star}(\Omega)` exactly when $`s p^\star > -n`
({name}`Bornology.IsBounded.memLp_norm_rpow_restrict_iff`). When $`1 / p^\star + 1 / n = 1 / p` the
two conditions agree, so for every real $`s` the norm power lies in $`W^{1,p}(\Omega)` exactly when
it lies in $`L^{p^\star}(\Omega)` ({forward}`TauCeti.exists_w1p_value_ae_eq_norm_rpow_iff_memLp`).
For each $`q > p^\star`, taking $`s = -n / r` with $`p^\star < r \le q` gives a function of
$`W^{1,p}(\Omega)` outside $`L^r(\Omega)`, hence outside $`L^q(\Omega)`: no Sobolev embedding of
$`W^{1,p}(\Omega)` reaches past $`p^\star` ({forward}`TauCeti.exists_w1p_not_memLp_value`).

## Main declarations

* {forward}`TauCeti.exists_w1p_value_ae_eq_norm_rpow_iff`: $`\|x\|^s \in W^{1,p}(\Omega)` if and
  only if $`(s - 1) p > -n`, for $`s \ne 0`.
* {forward}`TauCeti.exists_w1p_value_ae_eq_norm_rpow_iff_memLp`: $`\|x\|^s \in W^{1,p}(\Omega)` if
  and only if $`\|x\|^s \in L^{p^\star}(\Omega)`.
* {forward}`TauCeti.exists_w1p_not_memLp_value`: for $`q > p^\star` some $`u \in W^{1,p}(\Omega)` is
  not in $`L^q(\Omega)`.

## References

* L. C. Evans, _Partial Differential Equations_, second edition, Section 5.2 (the example
  $`|x|^{-\alpha}` on the unit ball).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Set Topology TopologicalSpace

open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}

/-- For $`1 \le p < \infty` and a bounded open set {lean}`Ω`, the norm power $`x \mapsto \|x\|^s`
lies in $`W^{1,p}(\Omega)` when $`(s - 1) p > -n`, and its weak gradient is the classical gradient
$`s \|x\|^{s - 2} x`. -/
theorem exists_w1p_value_ae_eq_norm_rpow (hp : p ≠ ∞) (hb : Bornology.IsBounded (Ω : Set E))
    (hs : -(Module.finrank ℝ E : ℝ) < (s - 1) * p.toReal) :
    ∃ u : W1p μ Ω p, W1p.value u =ᵐ[μ.restrict Ω] (fun x => ‖x‖ ^ s) ∧
      W1p.gradient u =ᵐ[μ.restrict Ω] fun x => (s * ‖x‖ ^ (s - 2)) • x := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hs1 : 1 - (Module.finrank ℝ E : ℝ) < s := by
    linarith [neg_lt_of_neg_lt_mul (Nat.cast_nonneg _) hp1 hs]
  have hu : MemLp (fun x : E => ‖x‖ ^ s) p (μ.restrict Ω) :=
    hb.memLp_norm_rpow_restrict (mu := μ) hp (by nlinarith)
  have hD : MemLp (fun x : E => (s * ‖x‖ ^ (s - 2)) • innerSL ℝ x) p (μ.restrict Ω) := by
    have hm : AEStronglyMeasurable (fun x : E => (s * ‖x‖ ^ (s - 2)) • innerSL ℝ x)
        (μ.restrict Ω) :=
      (locallyIntegrable_norm_rpow_smul_innerSL (μ := μ) hs1).aestronglyMeasurable.restrict
    exact hb.memLp_of_norm_le_mul_norm_rpow (mu := μ) hp hs hm (norm_rpow_smul_innerSL_le s)
  obtain ⟨u, hval, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hD
    (hasWeakFDerivOn_norm_rpow hs1 Ω)
  refine ⟨u, hval, hgrad.trans (ae_of_all _ fun x => ?_)⟩
  simp only [map_smul, InnerProductSpace.toDual_symm_innerSL]

/-- For $`1 \le p` and $`s \ne 0`, if $`(s - 1) p \le -n` then the norm power $`x \mapsto \|x\|^s`
is not in $`W^{1,p}(\Omega)` for any open neighbourhood {lean}`Ω` of the origin. -/
theorem not_exists_w1p_value_ae_eq_norm_rpow [Nontrivial E]
    (hΩ : (Ω : Set E) ∈ 𝓝 (0 : E)) (hs0 : s ≠ 0)
    (hs : (s - 1) * p.toReal ≤ -(Module.finrank ℝ E : ℝ)) :
    ¬ ∃ u : W1p μ Ω p, W1p.value u =ᵐ[μ.restrict Ω] fun x => ‖x‖ ^ s := by
  rintro ⟨u, hu⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp : p ≠ ∞ := by
    rintro rfl
    have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
    simp only [ENNReal.toReal_top, mul_zero] at hs
    linarith
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_ball.mem_iff.1 hΩ
  -- The weak derivative of `u` is `p`-integrable on the ball.
  have hint := ((Lp.memLp (W1p.gradient u)).mono_measure
    (Measure.restrict_mono hrΩ le_rfl)).integrable_norm_rpow hp0 hp
  simp only [← innerSL_apply_norm ℝ (W1p.gradient u _)] at hint
  exact hs.not_gt (((W1p.hasWeakFDerivOn u).congr_ae hu).neg_finrank_lt_sub_one_mul_of_integrableOn
    hs0 hr hrΩ hint)

/-- *Norm powers in $`W^{1,p}`.* For $`1 \le p < \infty`, $`s \ne 0` and a bounded open
neighbourhood {lean}`Ω` of the origin, $`x \mapsto \|x\|^s` lies in $`W^{1,p}(\Omega)` exactly when
$`(s - 1) p > -n`. For $`s = -a` with $`a > 0` this reads $`(a + 1) p < n`. -/
theorem exists_w1p_value_ae_eq_norm_rpow_iff [Nontrivial E] (hp : p ≠ ∞)
    (hb : Bornology.IsBounded (Ω : Set E)) (hΩ : (Ω : Set E) ∈ 𝓝 (0 : E)) (hs0 : s ≠ 0) :
    (∃ u : W1p μ Ω p, W1p.value u =ᵐ[μ.restrict Ω] fun x => ‖x‖ ^ s) ↔
      -(Module.finrank ℝ E : ℝ) < (s - 1) * p.toReal :=
  ⟨fun h => not_le.1 fun hs => not_exists_w1p_value_ae_eq_norm_rpow hΩ hs0 hs h,
    fun hs => (exists_w1p_value_ae_eq_norm_rpow hp hb hs).imp fun _ h => h.1⟩

variable {pstar : ℝ≥0∞}

/-- *The Sobolev exponent of norm powers.* Let $`1 \le p` and let $`p^\star < \infty` be the Sobolev
exponent, $`1 / p^\star + 1 / n = 1 / p`, so that $`p < n`. On a bounded open neighbourhood
{lean}`Ω` of the origin, the norm power $`x \mapsto \|x\|^s` lies in $`W^{1,p}(\Omega)` exactly when
it lies in $`L^{p^\star}(\Omega)`, for every real {lean}`s`. -/
theorem exists_w1p_value_ae_eq_norm_rpow_iff_memLp (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hb : Bornology.IsBounded (Ω : Set E)) (hΩ : (Ω : Set E) ∈ 𝓝 (0 : E)) (s : ℝ) :
    (∃ u : W1p μ Ω p, W1p.value u =ᵐ[μ.restrict Ω] fun x => ‖x‖ ^ s) ↔
      MemLp (fun x : E => ‖x‖ ^ s) pstar (μ.restrict Ω) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have := nontrivial_of_inv_add_inv_eq_inv (E := E) hp0 hexp
  have hp := ne_top_of_inv_add_inv_eq_inv hexp
  rw [hb.memLp_norm_rpow_restrict_iff hΩ hpstar]
  rcases eq_or_ne s 0 with rfl | hs0
  · -- The constant `‖x‖ ^ 0 = 1` lies in both spaces.
    have h0 : -(Module.finrank ℝ E : ℝ) < 0 * pstar.toReal := by
      rw [zero_mul, neg_lt_zero]
      exact_mod_cast Module.finrank_pos
    exact iff_of_true ((exists_w1p_value_ae_eq_norm_rpow hp hb
      ((neg_natCast_lt_sub_one_mul_iff_of_inv_add_inv_eq_inv hp0 hpstar hexp).2 h0)).imp
        fun _ h => h.1) h0
  · rw [← neg_natCast_lt_sub_one_mul_iff_of_inv_add_inv_eq_inv hp0 hpstar hexp]
    exact exists_w1p_value_ae_eq_norm_rpow_iff hp hb hΩ hs0

/-- *The Sobolev exponent is sharp.* Let $`1 \le p` and let $`p^\star` be the Sobolev exponent,
$`1 / p^\star + 1 / n = 1 / p`. On a bounded open neighbourhood {lean}`Ω` of the origin, for every
$`q > p^\star` (so that $`p^\star < \infty` and $`p < n`) there is $`u \in W^{1,p}(\Omega)` which is
not in $`L^q(\Omega)`: a norm power $`\|x\|^{-n / r}` with $`p^\star < r \le q`. -/
theorem exists_w1p_not_memLp_value
    (hexp : pstar⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hb : Bornology.IsBounded (Ω : Set E)) (hΩ : (Ω : Set E) ∈ 𝓝 (0 : E)) {q : ℝ≥0∞}
    (hq : pstar < q) : ∃ u : W1p μ Ω p, ¬ MemLp (W1p.value u) q (μ.restrict Ω) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have := nontrivial_of_inv_add_inv_eq_inv (E := E) hp0 hexp
  have hpstar := hq.ne_top
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn : 0 < n := by simp [n, Module.finrank_pos]
  have hp := ne_top_of_inv_add_inv_eq_inv hexp
  -- A finite exponent `r` with `p⋆ < r ≤ q`.
  set r : ℝ≥0∞ := min q (pstar + 1)
  have hrq : r ≤ q := min_le_left _ _
  have hr : pstar < r := lt_min hq (ENNReal.lt_add_right hpstar one_ne_zero)
  have hrtop : r ≠ ∞ := ((min_le_right _ _).trans_lt (ENNReal.add_lt_top.2
    ⟨hpstar.lt_top, ENNReal.one_lt_top⟩)).ne
  have hr0 : r ≠ 0 := (pos_of_gt hr).ne'
  have hrr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hpr : pstar.toReal < r.toReal := (ENNReal.toReal_lt_toReal hpstar hrtop).2 hr
  -- The norm power `‖x‖ ^ (-n / r)` is in `L^{p⋆}`, hence in `W^{1,p}`, but not in `L^r`.
  have hs : -n < -n / r.toReal * pstar.toReal := by
    rw [neg_div, neg_mul, neg_lt_neg_iff, div_mul_eq_mul_div, div_lt_iff₀ hrr]
    exact mul_lt_mul_of_pos_left hpr hn
  obtain ⟨u, hu, -⟩ := exists_w1p_value_ae_eq_norm_rpow (μ := μ) hp hb
    ((neg_natCast_lt_sub_one_mul_iff_of_inv_add_inv_eq_inv hp0 hpstar hexp).2 hs)
  refine ⟨u, fun hq' => ?_⟩
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hmem := (hq'.ae_eq hu).mono_exponent hrq
  rw [hb.memLp_norm_rpow_restrict_iff hΩ hrtop, div_mul_cancel₀ _ hrr.ne'] at hmem
  exact lt_irrefl _ hmem

end TauCeti
