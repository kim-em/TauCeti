/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Conjugation
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Estimate
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.PowerSingularity
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Product
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Divergence of the resonant series of a function with non-integrable square

Bony's decomposition ({name}`TauCeti.BesovSpace.lowPass_smul_lowPass`) writes the product
$`S_M u \cdot S_M v` of the low-frequency cut-offs $`S_M = \sum_{k < M} \Delta_k` as the truncations
of the two paraproducts $`T_u v`, $`T_v u` and of the resonant part

$`R(u, v) = \sum_{|j - k| \le N} \Delta_j u \cdot \Delta_k v`.

For $`u \in \mathcal{C}^{\alpha}` and $`v \in \mathcal{C}^{\beta}` the resonant part converges when
$`\alpha + \beta > 0` ({name}`TauCeti.BesovSpace.tendsto_sum_block_smul_sum_resonantCLM`), and the
product $`u v` is then defined ({name}`TauCeti.BesovSpace.smulL`). This file shows that the
condition $`\alpha + \beta > 0` cannot simply be dropped: the resonant series can diverge, and the
products of the cut-offs with it.

Let $`u` be an element of a Besov space $`B^s_{\infty,q}` whose tempered distribution is a real
$`L^p` function $`f` with $`f^2` not locally integrable. Then the products $`S_M u \cdot S_M u` do
not converge in the tempered distributions
({forward}`TauCeti.BesovSpace.not_tendsto_lowPass_smul_lowPass`): a nonnegative bump $`\psi` with
$`\int \psi f^2 = \infty` has pairings $`\int \psi (S_M u)^2` that are unbounded, by Fatou's lemma,
since $`S_M u \to f` in $`L^p` ({name}`TauCeti.BesovSpace.tendsto_lowPass_of_toDistr_eq`) and the
cut-offs of a real function are real. Both paraproducts converge whatever the regularity, since $`u`
lies in $`\mathcal{C}^{s'}` for some $`s' < 0`, where the paraproduct estimates hold for every
second factor ({name}`TauCeti.BesovSpace.paraproductNegCLM`,
{name}`TauCeti.BesovSpace.paraproductRightNegCLM`). So the truncated resonant sums
$`\sum_{j < M} \Delta_j u \cdot \sum_{k < M, |k - j| \le N} \Delta_k u` of Bony's decomposition
diverge as well ({forward}`TauCeti.BesovSpace.not_tendsto_sum_block_smul_sum_block`).

The model case is $`u = \|x\|^{-n/2}` cut off outside the unit ball, in dimension $`n \ge 1`. It
lies in $`\mathcal{C}^{-n/2}` and its square $`\|x\|^{-n}` is not locally integrable
({name}`TauCeti.BesovSpace.exists_memBesov_and_not_locallyIntegrable_mul_self`), so its resonant
series diverges ({forward}`TauCeti.BesovSpace.exists_not_tendsto_sum_block_smul_sum_block`). Here
the total regularity is $`\alpha + \beta = -n`. On the line this is
$`|x|^{-1/2} \in \mathcal{C}^{-1/2}`, whose square is $`|x|^{-1}`.

## Main declarations

* {forward}`TauCeti.BesovSpace.not_tendsto_lowPass_smul_lowPass`: the products $`S_M u \cdot S_M u`
  diverge.
* {forward}`TauCeti.BesovSpace.not_tendsto_sum_block_smul_sum_block`: the truncated resonant sums
  diverge.
* {forward}`TauCeti.BesovSpace.exists_not_tendsto_sum_block_smul_sum_block`: the resonant series of
  $`\|x\|^{-n/2}` cut off outside the unit ball diverges.

## References

* J.-M. Bony, *Calcul symbolique et propagation des singularités pour les équations aux dérivées
  partielles non linéaires*, Ann. Sci. École Norm. Sup. (4) 14 (1981), 209–246.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.8.
-/

public section

noncomputable section

open MeasureTheory Filter TemperedDistribution
open scoped ENNReal SchwartzMap ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti.BesovSpace

/-- The pairing of the square of an almost everywhere real bounded function {lean}`g` with a
Schwartz function {lean}`Ψ` taking the nonnegative real values {lean}`ψ` is the weighted square
integral $`\int \psi |g|^2`. -/
private theorem enorm_toTemperedDistribution_smul_apply {ψ : E → ℝ} (hψ0 : ∀ x, 0 ≤ ψ x)
    {Ψ : 𝓢(E, ℂ)} (hΨ : ∀ x, Ψ x = ψ x)
    (g : Lp ℂ ∞ (volume : Measure E)) (hg : ∀ᵐ x, conj (g x) = g x) :
    ‖((g • g : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)) Ψ‖ₑ =
      ∫⁻ x, ENNReal.ofReal (ψ x) * ‖g x‖ₑ ^ 2 := by
  have hpt : ∀ᵐ x, Ψ x • (g • g : Lp ℂ ∞ (volume : Measure E)) x =
      ((ψ x * ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hg, Lp.coeFn_lpSMul (r := ∞) g g] with x hx hxs
    rw [hxs, Pi.smul_apply', smul_eq_mul, hΨ, smul_eq_mul, Complex.ofReal_mul]
    congr 1
    rw [← Complex.conj_eq_iff_re.1 hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  have hint : Integrable (fun x ↦ ψ x * ‖g x‖ ^ 2) volume := by
    refine (Lp.integrable_schwartzMap_smul Ψ (g • g : Lp ℂ ∞ (volume : Measure E))).norm.congr ?_
    filter_upwards [hpt] with x hx
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (by have := hψ0 x; positivity)]
  rw [Lp.toTemperedDistribution_apply, integral_congr_ae hpt, integral_complex_ofReal,
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun x ↦ by
      have := hψ0 x; positivity),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ by have := hψ0 x; positivity)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_mul (hψ0 x), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The products of the cut-offs of a function with non-integrable square diverge.* Let
$`u \in B^s_{\infty,q}` have as tempered distribution a real $`L^p` function {lean}`f` whose square
is not locally integrable. Then the products $`S_M u \cdot S_M u` of the low-frequency cut-offs of
{lean}`u` do not converge in $`\mathcal{S}'(E, \mathbb{C})`. -/
theorem not_tendsto_lowPass_smul_lowPass (u : BesovSpace ℂ φ s ∞ q)
    {f : Lp ℂ p (volume : Measure E)} (hf : u.toDistr = f) (hreal : ∀ᵐ x, conj (f x) = f x)
    (hsq : ¬LocallyIntegrable (fun x ↦ f x * f x) volume) (T : 𝓢'(E, ℂ)) :
    ¬Tendsto (fun M ↦ ((u.lowPass M • u.lowPass M : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)))
      atTop (𝓝 T) := by
  intro hT
  -- A bounded function has a locally integrable square, so `p` is finite.
  have hp : p ≠ ∞ := by
    rintro rfl
    exact hsq (((Lp.memLp f).mul (r := ∞) (Lp.memLp f)).locallyIntegrable le_top)
  -- A nonnegative bump `ψ` with `∫ ψ |f|² = ∞`, seen as a Schwartz function `Ψ`.
  obtain ⟨ψ, hψd, hψc, hψ0, hψinf⟩ :=
    exists_lintegral_ofReal_mul_enorm_eq_top_of_not_locallyIntegrable (g := fun x ↦ f x * f x)
      ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable f)) hsq
  simp_rw [eNorm_mul, ← sq] at hψinf
  set Ψ : 𝓢(E, ℂ) := (hψc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hψd)
  have hΨ (x : E) : Ψ x = ψ x := HasCompactSupport.toSchwartzMap_toFun _ _ x
  -- The pairings with `Ψ` converge, so they are bounded.
  have hev := ((PointwiseConvergenceCLM.evalCLM (.id ℂ) ℂ Ψ).continuous.tendsto T).comp hT
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hev)
  -- The cut-offs `S_M u` are real, since `u` is.
  set L : ℂ →L⋆[ℂ] ℂ := (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
  have hL : conjPostcompCLM L u.toDistr = u.toDistr := by
    rw [hf]
    exact (conjPostcompCLM_toTemperedDistribution_eq_self_iff L f).2 hreal
  -- The cut-offs converge to `f` in `Lᵖ`, hence almost everywhere along a subsequence.
  have hae (M : ℕ) : u.lowPass M =ᵐ[volume] (ofLpCLM ℂ φ p f).lowPass M :=
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 (by
      rw [coe_lowPass, coe_lowPass, hf, toDistr_ofLpCLM])
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_lowPass_of_toDistr_eq hp (toDistr_ofLpCLM (φ := φ) f))).exists_seq_tendsto_ae
  -- Fatou's lemma bounds the weighted square integral of `f`, which is infinite.
  have hfatou : ∫⁻ x, ENNReal.ofReal (ψ x) * ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal C := by
    calc ∫⁻ x, ENNReal.ofReal (ψ x) * ‖f x‖ₑ ^ 2
        = ∫⁻ x, liminf (fun i ↦ ENNReal.ofReal (ψ x) * ‖u.lowPass (ns i) x‖ₑ ^ 2) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hns, ae_all_iff.2 fun i ↦ hae (ns i)] with x hx hx'
          refine (Tendsto.liminf_eq ?_).symm
          simp only [hx']
          exact ENNReal.Tendsto.const_mul
            (((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_eNorm.tendsto _).comp hx))
            (Or.inr ENNReal.ofReal_ne_top)
      _ ≤ liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (ψ x) * ‖u.lowPass (ns i) x‖ₑ ^ 2) atTop :=
          lintegral_liminf_le' fun i ↦
            (ENNReal.continuous_ofReal.comp hψd.continuous).measurable.aemeasurable.mul
              ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_frequently_le' (.of_forall fun i ↦ ?_)
          rw [← enorm_toTemperedDistribution_smul_apply hψ0 hΨ _ (ae_apply_lowPass_eq hL (ns i)),
            ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hC _ ⟨ns i, rfl⟩)
  rw [hψinf] at hfatou
  exact ENNReal.ofReal_ne_top (top_le_iff.1 hfatou)

/-- *The resonant series of a function with non-integrable square diverges.* Let
$`u \in B^s_{\infty,q}` have as tempered distribution a real $`L^p` function {lean}`f` whose square
is not locally integrable, and let the gap {lean}`N` satisfy {lean}`φ.rOut < 2 ^ N * φ.rIn`. Then
the truncated resonant sums $`\sum_{j < M} \Delta_j u \cdot \sum_{k < M, |k - j| \le N} \Delta_k u`
of Bony's decomposition of $`S_M u \cdot S_M u` do not converge in $`\mathcal{S}'(E, \mathbb{C})`.
-/
theorem not_tendsto_sum_block_smul_sum_block {N : ℕ}
    (hN : φ.rOut < 2 ^ N * φ.rIn) (u : BesovSpace ℂ φ s ∞ q)
    {f : Lp ℂ p (volume : Measure E)} (hf : u.toDistr = f) (hreal : ∀ᵐ x, conj (f x) = f x)
    (hsq : ¬LocallyIntegrable (fun x ↦ f x * f x) volume) (T : 𝓢'(E, ℂ)) :
    ¬Tendsto (fun M ↦ ((∑ j ∈ Finset.range M, (u.block j •
        ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N), u.block k :
          Lp ℂ ∞ (volume : Measure E)) : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)))
      atTop (𝓝 T) := by
  intro hT
  -- Read `u` in `𝒞^{s'}`, `s' = min s (-1) < 0`, where both paraproducts converge.
  have hs : min s (-1) < 0 := (min_le_right _ _).trans_lt (by norm_num)
  set v := (u.memBesov_toDistr.mono (min_le_left s (-1)) le_top).toBesovSpace
  have hv : v.toDistr = u.toDistr := MemBesov.toDistr_toBesovSpace _
  -- Bony's decomposition of `S_M v · S_M v` would then converge.
  refine not_tendsto_lowPass_smul_lowPass v (hv.trans hf) hreal hsq _
    (tendsto_lowPass_smul_lowPass_of_hasSum (r := ∞) v v
      (hasSum_paraproductNegCLM (q := ∞) hN hs v v)
      (hasSum_paraproductRightNegCLM (q := ∞) hN hs v v) (hT.congr fun M ↦ ?_))
  simp only [block_eq_of_toDistr_eq hv]

/-- *The resonant series of $`\|x\|^{-n/2}` diverges.* In dimension $`n \ge 1`, the function
$`\|x\|^{-n/2}` cut off outside the unit ball defines an element $`u` of $`\mathcal{C}^{-n/2}` whose
truncated resonant sums $`\sum_{j < M} \Delta_j u \cdot \sum_{k < M, |k - j| \le N} \Delta_k u` do
not converge in $`\mathcal{S}'(E, \mathbb{C})`, for every gap $`N` with {lean}`φ.rOut` less than
$`2^N` times {lean}`φ.rIn`. The total regularity of the pair $`(u, u)` is $`-n`. -/
theorem exists_not_tendsto_sum_block_smul_sum_block [Nontrivial E] (φ : ContDiffBump (0 : E)) :
    ∃ u : BesovSpace ℂ φ (-(Module.finrank ℝ E / 2 : ℝ)) ∞ ∞,
      (∃ g : Lp ℂ 1 (volume : Measure E), g =ᵐ[volume]
          (Metric.ball (0 : E) 1).indicator
            (fun x ↦ ((‖x‖ ^ (-(Module.finrank ℝ E / 2 : ℝ)) : ℝ) : ℂ)) ∧ u.toDistr = g) ∧
      ∀ N : ℕ, φ.rOut < 2 ^ N * φ.rIn → ∀ T : 𝓢'(E, ℂ),
        ¬Tendsto (fun M ↦ ((∑ j ∈ Finset.range M, (u.block j •
          ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N), u.block k :
            Lp ℂ ∞ (volume : Measure E)) : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)))
          atTop (𝓝 T) := by
  obtain ⟨g, hg, hmem, hsq⟩ := exists_memBesov_and_not_locallyIntegrable_mul_self φ
  have hreal : ∀ᵐ x, conj (g x) = g x := by
    filter_upwards [hg] with x hx
    rw [hx]
    by_cases h : x ∈ Metric.ball (0 : E) 1
    · simp only [Set.indicator_of_mem h, Complex.conj_ofReal]
    · simp only [Set.indicator_of_notMem h, map_zero]
  have hu := hmem.toDistr_toBesovSpace
  exact ⟨hmem.toBesovSpace, ⟨g, hg, hu⟩,
    fun N hN T ↦ not_tendsto_sum_block_smul_sum_block hN _ hu hreal hsq T⟩

end TauCeti.BesovSpace
