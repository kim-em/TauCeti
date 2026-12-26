/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import TauCeti.Probability.LittlewoodOfford.Concentration
public import TauCeti.Probability.LittlewoodOfford.XNorm
import Mathlib.Analysis.Complex.Isometry
import TauCeti.MeasureTheory.Integral.Lebesgue.BallBound
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import scripts.DocRoles

set_option doc.verso true

/-!
# Concentration probabilities controlled by level sets of the x-norm

For a law $`\nu` on $`\mathbb{C}`, a parameter $`0 \le \mu \le 2` and weights
$`v : \iota \to \mathbb{C}`, the concentration probability $`P_{\mu}(v)`
({name}`TauCeti.Probability.concentrationProb`) has a Fourier representation as a Gaussian average
of a product of factors, one for each weight. After the change of variables
$`\xi \mapsto \overline{\xi}`, the factor of $`v_i` at $`\xi` is at most
$`\exp(-4 \mu \|\xi v_i\|_x^2)`, where $`\|\cdot\|_x` is the x-norm of $`\nu`
({name}`TauCeti.Probability.xNorm`). Hence $`P_{\mu}(v)` is at most the Gaussian average of
$`\exp(-4 \mu \sum_i \|\xi v_i\|_x^2)`.

Splitting this integrand at a level $`s`, and controlling the Gaussian average by the integrals over
closed unit discs, bounds $`P_{\mu}(v)` by the largest volume of the part of a closed unit disc on
which $`\mu \sum_i \|\xi v_i\|_x^2 \le s`, plus an error $`\exp(-4 s)`. This is how Tao and Vu
reduce their forward Littlewood–Offord theorem (Theorem 6.6) to the level set estimate (Lemma 6.7).
For $`\mu > 0`, $`s \ge 0` and each weight $`v_i` repeated $`L_i^2` times with $`L_i > 0`, the
condition $`\mu \sum_i L_i^2 \|\xi v_i\|_x^2 \le s` forces
$`\|\xi v_i\|_x \le \sqrt{s} / (\sqrt{\mu} L_i)` for every $`i`, which is the level set of Lemma
6.7.

## Main results

* {forward}`TauCeti.Probability.ofReal_concentrationProb_le_lintegral_exp_xNorm`: the bound
  $`P_{\mu}(v) \le \int \exp(-4 \mu \sum_i \|\xi v_i\|_x^2) \exp(-\pi |\xi|^2) \, d\xi` for
  $`\mu \le 2` (Tao–Vu, (12)).
* {forward}`TauCeti.Probability.ofReal_concentrationProb_le_mul_iSup_volume_add`: for $`\mu \le 2`
  and every level $`s`, $`P_{\mu}(v) \le (2 e^{\pi} / \pi) (m + \pi e^{-4 s})`, where $`m` is the
  supremum over $`\xi_0` of the volume of
  $`\{\xi \mid |\xi - \xi_0| \le 1, \mu \sum_i \|\xi v_i\|_x^2 \le s\}`.
* {forward}`TauCeti.Probability.ofReal_concentrationProb_comp_sigmaFst_le_mul_iSup_volume_add`: the
  same bound for repeated weights, with the level set cut out by one condition per distinct weight.

## References

* T. Tao and V. Vu, _Random matrices: the circular law_, Commun. Contemp. Math. 10 (2008),
  261–307, Lemma 5.2, formula (12) and the proof of Theorem 6.6 assuming Lemma 6.7,
  https://arxiv.org/abs/0708.2895.
-/

public section

open Complex Finset MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- *The Fourier bound by x-norms* (Tao–Vu, formula (12)). For $`\mu \le 2`, the concentration
probability is at most the Gaussian average of $`\exp(-4 \mu \sum_i \|\xi v_i\|_x^2)`:
$`P_{\mu}(v) \le \int \exp(-4 \mu \sum_i \|\xi v_i\|_x^2) \exp(-\pi |\xi|^2) \, d\xi`. -/
theorem ofReal_concentrationProb_le_lintegral_exp_xNorm (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {μ : ℝ≥0} (hμ : μ ≤ 2) (v : ι → ℂ) :
    ENNReal.ofReal (concentrationProb ν μ v) ≤ ∫⁻ ξ,
      ENNReal.ofReal (rexp (-(4 * μ * ∑ i, xNorm ν (ξ * v i) ^ 2))) *
        ENNReal.ofReal (rexp (-π * ‖ξ‖ ^ 2)) := by
  -- Complex conjugation preserves the Lebesgue measure on `ℂ`.
  rw [ofReal_concentrationProb_eq_lintegral ν hμ, ← conjLIE.measurePreserving.lintegral_comp_emb
    conjLIE.toHomeomorph.measurableEmbedding]
  refine lintegral_mono fun ξ ↦ ?_
  rw [conjLIE_apply, norm_conj, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀
    (fun i _ ↦ (one_sub_div_two_add_div_two_mul_norm_charFun_sq_mem_Icc ν hμ _).1) fun i _ ↦ ?_
  have harg : 2 * (π : ℂ) * conj (v i) * conj ξ = 2 * π * conj (ξ * v i) := by
    rw [map_mul]
    ring
  rw [harg]
  exact one_sub_div_two_add_div_two_mul_norm_charFun_sq_le_exp ν μ (ξ * v i)

/-- *Concentration probabilities are controlled by level sets of the x-norm* (Tao–Vu, proof of
Theorem 6.6 assuming Lemma 6.7). For $`\mu \le 2` and every level {lean}`s`,
$`P_{\mu}(v) \le (2 e^{\pi} / \pi) (m + \pi e^{-4 s})`, where $`m` is the supremum over
$`\xi_0 \in \mathbb{C}` of the volume of the set of $`\xi` with $`|\xi - \xi_0| \le 1` and
$`\mu \sum_i \|\xi v_i\|_x^2 \le s`. -/
theorem ofReal_concentrationProb_le_mul_iSup_volume_add (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {μ : ℝ≥0} (hμ : μ ≤ 2) (v : ι → ℂ) (s : ℝ) :
    ENNReal.ofReal (concentrationProb ν μ v) ≤ ENNReal.ofReal (2 * rexp π / π) *
      ((⨆ ξ₀, volume (closedBall ξ₀ 1 ∩ {ξ | μ * ∑ i, xNorm ν (ξ * v i) ^ 2 ≤ s})) +
        ENNReal.ofReal (π * rexp (-(4 * s)))) := by
  set S := {ξ : ℂ | μ * ∑ i, xNorm ν (ξ * v i) ^ 2 ≤ s}
  -- The integrand is at most the indicator of a measurable hull of `S` plus `exp (-4 s)`.
  set T := toMeasurable volume S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  set g : ℂ → ℝ≥0∞ := fun ξ ↦ T.indicator 1 ξ + ENNReal.ofReal (rexp (-(4 * s)))
  have hg : Measurable g := (measurable_one.indicator hT).add measurable_const
  have hle (ξ : ℂ) : ENNReal.ofReal (rexp (-(4 * μ * ∑ i, xNorm ν (ξ * v i) ^ 2))) ≤ g ξ := by
    have h0 : 0 ≤ (μ : ℝ) * ∑ i, xNorm ν (ξ * v i) ^ 2 := by positivity
    by_cases hξ : ξ ∈ S
    · refine le_add_right ?_
      rw [indicator_of_mem (subset_toMeasurable _ _ hξ), Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by linarith))
    · have hlt : s < μ * ∑ i, xNorm ν (ξ * v i) ^ 2 := not_le.1 hξ
      exact le_add_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))
  have hM (ξ₀ : ℂ) : ∫⁻ ξ in closedBall ξ₀ 1, g ξ ≤
      (⨆ ξ₀, volume (closedBall ξ₀ 1 ∩ S)) + ENNReal.ofReal (π * rexp (-(4 * s))) := by
    have hind : ∫⁻ ξ in closedBall ξ₀ 1, T.indicator 1 ξ = volume (closedBall ξ₀ 1 ∩ S) := by
      rw [lintegral_indicator_one hT, Measure.restrict_apply hT,
        Measure.measure_toMeasurable_inter_of_sfinite measurableSet_closedBall, inter_comm]
    have hconst : ∫⁻ _ in closedBall ξ₀ 1, ENNReal.ofReal (rexp (-(4 * s))) =
        ENNReal.ofReal (π * rexp (-(4 * s))) := by
      rw [setLIntegral_const, Complex.volume_closedBall_one, ENNReal.ofReal_mul Real.pi_pos.le,
        mul_comm]
    rw [lintegral_add_right _ measurable_const, hind, hconst]
    exact add_le_add_left (le_iSup (fun ξ₀ ↦ volume (closedBall ξ₀ 1 ∩ S)) ξ₀) _
  calc ENNReal.ofReal (concentrationProb ν μ v)
      ≤ ∫⁻ ξ, ENNReal.ofReal (rexp (-(4 * μ * ∑ i, xNorm ν (ξ * v i) ^ 2))) *
          ENNReal.ofReal (rexp (-π * ‖ξ‖ ^ 2)) :=
        ofReal_concentrationProb_le_lintegral_exp_xNorm ν hμ v
    _ ≤ ∫⁻ ξ, g ξ * ENNReal.ofReal (rexp (-π * ‖ξ‖ ^ 2)) :=
        lintegral_mono fun ξ ↦ by gcongr; exact hle ξ
    _ ≤ _ := Complex.lintegral_mul_ofReal_exp_neg_pi_mul_sq_norm_le hg hM

/-- *Level sets for repeated weights.* If the weight $`v_i` is repeated once for every element of a
finite type $`\eta i`, then for $`\mu \le 2` and every level {lean}`s`, $`P_{\mu}` of
{lean}`(v ∘ Sigma.fst : (i : ι) × η i → ℂ)` is at most $`(2 e^{\pi} / \pi) (m + \pi e^{-4 s})`,
where $`m` is the supremum over $`\xi_0 \in \mathbb{C}` of the volume of the set of $`\xi` with
$`|\xi - \xi_0| \le 1` and $`\mu \, \#(\eta(i)) \, \|\xi v_i\|_x^2 \le s` for every $`i`. When
$`\mu > 0`, $`\#(\eta(i)) = L_i^2` with $`L_i > 0` and $`s = t^2` with $`t \ge 0`, this is the set
of $`\xi` with $`\|\xi v_i\|_x \le t / (\sqrt{\mu} L_i)` for every $`i`.
-/
theorem ofReal_concentrationProb_comp_sigmaFst_le_mul_iSup_volume_add (ν : Measure ℂ)
    [IsProbabilityMeasure ν] {μ : ℝ≥0} (hμ : μ ≤ 2) {η : ι → Type*} [∀ i, Fintype (η i)]
    (v : ι → ℂ) (s : ℝ) :
    ENNReal.ofReal (concentrationProb ν μ (v ∘ Sigma.fst : (i : ι) × η i → ℂ)) ≤
      ENNReal.ofReal (2 * rexp π / π) * ((⨆ ξ₀, volume (closedBall ξ₀ 1 ∩
        {ξ | ∀ i, μ * Fintype.card (η i) * xNorm ν (ξ * v i) ^ 2 ≤ s})) +
          ENNReal.ofReal (π * rexp (-(4 * s)))) := by
  refine (ofReal_concentrationProb_le_mul_iSup_volume_add ν hμ _ s).trans ?_
  gcongr with ξ₀ ξ
  intro hξ i
  simp only [Function.comp_apply, Fintype.sum_sigma, sum_const, card_univ, nsmul_eq_mul] at hξ
  calc (μ : ℝ) * Fintype.card (η i) * xNorm ν (ξ * v i) ^ 2
      = μ * (Fintype.card (η i) * xNorm ν (ξ * v i) ^ 2) := mul_assoc _ _ _
    _ ≤ μ * ∑ j, Fintype.card (η j) * xNorm ν (ξ * v j) ^ 2 :=
        mul_le_mul_of_nonneg_left (single_le_sum (f := fun j ↦ (Fintype.card (η j) : ℝ) *
          xNorm ν (ξ * v j) ^ 2) (fun j _ ↦ by positivity) (mem_univ i)) μ.coe_nonneg
    _ ≤ s := hξ

end TauCeti.Probability
