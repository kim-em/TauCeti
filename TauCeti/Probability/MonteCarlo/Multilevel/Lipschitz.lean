/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.MonteCarlo.Multilevel.Budget

import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Lipschitz
import scripts.DocRoles

set_option doc.verso true

/-!
# Lipschitz functionals of strong approximations

Let the level outputs $`\operatorname{Sl}(l)` approximate a random variable $`S` in mean square,
$`E \|S - \operatorname{Sl}(l)\|^2 \le c\, h(l)`, and let $`\varphi` be a $`K`-Lipschitz functional.
Then the bias of $`\varphi(\operatorname{Sl}(l))` and the second moments of the differences
$`\varphi(\operatorname{Sl}(l)) - \varphi(\operatorname{Sl}(k))` are controlled by the mean square
errors, which is how a strong order of convergence of a discretization gives the bias and variance
rates of the multilevel Monte Carlo complexity theorem. With $`h l = 2^{-l}` the rates are
$`\alpha = 1/2` and $`\beta = 1`.

## Main results

* {forward}`TauCeti.lipschitz_level_bias_and_variance`: the bias is at most $`K \sqrt{c h l}`, and
  $`E (\varphi(\operatorname{Sl}(l)) - \varphi(\operatorname{Sl}(k)))^2 \le K^2 (\sqrt{c\, h(l)} + \sqrt{c\, h(k)})^2`.
* {forward}`LipschitzWith.integral_succ_sub_sq_le`: for $`h l = 2^{-l}`, the second moment of the
  level correction is at most $`K^2 (\sqrt{c})^2 (1 + \sqrt{2})^2 2^{-(l + 1)}`.
* {forward}`TauCeti.exists_multilevel_sampleBudget_of_meanSquare_halving`: with level costs at most
  $`c_3 2^l`, mean square error $`\varepsilon^2` at cost
  $`O(\varepsilon^{-2} (\log \varepsilon)^2)`.

## References

* M. B. Giles, _Multilevel Monte Carlo methods_, Acta Numerica 24 (2015), 259–328, Section 5.1,
  p. 287.
* G. J. Lord, C. E. Powell and T. Shardlow, _An Introduction to Computational Stochastic PDEs_,
  Cambridge University Press, 2014, Lemma 8.46 and (8.93), p. 355, and Lemma 8.47, p. 356.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TauCeti

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E]

/-- *Bias and coupled second moments of a Lipschitz functional.* If {lean}`φ` is {lean}`K`-Lipschitz
and the level outputs $`\operatorname{Sl}(l)` approximate {lean}`S` with
$`E \|S - \operatorname{Sl}(l)\|^2 \le c\, h(l)`, then the bias of $`\varphi(\operatorname{Sl}(l))`
is at most $`K \sqrt{c h l}`, and
$`E (\varphi(\operatorname{Sl}(l)) - \varphi(\operatorname{Sl}(k)))^2 \le K^2 (\sqrt{c\, h(l)} + \sqrt{c\, h(k)})^2`,
provided $`\|\varphi(S) - \varphi(\operatorname{Sl}(l))\|_{e}` is almost everywhere measurable at
each level. The levels are indexed by an arbitrary type. -/
theorem lipschitz_level_bias_and_variance {ι : Type*}
    (P : Measure Ω) [IsProbabilityMeasure P] (φ : E → ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (S : Ω → E) (Sl : ι → Ω → E)
    (hSl : ∀ l, AEMeasurable (fun ω ↦ ‖φ (S ω) - φ (Sl l ω)‖ₑ) P) (h : ι → ℝ) (c : ℝ)
    (herr : ∀ l, ∫⁻ ω, ‖S ω - Sl l ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (c * h l)) :
    (∀ l, |∫ ω, (φ (Sl l ω) - φ (S ω)) ∂P| ≤ K * √(c * h l)) ∧
      ∀ l k, ∫ ω, (φ (Sl l ω) - φ (Sl k ω)) ^ 2 ∂P ≤
        (K : ℝ) ^ 2 * (√(c * h l) + √(c * h k)) ^ 2 :=
  ⟨fun l ↦ hφ.abs_integral_sub_le (herr l), fun l k ↦
    hφ.integral_sub_sq_le (hSl k) (herr l) (herr k)⟩

/-- The second moment of a level correction at mean square strong order one-half: if
$`E \|S - \operatorname{Sl}(j)\|^2 \le c\, 2^{-j}` at $`j = l` and $`j = l + 1`, then
$`E (\varphi(\operatorname{Sl}(l + 1)) - \varphi(\operatorname{Sl}(l)))^2 \le K^2 (\sqrt{c})^2 (1 + \sqrt{2})^2 2^{-(l + 1)}`
for a {lean}`K`-Lipschitz functional {lean}`φ`, provided
$`\|\varphi(S) - \varphi(\operatorname{Sl}(l))\|_{e}` is almost everywhere measurable. The constant
is written with $`(\sqrt{c})^2`, which is {lean}`max c 0`. -/
theorem _root_.LipschitzWith.integral_succ_sub_sq_le {P : Measure Ω} {φ : E → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) {S : Ω → E} {Sl : ℕ → Ω → E} {l : ℕ}
    (hl : AEMeasurable (fun ω ↦ ‖φ (S ω) - φ (Sl l ω)‖ₑ) P) {c : ℝ}
    (herr : ∫⁻ ω, ‖S ω - Sl l ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (c * (2 : ℝ) ^ (-(l : ℝ))))
    (herr_succ : ∫⁻ ω, ‖S ω - Sl (l + 1) ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (c * (2 : ℝ) ^ (-((l + 1 : ℕ) : ℝ)))) :
    ∫ ω, (φ (Sl (l + 1) ω) - φ (Sl l ω)) ^ 2 ∂P ≤
      (K : ℝ) ^ 2 * √c ^ 2 * (1 + √2) ^ 2 * (2 : ℝ) ^ (-1 * ((l + 1 : ℕ) : ℝ)) := by
  have h := hφ.integral_sub_sq_le hl herr_succ herr
  simp only [Real.sqrt_mul_rpow _ zero_le_two] at h
  refine h.trans_eq ?_
  set t := (2 : ℝ) ^ (-((l + 1 : ℕ) : ℝ) / 2) with ht
  have h1 : (2 : ℝ) ^ (-(l : ℝ) / 2) = √2 * t := by
    rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  have h2 : (2 : ℝ) ^ (-1 * ((l + 1 : ℕ) : ℝ)) = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 1
    push_cast
    ring
  rw [h1, h2]
  ring

/-- *Multilevel complexity at mean square strong order one-half.* If
$`E \|S - \operatorname{Sl}(l)\|^2 \le c\, 2^{-l}` and the level costs are at most $`c_3 2^l`, then
for a {lean}`K`-Lipschitz functional {lean}`φ` there is $`c_4 > 0` such that for every
$`0 < \varepsilon < \exp (-1)` some level $`L` and sample sizes $`N l \ge 1` at the levels
$`l \le L` give a mean square error less than $`\varepsilon^2` (squared bias of
$`\varphi(\operatorname{Sl}(L))` plus the sum of the variances $`V(l) / N(l)` of the level
corrections) at a cost at most $`c_4 \varepsilon^{-2} (\log \varepsilon)^2`. No measurability of
{lean}`S` or {lean}`Sl` is assumed. -/
theorem exists_multilevel_sampleBudget_of_meanSquare_halving
    (P : Measure Ω) [IsProbabilityMeasure P] (φ : E → ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (S : Ω → E) (Sl : ℕ → Ω → E)
    (c c₃ : ℝ) (herr : ∀ l : ℕ, ∫⁻ ω, ‖S ω - Sl l ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (c * (2 : ℝ) ^ (-(l : ℝ))))
    (C : ℕ → ℝ) (hC : ∀ l : ℕ, C l ≤ c₃ * (2 : ℝ) ^ (l : ℝ)) :
    let V : ℕ → ℝ := fun l =>
      Var[fun ω => φ (Sl l ω) - (if l = 0 then 0 else φ (Sl (l - 1) ω)); P]
    ∃ c₄ > 0, ∀ ε : ℝ, 0 < ε → ε < Real.exp (-1) →
      ∃ (L : ℕ) (N : ℕ → ℕ), (∀ l ≤ L, 1 ≤ N l) ∧
        (∫ ω, (φ (Sl L ω) - φ (S ω)) ∂P) ^ 2 + ∑ l ∈ Finset.range (L + 1), V l / N l < ε ^ 2 ∧
        ∑ l ∈ Finset.range (L + 1), (N l : ℝ) * C l ≤ c₄ * (ε ^ (-2 : ℝ) * Real.log ε ^ 2) := by
  intro V
  by_cases hG : ∀ l, AEStronglyMeasurable (fun ω ↦ φ (S ω) - φ (Sl l ω)) P
  · have hbias (l : ℕ) : |∫ ω, (φ (Sl l ω) - φ (S ω)) ∂P| ≤
        K * √c * (2 : ℝ) ^ (-(1 / 2 : ℝ) * l) := by
      have h := hφ.abs_integral_sub_le (herr l)
      rw [Real.sqrt_mul_rpow _ zero_le_two, ← mul_assoc] at h
      -- The exponent `-l / 2` is the form `-α l` with `α = 1 / 2`.
      exact h.trans_eq (by ring_nf)
    have hV (l : ℕ) : V l ≤
        max ((K : ℝ) ^ 2 * √c ^ 2 * (1 + √2) ^ 2) (V 0) * (2 : ℝ) ^ (-1 * (l : ℝ)) := by
      rcases l with _ | l
      · simp
      · have hm : AEStronglyMeasurable (fun ω ↦ φ (Sl (l + 1) ω) - φ (Sl l ω)) P :=
          ((hG l).sub (hG (l + 1))).congr (ae_of_all _ fun ω ↦ sub_sub_sub_cancel_left _ _ _)
        have hvar : V (l + 1) ≤ ∫ ω, (φ (Sl (l + 1) ω) - φ (Sl l ω)) ^ 2 ∂P := by
          simpa only [V, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Pi.pow_apply] using
            variance_le_expectation_sq hm
        exact (hvar.trans (hφ.integral_succ_sub_sq_le (hG l).eNorm
          (herr l) (herr (l + 1)))).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    obtain ⟨c₄, hc₄, h⟩ := exists_multilevel_sampleBudget
      (fun l ↦ ∫ ω, (φ (Sl l ω) - φ (S ω)) ∂P) V C (α := 1 / 2) (β := 1) (γ := 1)
      one_pos one_pos (by norm_num) hbias hV (fun l ↦ by simpa only [one_mul] using hC l)
    exact ⟨c₄, hc₄, fun ε hε hεe ↦ by simpa only [lt_irrefl, ↓reduceIte] using h ε hε hεe⟩
  · rw [not_forall] at hG
    obtain ⟨L, hL⟩ := hG
    have h0 : ∫ ω, (φ (Sl L ω) - φ (S ω)) ∂P = 0 :=
      integral_non_aestronglyMeasurable fun h ↦
        hL (h.neg.congr (ae_of_all _ fun ω ↦ neg_sub _ _))
    obtain ⟨c₄, hc₄, h⟩ := exists_multilevel_sampleBudget_of_bias_eq_zero
      (fun l ↦ ∫ ω, (φ (Sl l ω) - φ (S ω)) ∂P) V C h0
    refine ⟨c₄, hc₄, fun ε hε hεe ↦ ?_⟩
    obtain ⟨N, hN, hmse, hcost⟩ :=
      h ε hε (hεe.le.trans (Real.exp_le_one_iff.mpr (by norm_num)))
    refine ⟨L, N, hN, hmse, hcost.trans (mul_le_mul_of_nonneg_left ?_ hc₄.le)⟩
    have hlog : Real.log ε < -1 := (Real.log_lt_iff_lt_exp hε).mpr hεe
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)

end TauCeti
