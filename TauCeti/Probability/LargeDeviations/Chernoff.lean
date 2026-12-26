/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.LegendreRate
import scripts.DocRoles

set_option doc.verso true

/-!
# Chernoff's bound for sample means

For a probability law $`\nu` on a real inner product space, let $`M_n` be the mean of $`n + 1`
independent observations, with law $`\operatorname{sampleMeanLaw}(\nu, n)`. For an arbitrary,
possibly nonmeasurable, set $`s`, the value $`\operatorname{sampleMeanLaw}(\nu, n)(s)` is the outer
probability that $`M_n \in s`. The exponential Markov inequality
{forward}`MeasureTheory.Measure.sampleMeanLaw_mul_le_of_forall_le_inner` gives Chernoff's bound at a
fixed slope, {forward}`MeasureTheory.Measure.log_sampleMeanLaw_le_of_logMGF_le`: if
$`\operatorname{logMGF}_\nu(t) \le r` and every point $`y` of $`s` has
$`a \le \langle t, y \rangle`, then
$`\log(\operatorname{sampleMeanLaw}(\nu, n)(s)) \le (n + 1)(r - a)`. On the real line, a slope
$`t \ge 0` and $`a = t x` bound the upper tail $`[x, \infty)`, and a slope $`t \le 0` the lower tail
$`(-\infty, x]`. Optimizing over $`t`, with Jensen's inequality for negative slopes, gives
Chernoff's bound {forward}`MeasureTheory.Measure.log_sampleMeanLaw_Ici_le`: for an integrable $`\nu`
on $`\mathbb{R}`, $`x` above the mean and every $`n`,
$`(n+1)^{-1} \log P(M_n \ge x) \le -\operatorname{legendreRate}(\operatorname{logMGF}(\nu), x)`.

The Chernoff argument follows the source's lemma bounding the logarithmic probability rate of the
upper tail in lean-CKMA ({url}`https://github.com/bjbraams/lean-CKMA`), file
[CKMA/Probability/LargeDeviations/Cramer.lean](https://github.com/bjbraams/lean-CKMA/blob/main/CKMA/Probability/LargeDeviations/Cramer.lean),
adapted here with AI assistance (Claude) to laws. See also Dembo–Zeitouni, _Large Deviations
Techniques and Applications_, second edition, (2.2.11)–(2.2.12).
-/

public section

noncomputable section

open MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory.Measure

section InnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E]

/-- *The exponential Markov inequality for sample means.* If every point $`y` of a set {lean}`s`,
not necessarily measurable, satisfies $`a \le \langle t, y \rangle`, then the outer probability
{lean}`ν.sampleMeanLaw n s` that the mean of $`n + 1` observations from {lean}`ν` lies in {lean}`s`,
times $`\exp((n + 1)(a))`, is at most the $`(n + 1)`-st power of the exponential moment
{lean}`∫⁻ y, ENNReal.ofReal (Real.exp ⟪t, y⟫) ∂ν`, which takes values in $`\mathbb{R}\ge0\infty` and
may be infinite. -/
theorem sampleMeanLaw_mul_le_of_forall_le_inner (ν : Measure E) [IsProbabilityMeasure ν]
    {t : E} {a : ℝ} {s : Set E} (hs : ∀ y ∈ s, a ≤ ⟪t, y⟫) (n : ℕ) :
    ν.sampleMeanLaw n s * ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * a)) ≤
      (∫⁻ y, ENNReal.ofReal (Real.exp ⟪t, y⟫) ∂ν) ^ (n + 1) := by
  set ε := ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * a))
  have hsub : s ⊆ {y : E | ε ≤
      ENNReal.ofReal (Real.exp ⟪((n + 1 : ℕ) : ℝ) • t, y⟫)} := by
    intro y hy
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hs y hy) (by positivity)
  calc ν.sampleMeanLaw n s * ε
      ≤ ε * ν.sampleMeanLaw n {y | ε ≤
          ENNReal.ofReal (Real.exp ⟪((n + 1 : ℕ) : ℝ) • t, y⟫)} := by
        rw [mul_comm]
        gcongr
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp ⟪((n + 1 : ℕ) : ℝ) • t, y⟫) ∂ν.sampleMeanLaw n :=
        mul_meas_ge_le_lintegral₀ (by fun_prop) ε
    _ = (∫⁻ y, ENNReal.ofReal (Real.exp ⟪t, y⟫) ∂ν) ^ (n + 1) :=
        lintegral_exp_inner_sampleMeanLaw_smul ν n t

/-- *Chernoff's bound at a fixed slope.* If every point $`y` of a set {lean}`s`, not necessarily
measurable, satisfies $`a \le \langle t, y \rangle`, and {lean}`ν.logMGF t ≤ r`, then the outer
probability {lean}`ν.sampleMeanLaw n s` that the mean $`M_n` of $`n + 1` independent observations
from {lean}`ν` lies in {lean}`s` satisfies
$`\log(\operatorname{sampleMeanLaw}(\nu, n)(s)) \le (n + 1)(r - a)`. -/
theorem log_sampleMeanLaw_le_of_logMGF_le (ν : Measure E) [IsProbabilityMeasure ν]
    {t : E} {r a : ℝ} (hr : ν.logMGF t ≤ r) {s : Set E} (hs : ∀ y ∈ s, a ≤ ⟪t, y⟫) (n : ℕ) :
    ENNReal.log (ν.sampleMeanLaw n s) ≤ ((((n + 1 : ℕ) : ℝ) * (r - a) : ℝ) : EReal) := by
  -- The exponential Markov inequality: `P(M_n ∈ s) ≤ exp ((n + 1) r - (n + 1) a)`.
  have hP : ν.sampleMeanLaw n s ≤
      ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * r - ((n + 1 : ℕ) : ℝ) * a)) := by
    rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _),
      ENNReal.le_div_iff_mul_le (by simp [Real.exp_pos]) (by simp)]
    refine (sampleMeanLaw_mul_le_of_forall_le_inner ν hs n).trans ?_
    calc (∫⁻ y, ENNReal.ofReal (Real.exp ⟪t, y⟫) ∂ν) ^ (n + 1)
        ≤ ENNReal.ofReal (Real.exp r) ^ (n + 1) := by gcongr; exact (logMGF_le_coe_iff t r).1 hr
      _ = ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * r)) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  refine (ENNReal.log_monotone hP).trans_eq ?_
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, mul_sub]

end InnerProductSpace

/-- *Chernoff's bound.* For an integrable probability law {lean}`ν` on $`\mathbb{R}` and {lean}`x`
at least its mean, the mean $`M_n` of $`n + 1` independent observations satisfies
$`(n + 1)^{-1} \log P(M_n \ge x) \le -\operatorname{legendreRate}(\operatorname{logMGF}(\nu), x)`
for every {lean}`n`. -/
theorem log_sampleMeanLaw_Ici_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    {x : ℝ} (hx : ∫ y, y ∂ν ≤ x) (n : ℕ) :
    ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanLaw ν n (Ici x)) ≤
      -(legendreRate (logMGF ν) x : EReal) := by
  have hP1 : sampleMeanLaw ν n (Ici x) ≤ 1 := prob_le_one
  -- The left side is `≤ 0`, since `P(M_n ≥ x) ≤ 1`.
  have hL : ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanLaw ν n (Ici x)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (by positivity))
      (by simpa using ENNReal.log_monotone hP1)
  rw [EReal.le_neg]
  refine coe_legendreRate_le_iff.2 ⟨EReal.le_neg.2 (by rwa [neg_zero]), fun t ↦ ?_⟩
  rw [EReal.le_neg, RCLike.inner_apply, conj_trivial]
  rcases lt_or_ge t 0 with ht | ht
  · -- Negative slopes: the left side is `≤ 0`, and `t x ≤ t m ≤ logMGF ν t` by Jensen.
    refine hL.trans (EReal.le_neg.2 ?_)
    rw [neg_zero, EReal.sub_nonpos]
    refine le_trans (EReal.coe_le_coe_iff.2
      (mul_le_mul_of_nonpos_right hx ht.le : x * t ≤ (∫ y, y ∂ν) * t)) ?_
    simpa [RCLike.inner_apply] using inner_integral_le_logMGF hν t
  · -- Nonnegative slopes: the exponential Markov inequality.
    rcases eq_top_or_lt_top (ν.logMGF t) with htop | hlt
    · rw [htop, EReal.sub_top, EReal.neg_bot]
      exact le_top
    set r := (ν.logMGF t).toReal
    have hr : ν.logMGF t = r := (EReal.coe_toReal hlt.ne (logMGF_ne_bot t)).symm
    rw [hr, ← EReal.coe_sub, ← EReal.coe_neg, neg_sub]
    calc ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanLaw ν n (Ici x))
        ≤ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ((((n + 1 : ℕ) : ℝ) * (r - t * x) : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left (log_sampleMeanLaw_le_of_logMGF_le ν hr.le (a := t * x)
            (fun y hy ↦ by rw [Real.inner_apply]; exact mul_le_mul_of_nonneg_left hy ht) n)
            (EReal.coe_nonneg.2 (by positivity))
      _ = ((r - x * t : ℝ) : EReal) := by
          rw [← EReal.coe_mul, inv_mul_cancel_left₀ (by positivity), mul_comm x t]

end MeasureTheory.Measure
