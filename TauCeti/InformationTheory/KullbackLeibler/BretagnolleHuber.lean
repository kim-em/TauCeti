/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.Hellinger.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.RNDeriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.InformationTheory.Hellinger.TotalVariation
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bretagnolle–Huber inequality

For probability measures $`P` and $`Q` with $`\operatorname{klDiv}(P, Q)` finite, the
*Bretagnolle–Huber inequality* bounds the overlap of the two laws from below by their
Kullback–Leibler divergence:

```leanTerm
∀ {Ω : Type*} [MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
    InformationTheory.klDiv P Q ≠ ⊤ →
  Real.exp (-(InformationTheory.klDiv P Q).toReal) / 2 ≤ 1 - MeasureTheory.tvDist P Q / 2
```

Mathlib's {name}`MeasureTheory.tvDist` is the signed-measure norm, twice the statistical distance
$`\sup_A |P A - Q A|`, so the right side is the overlap $`\int \min(dP/d\mu, dQ/d\mu)\, d\mu`.
Unlike Pinsker's inequality, the bound stays informative when the divergence is large, which is what
lower bounds for testing and for bandit regret need: for every event $`A`, the error probabilities
$`P A` and $`Q A^c` of the test that decides for $`Q` on $`A` and for $`P` on $`A^c` cannot both be
small, $`\exp(-\operatorname{klDiv}(P, Q)) / 2 \le P A + Q A^c`.

The proof passes through the Hellinger affinity $`\rho = \operatorname{hellingerAffinity}(P, Q)`.
Jensen's inequality for the exponential under $`P` gives
{forward_lean (ns := TauCeti)}`Real.exp (-(InformationTheory.klDiv P Q).toReal / 2) ≤ ρ`, and Le
Cam's inequality {name}`TauCeti.sq_hellingerAffinity_le_two_sub_tvDist` gives
$`\rho^2 \le 2 - \operatorname{tvDist}(P, Q)`.

## Main results

* {forward}`TauCeti.exp_neg_toReal_klDiv_div_two_le_hellingerAffinity`:
  {forward_lean (ns := TauCeti)}`Real.exp (-(InformationTheory.klDiv P Q).toReal / 2) ≤ ρ` when
  $`\operatorname{klDiv}(P, Q) \ne \infty`;
* {forward}`TauCeti.ofReal_sqHellinger_le_klDiv`: its consequence that the squared Hellinger
  distance $`\operatorname{sqHellinger}(P, Q) = 2 (1 - \rho)` is at most
  $`\operatorname{klDiv}(P, Q)`;
* {forward}`TauCeti.half_exp_neg_klDiv_le`: the Bretagnolle–Huber inequality;
* {forward}`TauCeti.half_exp_neg_klDiv_le_measureReal_add_measureReal_compl`: its form for the two
  error probabilities of a test.
* {forward}`TauCeti.max_exp_neg_div_two_one_sub_sqrt_le_one_sub_tvDist_div_two`: together with
  Pinsker's inequality, $`\operatorname{klDiv}(P, Q) \le a` with $`0 \le a` gives
  $`\max(\exp(-a) / 2, 1 - \sqrt{a / 2}) \le 1 - \operatorname{tvDist}(P, Q) / 2`.

## References

* J. Bretagnolle and C. Huber, _Estimation des densités : risque minimax_, Z. Wahrsch. Verw.
  Gebiete *47* (1979), 119–137.
* A. B. Tsybakov, _Introduction to Nonparametric Estimation_, Springer, 2009, Lemma 2.4, p. 87,
  and Lemma 2.6, p. 89.
* T. Lattimore and Cs. Szepesvári, _Bandit Algorithms_, Cambridge University Press, 2020,
  Theorem 14.2.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {P Q : Measure α}

section Probability

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- For probability measures with finite Kullback–Leibler divergence, the Hellinger affinity is
at least {lean}`exp (-(klDiv P Q).toReal / 2)`. -/
theorem exp_neg_toReal_klDiv_div_two_le_hellingerAffinity (h : klDiv P Q ≠ ∞) :
    exp (-(klDiv P Q).toReal / 2) ≤ hellingerAffinity P Q := by
  obtain ⟨hPQ, hllr⟩ := klDiv_ne_top_iff.1 h
  set r : α → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  -- With `Q` as the dominating measure, the affinity is `∫ √r dQ`, for `r = dP/dQ`.
  have hA : hellingerAffinity P Q = ∫ x, √(r x) ∂Q := by
    rw [hellingerAffinity_eq_integral hPQ .rfl]
    refine integral_congr_ae ?_
    filter_upwards [Q.rnDeriv_self] with x hx
    simp [hx, r]
  -- Changing the measure to `P`, it is the `P`-mean of `exp (-llr P Q / 2)`.
  have hchange : (fun x ↦ r x • exp (-llr P Q x / 2)) = fun x ↦ √(r x) := by
    ext x
    rw [smul_eq_mul, llr_def]
    exact mul_exp_neg_log_div_two ENNReal.toReal_nonneg
  have hint : Integrable (fun x ↦ exp (-llr P Q x / 2)) P := by
    rw [← integrable_rnDeriv_smul_iff hPQ, hchange]
    exact (Measure.memLp_two_sqrt_toReal_rnDeriv P Q).integrable one_le_two
  rw [hA, ← hchange, integral_rnDeriv_smul hPQ, toReal_klDiv_of_measure_eq hPQ (by simp)]
  simp_rw [neg_div, ← integral_div, ← integral_neg]
  -- Jensen's inequality for the convex function `exp`.
  exact convexOn_exp.map_integral_le continuousOn_exp isClosed_univ (ae_of_all _ fun _ ↦ trivial)
    (hllr.div_const 2).neg (by simpa [Function.comp_def, neg_div] using hint)

/-- *Hellinger and Kullback–Leibler.* For probability measures {lean}`P` and {lean}`Q`, the squared
Hellinger distance is at most the Kullback–Leibler divergence. -/
theorem ofReal_sqHellinger_le_klDiv :
    ENNReal.ofReal (sqHellinger P Q) ≤ klDiv P Q := by
  by_cases h : klDiv P Q = ∞
  · simp [h]
  -- `exp (-k / 2) ≤ ρ` and `1 - k / 2 ≤ exp (-k / 2)` give `2 (1 - ρ) ≤ k`.
  have hρ := exp_neg_toReal_klDiv_div_two_le_hellingerAffinity h
  rw [← ENNReal.ofReal_toReal h, sqHellinger_def]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [add_one_le_exp (-(klDiv P Q).toReal / 2)]

/-- *The Bretagnolle–Huber inequality.* For probability measures with finite Kullback–Leibler
divergence, {lean}`exp (-(klDiv P Q).toReal) / 2 ≤ 1 - tvDist P Q / 2`. By
{name}`MeasureTheory.integral_min_rnDeriv_eq_one_sub_tvDist_div_two`, the right side is the overlap
$`\int \min(dP/d\mu, dQ/d\mu)\, d\mu` of the densities. -/
theorem half_exp_neg_klDiv_le (h : klDiv P Q ≠ ∞) :
    exp (-(klDiv P Q).toReal) / 2 ≤ 1 - tvDist P Q / 2 := by
  have hρ := exp_neg_toReal_klDiv_div_two_le_hellingerAffinity h
  have hsq : exp (-(klDiv P Q).toReal) ≤ hellingerAffinity P Q ^ 2 := by
    calc exp (-(klDiv P Q).toReal) = exp (-(klDiv P Q).toReal / 2) ^ 2 := by
          rw [sq, ← exp_add]
          ring_nf
      _ ≤ hellingerAffinity P Q ^ 2 := pow_le_pow_left₀ (exp_pos _).le hρ 2
  linarith [sq_hellingerAffinity_le_two_sub_tvDist (P := P) (Q := Q)]

/-- *The Bretagnolle–Huber inequality for a test.* For probability measures with finite
Kullback–Leibler divergence and any set {lean}`s`, the two error probabilities {lean}`P s` and
{lean}`Q sᶜ` of the test that decides for {lean}`Q` on {lean}`s` and for {lean}`P` on $`s^c` satisfy
{lean}`exp (-(klDiv P Q).toReal) / 2 ≤ P.real s + Q.real sᶜ`. -/
theorem half_exp_neg_klDiv_le_measureReal_add_measureReal_compl (h : klDiv P Q ≠ ∞)
    (s : Set α) : exp (-(klDiv P Q).toReal) / 2 ≤ P.real s + Q.real sᶜ := by
  have hQ : 1 ≤ Q.real s + Q.real sᶜ := by
    simpa [measureReal_def, ENNReal.toReal_add] using
      ENNReal.toReal_mono (by simp) (measure_univ_le_add_compl (μ := Q) s)
  have hs := abs_measureReal_sub_le_tvDist_div_two (μ := P) (ν := Q) (by simp) s
  linarith [half_exp_neg_klDiv_le h, neg_abs_le (P.real s - Q.real s)]

/-- *The overlap bounded by a divergence bound.* For probability measures with
{forward_lean}`klDiv P Q ≤ a` and $`0 \le a`, the Bretagnolle–Huber and Pinsker inequalities give
{lean}`max (exp (-a) / 2) (1 - √(a / 2)) ≤ 1 - tvDist P Q / 2`. -/
theorem max_exp_neg_div_two_one_sub_sqrt_le_one_sub_tvDist_div_two {a : ℝ} (ha : 0 ≤ a)
    (h : klDiv P Q ≤ ENNReal.ofReal a) :
    max (exp (-a) / 2) (1 - √(a / 2)) ≤ 1 - tvDist P Q / 2 := by
  refine max_le ?_ (by linarith [tvDist_div_two_le_sqrt_of_klDiv_le h])
  have hne : klDiv P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine le_trans ?_ (half_exp_neg_klDiv_le hne)
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal ha h

end Probability

end TauCeti
