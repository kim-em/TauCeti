/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hellinger integral of order $`\alpha`

For measures $`P` and $`Q` on a measurable space and a real number $`\alpha`, the *Hellinger
integral of order $`\alpha`* is $`\int^{-} p^{\alpha} q^{1-\alpha} \, d\nu`, where $`p` and $`q` are
the densities of $`P` and $`Q` with respect to $`\nu = P + Q` and the powers are taken in
$`\mathbb{R}\ge0\infty`. The conventions of $`\mathbb{R}\ge0\infty` ($`0^y = \infty` for $`y < 0`
and $`0 \cdot \infty = 0`) make the integrand $`\infty` where $`q = 0 < p` and $`\alpha > 1`, and
$`0` where $`p = q = 0`, as in van Erven and Harremoës.

The Hellinger integral is the quantity behind the Rényi divergence $`\log H / (\alpha - 1)` of order
$`\alpha`. Only the orders $`0 < \alpha`, $`\alpha \ne 1` are of interest there; each statement
below states the hypotheses on $`\alpha` it uses. At order $`1/2` it is the Hellinger affinity
{name (scope := "TauCeti.InformationTheory.Hellinger.Basic")}`TauCeti.hellingerAffinity`
({name (scope := "TauCeti.InformationTheory.Hellinger.Basic")}`TauCeti.hellingerIntegral_one_half`).

## Main definitions

* {forward_lean}`TauCeti.hellingerIntegral α P Q`: the Hellinger integral
  $`\int^{-} p^{\alpha} q^{1-\alpha} \, d(P + Q)`.

## Main results

* {forward}`TauCeti.hellingerIntegral_eq_lintegral`: for σ-finite $`P` and $`Q`, the Hellinger
  integral may be computed from the densities with respect to any σ-finite measure dominating both.
* {forward}`TauCeti.hellingerIntegral_eq_lintegral_of_eq_withDensity`: for σ-finite $`P` and $`Q`
  with densities $`f`, $`g` relative to a σ-finite measure $`\mu`, both almost everywhere measurable
  with respect to $`\mu`, it is $`\int^{-} f^{\alpha} g^{1-\alpha} \, d\mu`.
* {forward}`TauCeti.hellingerIntegral_eq_lintegral_rnDeriv_rpow`: if $`\alpha < 1` or $`P \ll Q`, it
  is $`\int^{-} (dP/dQ)^{\alpha} \, dQ`.
* {forward}`TauCeti.hellingerIntegral_eq_top_of_not_absolutelyContinuous`: if $`\alpha > 1` and $`P`
  is not absolutely continuous with respect to $`Q`, it is $`\infty`.
* {forward}`TauCeti.integrable_toReal_rnDeriv_rpow`,
  {forward}`TauCeti.hellingerIntegral_eq_ofReal_integral`: a finite Hellinger integral is the real
  integral $`\int (dP/dQ)^{\alpha} \, dQ` for $`0 \le \alpha`, if $`\alpha < 1` or $`P \ll Q`.
* {forward}`TauCeti.hellingerIntegral_mono_left`: for $`0 \le \alpha`, the Hellinger integral is
  monotone in the first measure.
* {forward}`TauCeti.hellingerIntegral_eq_zero_iff_of_one_le`: for $`\alpha \ge 1`, it vanishes
  exactly when $`P = 0`.
* {forward}`TauCeti.hellingerIntegral_le_one`, {forward}`TauCeti.one_le_hellingerIntegral`: for
  probability measures it lies in $`[0, 1]` when $`0 \le \alpha \le 1` and in $`[1, \infty]` when
  $`\alpha \ge 1`; {forward}`TauCeti.one_le_hellingerIntegral_of_nonpos` gives $`[1, \infty]` when
  $`\alpha \le 0`.
* {forward}`TauCeti.hellingerIntegral_eq_zero_iff`: for $`0 < \alpha < 1` it vanishes exactly for
  mutually singular measures.
* {forward}`TauCeti.hellingerIntegral_eq_one_iff`: for probability measures and $`0 < \alpha`,
  $`\alpha \ne 1`, it is $`1` exactly when the measures are equal.
* {forward}`TauCeti.hellingerIntegral_cond`: the Hellinger integral of a conditional law $`Q[|A]`
  against $`Q` is $`Q(A)^{1-\alpha}` for $`\alpha > 0`.
* {forward}`TauCeti.hellingerIntegral_one_sub`: the skew symmetry
  $`\operatorname{hellingerIntegral}(1 - \alpha, P, Q) = \operatorname{hellingerIntegral}(\alpha, Q, P)`.

## References

* T. van Erven and P. Harremoës, _Rényi divergence and Kullback–Leibler divergence_,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Definition 2, Remark 1 and the
  discussion after it, p. 4; Example 1, p. 1 (conditional laws); the proof of Theorem 8, p. 8
  (the equality case).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The Hellinger integral $`\int^{-} p^{\alpha} q^{1-\alpha} \, d\nu` of order {lean}`α` of two
measures {lean}`P` and {lean}`Q`, where $`p` and $`q` are the densities of {lean}`P` and {lean}`Q`
with respect to $`\nu = P + Q`, and the powers are taken in $`\mathbb{R}\ge0\infty`. By
{forward}`hellingerIntegral_eq_lintegral`, for σ-finite {lean}`P` and {lean}`Q` any σ-finite measure
dominating both gives the same value. -/
noncomputable def hellingerIntegral (α : ℝ) (P Q : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) ∂(P + Q)

/-- The defining formula of the Hellinger integral, with densities relative to $`P + Q`. -/
theorem hellingerIntegral_def (α : ℝ) (P Q : Measure X) :
    hellingerIntegral α P Q =
      ∫⁻ x, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) ∂(P + Q) :=
  (rfl)

/-- Skew symmetry of the Hellinger integral: exchanging the measures replaces the order {lean}`α` by
$`1 - \alpha`. -/
theorem hellingerIntegral_one_sub (α : ℝ) (P Q : Measure X) :
    hellingerIntegral (1 - α) P Q = hellingerIntegral α Q P := by
  rw [hellingerIntegral_def, hellingerIntegral_def, add_comm Q P, sub_sub_cancel]
  exact lintegral_congr fun _ ↦ mul_comm _ _

private lemma measurable_rnDeriv_rpow_mul_rpow (α : ℝ) (P Q μ : Measure X) :
    Measurable fun x ↦ P.rnDeriv μ x ^ α * Q.rnDeriv μ x ^ (1 - α) :=
  ((P.measurable_rnDeriv μ).pow_const α).mul ((Q.measurable_rnDeriv μ).pow_const (1 - α))

/-- The Hellinger integral of σ-finite {lean}`P` and {lean}`Q` does not depend on the dominating
measure: for every σ-finite {lean}`μ` with $`P \ll \mu` and $`Q \ll \mu`, it is
$`\int^{-} (dP/d\mu)^{\alpha} (dQ/d\mu)^{1-\alpha} \, d\mu`. -/
theorem hellingerIntegral_eq_lintegral {P Q μ : Measure X} [SigmaFinite P] [SigmaFinite Q]
    [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) (α : ℝ) :
    hellingerIntegral α P Q = ∫⁻ x, P.rnDeriv μ x ^ α * Q.rnDeriv μ x ^ (1 - α) ∂μ := by
  rw [hellingerIntegral_def, ← lintegral_rnDeriv_mul (hP.add_left hQ)
    (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)).aemeasurable]
  refine lintegral_congr_ae ?_
  -- With `r = d(P + Q)/dμ`, `dP/dμ = p r` and `dQ/dμ = q r`, and
  -- `(p r)^α (q r)^(1-α) = r p^α q^(1-α)` where `0 < r < ∞`; where `r = 0` both sides vanish.
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := μ) (Measure.absolutelyContinuous_self_add P Q),
    Measure.rnDeriv_mul_rnDeriv (κ := μ) (Measure.absolutelyContinuous_add_self P Q),
    (P + Q).rnDeriv_lt_top μ] with x hPx hQx hr
  rw [← hPx, ← hQx, Pi.mul_apply, Pi.mul_apply]
  set r := (P + Q).rnDeriv μ x
  by_cases hr0 : r = 0
  · rw [hr0, mul_zero, mul_zero, zero_mul, ENNReal.zero_rpow_mul_zero_rpow_one_sub]
  rw [ENNReal.mul_rpow_of_ne_zero_of_ne_top _ hr0 hr.ne,
    ENNReal.mul_rpow_of_ne_zero_of_ne_top _ hr0 hr.ne, mul_mul_mul_comm,
    ← ENNReal.rpow_add _ _ hr0 hr.ne, add_sub_cancel, ENNReal.rpow_one, mul_comm]

/-- The Hellinger integral of σ-finite measures with densities {lean}`f` and {lean}`g` relative to a
σ-finite measure {lean}`μ`, both almost everywhere measurable with respect to {lean}`μ`, is
$`\int^{-} f^{\alpha} g^{1-\alpha} \, d\mu`. The proof is the former direct proof of
{name (scope := "TauCeti.InformationTheory.Hellinger.Basic")}`TauCeti.hellingerAffinity_eq_integral_of_eq_withDensity`,
which is derived from this lemma. -/
theorem hellingerIntegral_eq_lintegral_of_eq_withDensity {P Q μ : Measure X} [SigmaFinite P]
    [SigmaFinite Q] [SigmaFinite μ] {f g : X → ℝ≥0∞} (hP : P = μ.withDensity f)
    (hQ : Q = μ.withDensity g) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (α : ℝ) :
    hellingerIntegral α P Q = ∫⁻ x, f x ^ α * g x ^ (1 - α) ∂μ := by
  subst P Q
  rw [hellingerIntegral_eq_lintegral (withDensity_absolutelyContinuous μ f)
    (withDensity_absolutelyContinuous μ g)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ μ hf, Measure.rnDeriv_withDensity₀ μ hg]
    with x hfx hgx
  rw [hfx, hgx]

/-- The Hellinger integral of a σ-finite measure with itself is its total mass, for every
order. -/
@[simp]
theorem hellingerIntegral_self (α : ℝ) (P : Measure X) [SigmaFinite P] :
    hellingerIntegral α P P = P univ := by
  rw [hellingerIntegral_eq_lintegral (μ := P) .rfl .rfl, ← lintegral_one]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_self P] with x hx
  simp [hx]

/-- The Hellinger integral of order $`1` of σ-finite {lean}`P` and {lean}`Q` is the total mass of
{lean}`P`. -/
@[simp]
theorem hellingerIntegral_one (P Q : Measure X) [SigmaFinite P] [SigmaFinite Q] :
    hellingerIntegral 1 P Q = P univ := by
  simp only [hellingerIntegral_def, ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, mul_one]
  exact Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_self_add P Q)

/-- The Hellinger integral of order $`0` of σ-finite {lean}`P` and {lean}`Q` is the total mass of
{lean}`Q`. -/
@[simp]
theorem hellingerIntegral_zero (P Q : Measure X) [SigmaFinite P] [SigmaFinite Q] :
    hellingerIntegral 0 P Q = Q univ := by
  rw [← sub_self 1, hellingerIntegral_one_sub, hellingerIntegral_one]

/-- If $`\alpha < 1`, or if $`P \ll Q`, the Hellinger integral is
$`\int^{-} (dP/dQ)^{\alpha} \, dQ`. For $`\alpha > 1` and {lean}`P` not absolutely continuous with
respect to {lean}`Q`, the Hellinger integral is $`\infty`
({forward}`hellingerIntegral_eq_top_of_not_absolutelyContinuous`), while this integral may be
finite. -/
theorem hellingerIntegral_eq_lintegral_rnDeriv_rpow {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] {α : ℝ} (h : α < 1 ∨ P ≪ Q) :
    hellingerIntegral α P Q = ∫⁻ x, P.rnDeriv Q x ^ α ∂Q := by
  have hP := Measure.absolutelyContinuous_self_add P Q
  have hQ := Measure.absolutelyContinuous_add_self P Q
  -- Where `dQ/d(P + Q)` vanishes, so does the integrand of the Hellinger integral.
  have h0 : ∀ᵐ x ∂(P + Q), Q.rnDeriv (P + Q) x = 0 →
      P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) = 0 := by
    rcases h with hα | hPQ
    · exact ae_of_all _ fun x hq ↦ by rw [hq, ENNReal.zero_rpow_of_pos (sub_pos.mpr hα), mul_zero]
    · filter_upwards [Measure.ae_rnDeriv_eq_zero_imp (κ := P + Q) hPQ] with x hx hq
      rw [hx hq, hq, ENNReal.zero_rpow_mul_zero_rpow_one_sub]
  calc hellingerIntegral α P Q
      = ∫⁻ x, Q.rnDeriv (P + Q) x * (P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x) ^ α ∂(P + Q) := by
        rw [hellingerIntegral_def]
        refine lintegral_congr_ae ?_
        filter_upwards [h0, Q.rnDeriv_lt_top (P + Q)] with x h0x hq
        by_cases hq0 : Q.rnDeriv (P + Q) x = 0
        · rw [h0x hq0, hq0, zero_mul]
        rw [div_eq_mul_inv,
          ENNReal.mul_rpow_of_ne_zero_of_ne_top _ (ENNReal.inv_ne_zero.mpr hq.ne)
            (ENNReal.inv_ne_top.mpr hq0), ENNReal.inv_rpow, ENNReal.rpow_sub _ _ hq0 hq.ne,
          ENNReal.rpow_one, div_eq_mul_inv]
        ring
    _ = ∫⁻ x, (P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x) ^ α ∂Q :=
        lintegral_rnDeriv_mul hQ
          (((P.measurable_rnDeriv _).div (Q.measurable_rnDeriv _)).pow_const α).aemeasurable
    _ = ∫⁻ x, P.rnDeriv Q x ^ α ∂Q :=
        lintegral_congr_ae ((Measure.rnDeriv_eq_div hP hQ).mono fun x hx ↦ by simp only [hx])

/-- For $`\alpha > 1`, the Hellinger integral is $`\infty` unless {lean}`P` is absolutely continuous
with respect to {lean}`Q`: the integrand is $`\infty` where $`q = 0 < p`, a set of positive
$`P + Q`-measure. -/
theorem hellingerIntegral_eq_top_of_not_absolutelyContinuous {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] {α : ℝ} (hα : 1 < α) (hPQ : ¬P ≪ Q) : hellingerIntegral α P Q = ∞ := by
  rw [Measure.absolutelyContinuous_iff_ae_rnDeriv_eq_zero_imp
    (Measure.absolutelyContinuous_self_add P Q) (Measure.absolutelyContinuous_add_self P Q)] at hPQ
  rw [hellingerIntegral_def]
  refine lintegral_eq_top_of_measure_eq_top_ne_zero
    (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)).aemeasurable fun h ↦ hPQ ?_
  refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) h)
  simp only [mem_ofPred_eq, not_imp] at hx ⊢
  have hp : P.rnDeriv (P + Q) x ^ α ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    exacts [hx.2 h, by linarith]
  rw [hx.1, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top hp]

/-- For $`0 \le \alpha`, the Hellinger integral is monotone in the first measure: $`P_1 \le P_2`
gives $`H_{\alpha}(P_1, Q) \le H_{\alpha}(P_2, Q)`. -/
theorem hellingerIntegral_mono_left {P₁ P₂ Q : Measure X} [SigmaFinite P₂] [SigmaFinite Q]
    {α : ℝ} (hα : 0 ≤ α) (h : P₁ ≤ P₂) : hellingerIntegral α P₁ Q ≤ hellingerIntegral α P₂ Q := by
  have := Measure.sigmaFinite_of_le P₂ h
  have hP₂ := Measure.absolutelyContinuous_self_add P₂ Q
  have hQ := Measure.absolutelyContinuous_add_self P₂ Q
  rw [hellingerIntegral_eq_lintegral ((Measure.absolutelyContinuous_of_le h).trans hP₂) hQ,
    hellingerIntegral_eq_lintegral hP₂ hQ]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.rnDeriv_le_rnDeriv_of_le (ν := P₂ + Q) h] with x hx
  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hx hα) zero_le

/-- If the Hellinger integral of σ-finite measures is finite, then $`(dP/dQ)^{\alpha}` is
{lean}`Q`-integrable as a real function. -/
theorem integrable_toReal_rnDeriv_rpow {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hH : hellingerIntegral α P Q ≠ ∞) :
    Integrable (fun x ↦ (P.rnDeriv Q x).toReal ^ α) Q := by
  rcases lt_trichotomy α 1 with hα | rfl | hα
  · rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα)] at hH
    simpa only [ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top ((P.measurable_rnDeriv Q).pow_const α).aemeasurable hH
  · have : IsFiniteMeasure P := ⟨(hellingerIntegral_one P Q ▸ hH).lt_top⟩
    simpa only [Real.rpow_one] using Measure.integrable_toReal_rnDeriv
  · have hPQ : P ≪ Q := by
      by_contra hPQ
      exact hH (hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hPQ)
    rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inr hPQ)] at hH
    simpa only [ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top ((P.measurable_rnDeriv Q).pow_const α).aemeasurable hH

/-- For $`\alpha \ge 1`, the Hellinger integral of σ-finite measures vanishes exactly when $`P = 0`.
-/
theorem hellingerIntegral_eq_zero_iff_of_one_le {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] {α : ℝ} (hα : 1 ≤ α) : hellingerIntegral α P Q = 0 ↔ P = 0 := by
  rcases hα.eq_or_lt with rfl | hα
  · rw [hellingerIntegral_one, Measure.measure_univ_eq_zero]
  have hα0 : 0 < α := zero_lt_one.trans hα
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hPQ : P ≪ Q := by
      by_contra hPQ
      rw [hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hPQ] at h
      exact ENNReal.top_ne_zero h
    rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inr hPQ),
      lintegral_eq_zero_iff ((P.measurable_rnDeriv Q).pow_const α)] at h
    refine Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hPQ
      ((Measure.rnDeriv_eq_zero P Q).mp ?_)
    filter_upwards [h] with x hx
    simpa [ENNReal.rpow_eq_zero_iff, hα0, hα0.not_gt] using hx
  · subst h
    rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inr (.zero Q)),
      lintegral_eq_zero_iff ((Measure.measurable_rnDeriv 0 Q).pow_const α)]
    filter_upwards [Measure.rnDeriv_zero Q] with x hx
    simp [hx, ENNReal.zero_rpow_of_pos hα0]

/-- If $`0 \le \alpha`, if $`\alpha < 1` or $`P \ll Q`, and if $`(dP/dQ)^{\alpha}` is
{lean}`Q`-integrable, then the Hellinger integral is {name}`ENNReal.ofReal` of the real integral
$`\int (dP/dQ)^{\alpha} \, dQ`. -/
theorem hellingerIntegral_eq_ofReal_integral {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] {α : ℝ} (hα : 0 ≤ α) (h : α < 1 ∨ P ≪ Q)
    (hint : Integrable (fun x ↦ (P.rnDeriv Q x).toReal ^ α) Q) :
    hellingerIntegral α P Q = ENNReal.ofReal (∫ x, (P.rnDeriv Q x).toReal ^ α ∂Q) := by
  rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow h, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [P.rnDeriv_lt_top Q] with x hx
  rw [ENNReal.toReal_rpow, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hα hx.ne)]

/-- $`\int^{-} a p \, d(P + Q) = a P(X)`, where $`p` is the density of {lean}`P` with respect to
$`P + Q`. -/
private lemma lintegral_const_mul_rnDeriv_self_add (P Q : Measure X) [SigmaFinite P]
    [SigmaFinite Q] (a : ℝ≥0∞) : ∫⁻ x, a * P.rnDeriv (P + Q) x ∂(P + Q) = a * P univ := by
  rw [lintegral_const_mul _ (P.measurable_rnDeriv _),
    Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_self_add P Q)]

/-- $`\int^{-} (f + b q) \, d(P + Q) = \int^{-} f \, d(P + Q) + b Q(X)` for measurable {lean}`f`,
where $`q` is the density of {lean}`Q` with respect to $`P + Q`. -/
private lemma lintegral_add_const_mul_rnDeriv_add_self (P Q : Measure X) [SigmaFinite P]
    [SigmaFinite Q] {f : X → ℝ≥0∞} (hf : Measurable f) (b : ℝ≥0∞) :
    ∫⁻ x, f x + b * Q.rnDeriv (P + Q) x ∂(P + Q) = ∫⁻ x, f x ∂(P + Q) + b * Q univ := by
  rw [lintegral_add_left hf, lintegral_const_mul _ (Q.measurable_rnDeriv _),
    Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_add_self P Q)]

/-- For $`0 \le \alpha \le 1`, the integrand $`p^{\alpha} q^{1-\alpha}` of the Hellinger integral is
at most $`\alpha p + (1 - \alpha) q`: the weighted inequality of arithmetic and geometric means
{name}`ENNReal.geom_mean_le_arith_mean2_weighted_ofReal`, with factors and summands in the
integrand's order. -/
private lemma rnDeriv_rpow_mul_rpow_le_ofReal_mul_add {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (P Q : Measure X) (x : X) :
    P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) ≤
      ENNReal.ofReal α * P.rnDeriv (P + Q) x + ENNReal.ofReal (1 - α) * Q.rnDeriv (P + Q) x :=
  (mul_comm _ _).trans_le
    ((ENNReal.geom_mean_le_arith_mean2_weighted_ofReal hα0 hα1 _ _).trans_eq (add_comm _ _))

/-- The equality case of {name}`rnDeriv_rpow_mul_rpow_le_ofReal_mul_add`: for $`0 < \alpha < 1` and
finite densities $`p` and $`q`, $`p^{\alpha} q^{1-\alpha} = \alpha p + (1 - \alpha) q` exactly when
$`p = q`. -/
private lemma rnDeriv_rpow_mul_rpow_eq_ofReal_mul_add_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {P Q : Measure X} {x : X} (hp : P.rnDeriv (P + Q) x ≠ ∞) (hq : Q.rnDeriv (P + Q) x ≠ ∞) :
    P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) =
        ENNReal.ofReal α * P.rnDeriv (P + Q) x + ENNReal.ofReal (1 - α) * Q.rnDeriv (P + Q) x ↔
      P.rnDeriv (P + Q) x = Q.rnDeriv (P + Q) x := by
  rw [mul_comm (P.rnDeriv (P + Q) x ^ α), add_comm (ENNReal.ofReal α * _),
    ENNReal.geom_mean_eq_arith_mean2_weighted_ofReal_iff hα0 hα1 hq hp, eq_comm]

/-- For probability measures and $`0 \le \alpha \le 1`, the bound $`\alpha P(X) + (1 - \alpha) Q(X)`
of {forward}`hellingerIntegral_le_mul_add_mul` is $`1`. -/
private lemma ofReal_mul_measure_univ_add_ofReal_mul_measure_univ (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ENNReal.ofReal α * P univ + ENNReal.ofReal (1 - α) * Q univ = 1 := by
  rw [measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1), add_sub_cancel, ENNReal.ofReal_one]

/-- For probability measures and $`\alpha \ge 1`, $`1 + (\alpha - 1) Q(X) = \alpha P(X)`: the two
sides of {forward}`mul_le_hellingerIntegral_add_mul` agree when the Hellinger integral is $`1`. -/
private lemma one_add_ofReal_mul_measure_univ (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 ≤ α) :
    1 + ENNReal.ofReal (α - 1) * Q univ = ENNReal.ofReal α * P univ := by
  rw [measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hα), add_sub_cancel]

/-- For $`0 \le \alpha \le 1`, the Hellinger integral is at most $`\alpha P(X) + (1 - \alpha) Q(X)`,
by the weighted inequality of arithmetic and geometric means applied to the densities. -/
theorem hellingerIntegral_le_mul_add_mul {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    hellingerIntegral α P Q ≤ ENNReal.ofReal α * P univ + ENNReal.ofReal (1 - α) * Q univ := by
  calc hellingerIntegral α P Q
      ≤ ∫⁻ x, ENNReal.ofReal α * P.rnDeriv (P + Q) x +
          ENNReal.ofReal (1 - α) * Q.rnDeriv (P + Q) x ∂(P + Q) := by
        exact lintegral_mono (rnDeriv_rpow_mul_rpow_le_ofReal_mul_add hα0 hα1 P Q)
    _ = ENNReal.ofReal α * P univ + ENNReal.ofReal (1 - α) * Q univ := by
        rw [lintegral_add_const_mul_rnDeriv_add_self P Q ((P.measurable_rnDeriv _).const_mul _),
          lintegral_const_mul_rnDeriv_self_add]

/-- For $`0 \le \alpha \le 1`, the Hellinger integral of finite measures is finite. -/
theorem hellingerIntegral_lt_top {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : hellingerIntegral α P Q < ∞ :=
  (hellingerIntegral_le_mul_add_mul hα0 hα1).trans_lt <| ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Q univ)⟩

/-- For $`0 \le \alpha \le 1`, the Hellinger integral of probability measures is at most $`1`. -/
theorem hellingerIntegral_le_one {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : hellingerIntegral α P Q ≤ 1 :=
  (hellingerIntegral_le_mul_add_mul hα0 hα1).trans_eq
    (ofReal_mul_measure_univ_add_ofReal_mul_measure_univ P Q hα0 hα1)

/-- For $`\alpha \ge 1`, $`\alpha P(X) \le` {lean}`hellingerIntegral α P Q` $`+ (\alpha - 1) Q(X)`,
by the weighted inequality of arithmetic and geometric means applied to $`p^{\alpha} q^{1-\alpha}`
and $`q` with weights $`1/\alpha` and $`1 - 1/\alpha`. -/
theorem mul_le_hellingerIntegral_add_mul {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hα : 1 ≤ α) :
    ENNReal.ofReal α * P univ ≤ hellingerIntegral α P Q + ENNReal.ofReal (α - 1) * Q univ :=
  calc ENNReal.ofReal α * P univ
      = ∫⁻ x, ENNReal.ofReal α * P.rnDeriv (P + Q) x ∂(P + Q) :=
        (lintegral_const_mul_rnDeriv_self_add P Q _).symm
    _ ≤ ∫⁻ x, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) +
          ENNReal.ofReal (α - 1) * Q.rnDeriv (P + Q) x ∂(P + Q) := by
        exact lintegral_mono fun x ↦ ENNReal.ofReal_mul_le_rpow_mul_rpow_one_sub_add hα _ _
    _ = hellingerIntegral α P Q + ENNReal.ofReal (α - 1) * Q univ := by
        rw [lintegral_add_const_mul_rnDeriv_add_self P Q
          (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)), hellingerIntegral_def]

/-- For $`\alpha \ge 1`, the Hellinger integral of probability measures is at least $`1`. -/
theorem one_le_hellingerIntegral {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 ≤ α) : 1 ≤ hellingerIntegral α P Q := by
  have h := mul_le_hellingerIntegral_add_mul (P := P) (Q := Q) hα
  rw [← one_add_ofReal_mul_measure_univ P Q hα] at h
  exact (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q univ))).mp h

/-- For $`\alpha \le 0`, the Hellinger integral of probability measures is at least $`1`. -/
theorem one_le_hellingerIntegral_of_nonpos {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα : α ≤ 0) : 1 ≤ hellingerIntegral α P Q := by
  rw [← hellingerIntegral_one_sub α Q P]
  exact one_le_hellingerIntegral (by linarith)

/-- For $`0 < \alpha < 1`, the Hellinger integral of σ-finite measures vanishes exactly when they
are mutually singular. -/
theorem hellingerIntegral_eq_zero_iff {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) : hellingerIntegral α P Q = 0 ↔ P ⟂ₘ Q := by
  rw [Measure.mutuallySingular_iff_ae_rnDeriv_eq_zero_or (Measure.absolutelyContinuous_self_add P Q)
    (Measure.absolutelyContinuous_add_self P Q), hellingerIntegral_def,
    lintegral_eq_zero_iff (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)), Filter.EventuallyEq]
  refine Filter.eventually_congr ?_
  filter_upwards [P.rnDeriv_lt_top (P + Q), Q.rnDeriv_lt_top (P + Q)] with x hp hq
  simp [ENNReal.rpow_eq_zero_iff, hα0, sub_pos.mpr hα1, hp.ne, hq.ne]

/-- For a finite measure {lean}`Q`, a measurable set {lean}`A` with $`Q(A) \ne 0` and $`\alpha > 0`,
the Hellinger integral of the conditional measure $`Q[|A]` against {lean}`Q` is $`Q(A)^{1-\alpha}`:
the density of $`Q[|A]` with respect to {lean}`Q` is $`Q(A)^{-1}` on {lean}`A` and $`0` off
{lean}`A`. -/
theorem hellingerIntegral_cond {Q : Measure X} [IsFiniteMeasure Q] {A : Set X}
    (hA : MeasurableSet A) (hQA : Q A ≠ 0) {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α Q[|A] Q = Q A ^ (1 - α) := by
  rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow
    (.inr ProbabilityTheory.cond_absolutelyContinuous)]
  calc ∫⁻ x, Q[|A].rnDeriv Q x ^ α ∂Q = ∫⁻ x, A.indicator (fun _ ↦ (Q A ^ α)⁻¹) x ∂Q := by
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_smul_left_of_ne_top (Q.restrict A) Q
          (ENNReal.inv_ne_top.mpr hQA), Measure.rnDeriv_restrict_self Q hA] with x hx hxA
        rw [ProbabilityTheory.cond, hx, Pi.smul_apply, hxA, smul_eq_mul]
        by_cases hx : x ∈ A
        · simp [hx, ENNReal.inv_rpow]
        · simp [hx, ENNReal.zero_rpow_of_pos hα]
    _ = Q A ^ (1 - α) := by
        rw [lintegral_indicator_const hA, ENNReal.rpow_sub _ _ hQA (measure_ne_top Q A),
          ENNReal.rpow_one, div_eq_mul_inv, mul_comm]

/-- For probability measures and an order {lean}`α` ($`0 < \alpha`, $`\alpha \ne 1`), the Hellinger
integral is $`1` exactly when the measures are equal. -/
theorem hellingerIntegral_eq_one_iff {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    hellingerIntegral α P Q = 1 ↔ P = Q := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hP := Measure.absolutelyContinuous_self_add P Q
  have hQ := Measure.absolutelyContinuous_add_self P Q
  -- It suffices that the densities `p`, `q` with respect to `P + Q` agree almost everywhere.
  -- The pointwise inequality behind `hellingerIntegral_le_one` (for `α < 1`) or
  -- `one_le_hellingerIntegral` (for `α > 1`) integrates to an equality, so it is an equality
  -- almost everywhere, and its equality case is `p = q`.
  refine (Measure.withDensity_rnDeriv_eq P _ hP).symm.trans
    ((withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq Q _ hQ))
  have hf := (hellingerIntegral_def α P Q).symm.trans h
  rcases hα1.lt_or_gt with hα1 | hα1
  · have hae := ae_eq_of_ae_le_of_lintegral_le
      (ae_of_all _ (rnDeriv_rpow_mul_rpow_le_ofReal_mul_add hα0.le hα1.le P Q))
      (by rw [hf]; exact ENNReal.one_ne_top)
      (((P.measurable_rnDeriv _).const_mul _).add
        ((Q.measurable_rnDeriv _).const_mul _)).aemeasurable <| by
        rw [hf, lintegral_add_const_mul_rnDeriv_add_self P Q ((P.measurable_rnDeriv _).const_mul _),
          lintegral_const_mul_rnDeriv_self_add,
          ofReal_mul_measure_univ_add_ofReal_mul_measure_univ P Q hα0.le hα1.le]
    filter_upwards [hae, P.rnDeriv_lt_top (P + Q), Q.rnDeriv_lt_top (P + Q)] with x hx hp hq
    exact (rnDeriv_rpow_mul_rpow_eq_ofReal_mul_add_iff hα0 hα1 hp.ne hq.ne).mp hx
  · have hae := ae_eq_of_ae_le_of_lintegral_le
      (ae_of_all _ fun x ↦ ENNReal.ofReal_mul_le_rpow_mul_rpow_one_sub_add hα1.le
        (P.rnDeriv (P + Q) x) (Q.rnDeriv (P + Q) x))
      (by rw [lintegral_const_mul_rnDeriv_self_add]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P univ))
      ((measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)).add
        ((Q.measurable_rnDeriv _).const_mul _)).aemeasurable <| by
        rw [lintegral_const_mul_rnDeriv_self_add, lintegral_add_const_mul_rnDeriv_add_self P Q
          (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)), hf,
          one_add_ofReal_mul_measure_univ P Q hα1.le]
    filter_upwards [hae, P.rnDeriv_lt_top (P + Q), Q.rnDeriv_lt_top (P + Q)] with x hx hp hq
    exact (ENNReal.ofReal_mul_eq_rpow_mul_rpow_one_sub_add_iff hα1 hp.ne hq.ne).mp hx

end TauCeti
