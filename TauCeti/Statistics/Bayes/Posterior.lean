/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Likelihood, evidence and posterior of a Bayesian inverse problem

For a prior $`\mu_0` on a space $`X` of unknowns and a potential $`\Phi : X \to Y \to \mathbb{R}`
(the negative log-likelihood of the data $`y`), the _likelihood_ is $`\exp(-\Phi(u; y))`, the
_evidence_ is $`Z(y) = \int \exp(-\Phi(u; y)) \, d\mu_0(u)` and the _posterior_ is
$`\mu^y = Z(y)^{-1} \exp(-\Phi(\cdot; y)) \, \mu_0`, all with values in $`\mathbb{R}\ge0\infty`. The
likelihood is positive and finite everywhere, so the evidence is positive whenever $`\mu_0 \ne 0`
and $`\Phi(\cdot; y)` is measurable, and the posterior then has mass $`1` exactly when the evidence
is finite. When $`Z(y) = \infty` the posterior is the zero measure, since $`\infty^{-1} = 0`.

The evidence is finite, and the posterior is a probability measure, when the prior has a Gaussian
tail $`\int \exp(\alpha \|u\|^2) \, d\mu_0 < \infty` for some $`\alpha > 0` and $`\Phi(\cdot; y)` is
bounded below by $`M - \varepsilon \|u\|^2` for every $`\varepsilon > 0`: with
$`\varepsilon = \alpha`, $`Z(y) \le e^{-M} \int \exp(\alpha \|u\|^2) \, d\mu_0`.

## Main definitions

* {forward_lean}`TauCeti.likelihood Φ y u`: the likelihood $`\exp(-\Phi(u; y))`.
* {forward_lean}`TauCeti.evidence μ₀ Φ y`: the evidence $`Z(y)`.
* {forward_lean}`TauCeti.bayesPosterior μ₀ Φ y`: the posterior $`\mu^y`.

## Main results

* {forward}`TauCeti.evidence_pos`: the evidence is positive.
* {forward}`TauCeti.bayesPosterior_apply`: the posterior mass of a measurable set.
* {forward}`TauCeti.bayesPosterior_eq_tilted`: for a measurable potential, the posterior is
  Mathlib's tilted measure $`\operatorname{tilted}(\mu_0, -\Phi(\cdot; y))`, so the
  {name (full := MeasureTheory.Measure.tilted)}`Measure.tilted` API applies to it.
* {forward}`TauCeti.isProbabilityMeasure_bayesPosterior_iff`: the posterior is a probability measure
  exactly when the evidence is finite.
* {forward}`TauCeti.bayesPosterior_eq_zero`: the junk value $`0` of the posterior when
  $`Z(y) = \infty`.
* {forward}`TauCeti.bayesPosterior_isProbabilityMeasure`: normalizability under a Gaussian tail of
  the prior and a quadratic lower bound on the potential.

## References

* A. M. Stuart, _Inverse problems: a Bayesian perspective_, Acta Numerica 19 (2010), 451–559,
  (2.24)–(2.25), p. 470, and Theorem 4.1, p. 501.
* T. J. Sullivan, _Introduction to Uncertainty Quantification_, Springer, 2015, Theorem 6.6,
  p. 100, and Theorem 6.8, p. 102.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*}

/-- *The likelihood* $`\exp(-\Phi(u; y))`, in $`\mathbb{R}\ge0\infty`. -/
def likelihood (Φ : X → Y → ℝ) (y : Y) (u : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-Φ u y))

/-- The defining formula of {name}`TauCeti.likelihood`. -/
theorem likelihood_def (Φ : X → Y → ℝ) (y : Y) (u : X) :
    likelihood Φ y u = ENNReal.ofReal (Real.exp (-Φ u y)) :=
  (rfl)

/-- The likelihood is positive. -/
@[simp]
theorem likelihood_pos (Φ : X → Y → ℝ) (y : Y) (u : X) : 0 < likelihood Φ y u := by
  rw [likelihood_def]
  exact ENNReal.ofReal_pos.2 (Real.exp_pos _)

/-- The likelihood is finite. -/
@[simp]
theorem likelihood_ne_top (Φ : X → Y → ℝ) (y : Y) (u : X) : likelihood Φ y u ≠ ∞ := by
  rw [likelihood_def]
  exact ENNReal.ofReal_ne_top

variable [MeasurableSpace X]

/-- The likelihood $`\exp(-\Phi(\cdot; y))` is measurable when $`\Phi(\cdot; y)` is. -/
theorem measurable_likelihood {Φ : X → Y → ℝ} {y : Y} (hm : Measurable fun u ↦ Φ u y) :
    Measurable (likelihood Φ y) := by
  simp only [funext (likelihood_def Φ y)]
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hm.neg)

/-- *The evidence* $`Z(y) = \int \exp(-\Phi(u; y)) \, d\mu_0(u)`, in $`\mathbb{R}\ge0\infty`. -/
def evidence (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) : ℝ≥0∞ :=
  ∫⁻ u, likelihood Φ y u ∂μ₀

/-- The defining formula of {name}`TauCeti.evidence`. -/
theorem evidence_def (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) :
    evidence μ₀ Φ y = ∫⁻ u, likelihood Φ y u ∂μ₀ :=
  (rfl)

/-- *The posterior* $`\mu^y = Z(y)^{-1} \exp(-\Phi(\cdot; y)) \, \mu_0`. It is the zero measure when
$`Z(y) = \infty`, since $`(\infty : \mathbb{R}\ge0\infty)^{-1} = 0`. -/
def bayesPosterior (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) : Measure X :=
  (evidence μ₀ Φ y)⁻¹ • μ₀.withDensity (likelihood Φ y)

/-- The defining formula of {name}`TauCeti.bayesPosterior`. -/
theorem bayesPosterior_def (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) :
    bayesPosterior μ₀ Φ y = (evidence μ₀ Φ y)⁻¹ • μ₀.withDensity (likelihood Φ y) :=
  (rfl)

/-- The evidence is positive for a nonzero prior and a measurable potential $`\Phi(\cdot; y)`, since
the likelihood is positive everywhere. -/
theorem evidence_pos {μ₀ : Measure X} (hμ₀ : μ₀ ≠ 0) {Φ : X → Y → ℝ} {y : Y}
    (hm : Measurable fun u ↦ Φ u y) : 0 < evidence μ₀ Φ y := by
  rw [evidence_def, lintegral_pos_iff_support (measurable_likelihood hm),
    Function.support_eq_univ fun u ↦ (likelihood_pos Φ y u).ne']
  exact Measure.measure_univ_pos.2 hμ₀

/-- The posterior mass $`Z(y)^{-1} \int_s \exp(-\Phi(u; y)) \, d\mu_0(u)` of a measurable set
{lean}`s`. -/
theorem bayesPosterior_apply (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) {s : Set X}
    (hs : MeasurableSet s) :
    bayesPosterior μ₀ Φ y s = (evidence μ₀ Φ y)⁻¹ * ∫⁻ u in s, likelihood Φ y u ∂μ₀ := by
  rw [bayesPosterior_def, smul_apply, withDensity_apply _ hs, smul_eq_mul]

/-- The total mass $`Z(y)^{-1} Z(y)` of the posterior. -/
theorem bayesPosterior_univ (μ₀ : Measure X) (Φ : X → Y → ℝ) (y : Y) :
    bayesPosterior μ₀ Φ y Set.univ = (evidence μ₀ Φ y)⁻¹ * evidence μ₀ Φ y := by
  rw [bayesPosterior_apply _ _ _ MeasurableSet.univ, Measure.restrict_univ, evidence_def]

/-- The junk value: if the evidence is infinite, the posterior is the zero measure. -/
theorem bayesPosterior_eq_zero {μ₀ : Measure X} {Φ : X → Y → ℝ} {y : Y}
    (h : evidence μ₀ Φ y = ∞) : bayesPosterior μ₀ Φ y = 0 := by
  rw [bayesPosterior_def, h, ENNReal.inv_top, zero_smul]

/-- For a measurable $`\Phi(\cdot; y)`, the likelihood $`\exp(-\Phi(\cdot; y))` is integrable
exactly when the evidence is finite. -/
theorem integrable_exp_neg_iff_evidence_ne_top {μ₀ : Measure X} {Φ : X → Y → ℝ} {y : Y}
    (hm : Measurable fun u ↦ Φ u y) :
    Integrable (fun u ↦ Real.exp (-Φ u y)) μ₀ ↔ evidence μ₀ Φ y ≠ ∞ := by
  rw [evidence_def, ← lt_top_iff_ne_top]
  simp only [likelihood_def]
  rw [← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u ↦ (Real.exp_pos _).le)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Real.measurable_exp.comp hm.neg).aestronglyMeasurable, h⟩⟩

/-- If $`\Phi(\cdot; y)` is measurable and the evidence is finite, the evidence is the Bochner
integral $`\int \exp(-\Phi(u; y)) \, d\mu_0(u)`. -/
theorem evidence_eq_ofReal_integral {μ₀ : Measure X} {Φ : X → Y → ℝ} {y : Y}
    (hm : Measurable fun u ↦ Φ u y) (hZ : evidence μ₀ Φ y ≠ ∞) :
    evidence μ₀ Φ y = ENNReal.ofReal (∫ u, Real.exp (-Φ u y) ∂μ₀) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_iff_evidence_ne_top hm).2 hZ)
    (ae_of_all _ fun u ↦ (Real.exp_pos _).le), evidence_def]
  simp only [likelihood_def]

/-- *The posterior is a tilted prior.* If $`\Phi(\cdot; y)` is measurable, the posterior is
Mathlib's exponentially tilted measure $`\operatorname{tilted}(\mu_0, -\Phi(\cdot; y))`; when the
evidence is infinite, both are the zero measure. -/
theorem bayesPosterior_eq_tilted {μ₀ : Measure X} {Φ : X → Y → ℝ} {y : Y}
    (hm : Measurable fun u ↦ Φ u y) :
    bayesPosterior μ₀ Φ y = μ₀.tilted (fun u ↦ -Φ u y) := by
  by_cases hZ : evidence μ₀ Φ y = ∞
  · rw [bayesPosterior_eq_zero hZ, tilted_of_not_integrable
      fun h ↦ (integrable_exp_neg_iff_evidence_ne_top hm).1 h hZ]
  rcases eq_or_ne μ₀ 0 with rfl | hμ₀
  · simp [bayesPosterior_def]
  have hZr := evidence_eq_ofReal_integral hm hZ
  have hpos : 0 < ∫ u, Real.exp (-Φ u y) ∂μ₀ :=
    ENNReal.ofReal_pos.1 (hZr ▸ evidence_pos hμ₀ hm)
  ext s hs
  rw [bayesPosterior_apply _ _ _ hs, tilted_apply' _ _ hs, hZr,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hpos).ne')]
  refine setLIntegral_congr_fun hs fun u _ ↦ ?_
  rw [likelihood_def, ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv, mul_comm]

/-- For a nonzero prior and a measurable potential $`\Phi(\cdot; y)`, the posterior is a probability
measure exactly when the evidence is finite. -/
theorem isProbabilityMeasure_bayesPosterior_iff {μ₀ : Measure X} (hμ₀ : μ₀ ≠ 0)
    {Φ : X → Y → ℝ} {y : Y} (hm : Measurable fun u ↦ Φ u y) :
    IsProbabilityMeasure (bayesPosterior μ₀ Φ y) ↔ evidence μ₀ Φ y ≠ ∞ := by
  refine ⟨fun h hZ ↦ ?_, fun hZ ↦ ?_⟩
  · rw [bayesPosterior_eq_zero hZ] at h
    simpa using h.measure_univ
  · have : NeZero μ₀ := ⟨hμ₀⟩
    rw [bayesPosterior_eq_tilted hm]
    exact isProbabilityMeasure_tilted ((integrable_exp_neg_iff_evidence_ne_top hm).2 hZ)

/-- *The posterior is a probability measure.* If the prior is nonzero and has a Gaussian tail
$`\int \exp(\alpha \|u\|^2) \, d\mu_0 < \infty` for some $`\alpha > 0`, and $`\Phi(\cdot; y)` is
measurable with $`\Phi(u; y) \ge M(\varepsilon) - \varepsilon \|u\|^2` for every $`\varepsilon > 0`,
then $`0 < Z(y) < \infty` and $`\mu^y` is a probability measure. -/
theorem bayesPosterior_isProbabilityMeasure [NormedAddCommGroup X] (μ₀ : Measure X)
    [NeZero μ₀]
    (hμ₀ : ∃ α > 0, ∫⁻ u, ENNReal.ofReal (Real.exp (α * ‖u‖ ^ 2)) ∂μ₀ ≠ ∞)
    (Φ : X → Y → ℝ) (y : Y) (hm : Measurable fun u ↦ Φ u y)
    (hlow : ∀ ε > 0, ∃ M, ∀ u, M - ε * ‖u‖ ^ 2 ≤ Φ u y) :
    0 < evidence μ₀ Φ y ∧ evidence μ₀ Φ y ≠ ∞ ∧ IsProbabilityMeasure (bayesPosterior μ₀ Φ y) := by
  have hpos := evidence_pos (NeZero.ne μ₀) hm
  obtain ⟨α, hα, hint⟩ := hμ₀
  obtain ⟨M, hM⟩ := hlow α hα
  -- `Z(y) ≤ e^{-M} ∫ exp(α ‖u‖²) dμ₀`
  have hle : evidence μ₀ Φ y ≤
      ENNReal.ofReal (Real.exp (-M)) * ∫⁻ u, ENNReal.ofReal (Real.exp (α * ‖u‖ ^ 2)) ∂μ₀ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, evidence_def]
    refine lintegral_mono fun u ↦ ?_
    rw [likelihood_def, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hM u]))
  have hfin : evidence μ₀ Φ y ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint) hle
  exact ⟨hpos, hfin,
    (isProbabilityMeasure_bayesPosterior_iff (NeZero.ne μ₀) hm).2 hfin⟩

end TauCeti
