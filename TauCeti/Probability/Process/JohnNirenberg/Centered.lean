/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.JohnNirenberg.Oscillation
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.PowerMean
import scripts.DocRoles

set_option doc.verso true

/-!
# Centered conditional oscillations and regular filtrations

The conditional oscillation $`A_p` of a sequence $`f : \mathbb{Z} \to \Omega \to E`
({name}`TauCeti.conditionalOscillation`) tests an $`\mathcal{F}_k`-measurable set $`A` against the
increments $`f_n - f_{k-1}` from the value _preceding_ time $`k`. A test therefore also sees the
jump $`f_k - f_{k-1}` that the information at time $`k` reveals. Centering at the conditioning time
instead tests $`A` against the increments $`f_n - f_k` with $`n > k`. This file defines the two
centered oscillations

* {forward}`TauCeti.centeredConditionalOscillation` of $`\mu`, $`\mathcal{F}`, $`f` and $`p`, the
  supremum of the power means
  $`\left(\frac{1}{\mu(A)}\int_A \|f_n - f_k\|^p \, d\mu\right)^{1/p}` over $`k < n` and
  $`\mathcal{F}_k`-measurable sets $`A` of positive finite measure;
* {forward}`TauCeti.centeredMaximalConditionalOscillation` of $`\mu`, $`\mathcal{F}`, $`f` and
  $`p`, the same supremum with the running oscillation $`\sup_{n > k} \|f_n - f_k\|` inside the
  average,

and compares them with $`A_p` and its maximal version $`B_p`
({name}`TauCeti.maximalConditionalOscillation`). As for $`A_p \le B_p`, the centered oscillation is
at most its maximal version
({forward}`TauCeti.centeredConditionalOscillation_le_centeredMaximalConditionalOscillation`).

A centered test at time $`k` is a test of $`A_p` or $`B_p` at time $`k + 1`, since
$`\mathcal{F}_k \subseteq \mathcal{F}_{k+1}`, so the centered oscillations are never larger
({forward}`TauCeti.centeredConditionalOscillation_le_conditionalOscillation` and
{forward}`TauCeti.centeredMaximalConditionalOscillation_le_maximalConditionalOscillation`).

Conversely, suppose the filtration is regular with constant $`K`: every $`\mathcal{F}_k`-measurable
set $`A` of positive finite measure lies in an $`\mathcal{F}_{k-1}`-measurable set $`G` with
$`\mu G \le K \mu A`. The increments $`f_n - f_{k-1}` with $`n \ge k` are centered at the
conditioning time $`k - 1` of $`G`, so a test of $`A_q` on $`A` is bounded by the same increment
averaged over $`G`, at the cost of the factor $`\mu G / \mu A \le K` inside the power mean. Hence,
for $`q \ge 0`, $`A_q \le K^{1/q}` times the centered oscillation
({forward}`TauCeti.conditionalOscillation_le_mul_centeredConditionalOscillation`), and likewise for
the running oscillations
({forward}`TauCeti.maximalConditionalOscillation_le_mul_centeredMaximalConditionalOscillation`). On
a regular filtration the two normalizations are thus equivalent up to the factor $`K^{1/q}`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Vol. I,
  Section 3.2.d, pp. 187–191.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} [SeminormedAddCommGroup E] {μ : Measure Ω}
  {F : Filtration ℤ m} {f : ℤ → Ω → E} {p q : ℝ} {k : ℤ} {A : Set Ω}

/-- The centered conditional {lean}`p`-oscillation of a sequence {lean}`f` indexed by $`\mathbb{Z}`:
the supremum, over times $`k < n` and $`\mathcal{F}_k`-measurable sets $`A` of positive finite
measure, of the {lean}`p`-th power mean over $`A` of the increment $`\|f_n - f_k\|` from the
conditioning time $`k`. -/
noncomputable def centeredConditionalOscillation (μ : Measure Ω) (F : Filtration ℤ m)
    (f : ℤ → Ω → E) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (A : Set Ω) (_ : MeasurableSet[F k] A) (_ : 0 < μ A) (_ : μ A < ∞) (n : ℤ)
    (_ : k < n), (⨍⁻ ω in A, ‖f n ω - f k ω‖ₑ ^ p ∂μ) ^ p⁻¹

/-- The centered maximal conditional {lean}`p`-oscillation of a sequence {lean}`f` indexed by
$`\mathbb{Z}`: the supremum, over times $`k` and $`\mathcal{F}_k`-measurable sets $`A` of positive
finite measure, of the {lean}`p`-th power mean over $`A` of the running oscillation
$`\sup_{n > k} \|f_n - f_k\|` after the conditioning time $`k`. -/
noncomputable def centeredMaximalConditionalOscillation (μ : Measure Ω) (F : Filtration ℤ m)
    (f : ℤ → Ω → E) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (A : Set Ω) (_ : MeasurableSet[F k] A) (_ : 0 < μ A) (_ : μ A < ∞),
    (⨍⁻ ω in A, (⨆ n > k, ‖f n ω - f k ω‖ₑ) ^ p ∂μ) ^ p⁻¹

/-- The centered conditional oscillation is at most {lean}`c` exactly when every test of it is. -/
theorem centeredConditionalOscillation_le_iff {c : ℝ≥0∞} :
    centeredConditionalOscillation μ F f p ≤ c ↔ ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A →
      0 < μ A → μ A < ∞ → ∀ n, k < n → (⨍⁻ ω in A, ‖f n ω - f k ω‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ c := by
  simp only [centeredConditionalOscillation, iSup_le_iff]

/-- The centered maximal conditional oscillation is at most {lean}`c` exactly when every test of it
is. -/
theorem centeredMaximalConditionalOscillation_le_iff {c : ℝ≥0∞} :
    centeredMaximalConditionalOscillation μ F f p ≤ c ↔ ∀ (k : ℤ) (A : Set Ω),
      MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
        (⨍⁻ ω in A, (⨆ n > k, ‖f n ω - f k ω‖ₑ) ^ p ∂μ) ^ p⁻¹ ≤ c := by
  simp only [centeredMaximalConditionalOscillation, iSup_le_iff]

/-- Each test of the centered conditional oscillation is bounded by it. -/
theorem le_centeredConditionalOscillation (hA : MeasurableSet[F k] A) (h₀ : 0 < μ A)
    (h_top : μ A < ∞) {n : ℤ} (hkn : k < n) :
    (⨍⁻ ω in A, ‖f n ω - f k ω‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ centeredConditionalOscillation μ F f p :=
  centeredConditionalOscillation_le_iff.1 le_rfl k A hA h₀ h_top n hkn

/-- Each test of the centered maximal conditional oscillation is bounded by it. -/
theorem le_centeredMaximalConditionalOscillation (hA : MeasurableSet[F k] A) (h₀ : 0 < μ A)
    (h_top : μ A < ∞) :
    (⨍⁻ ω in A, (⨆ n > k, ‖f n ω - f k ω‖ₑ) ^ p ∂μ) ^ p⁻¹ ≤
      centeredMaximalConditionalOscillation μ F f p :=
  centeredMaximalConditionalOscillation_le_iff.1 le_rfl k A hA h₀ h_top

/-- The centered conditional oscillation is at most the centered maximal conditional
oscillation: each increment $`\|f_n - f_k\|` with $`n > k` is at most the running oscillation after
time $`k`. -/
theorem centeredConditionalOscillation_le_centeredMaximalConditionalOscillation
    (μ : Measure Ω) (F : Filtration ℤ m) (f : ℤ → Ω → E) (p : ℝ) :
    centeredConditionalOscillation μ F f p ≤ centeredMaximalConditionalOscillation μ F f p := by
  refine centeredConditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦
    le_trans ?_ (le_centeredMaximalConditionalOscillation hA h₀ h_top)
  have hle (ω : Ω) : ‖f n ω - f k ω‖ₑ ≤ ⨆ n > k, ‖f n ω - f k ω‖ₑ :=
    le_iSup₂_of_le n hkn le_rfl
  exact laverage_rpow_rpow_inv_mono_ae (ae_of_all _ hle)

/-- The centered conditional oscillation is at most the conditional oscillation: a centered test
at time $`k` is a test of the conditional oscillation at time $`k + 1`. -/
theorem centeredConditionalOscillation_le_conditionalOscillation (μ : Measure Ω)
    (F : Filtration ℤ m) (f : ℤ → Ω → E) (p : ℝ) :
    centeredConditionalOscillation μ F f p ≤ conditionalOscillation μ F f p := by
  refine centeredConditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦ ?_
  have h := le_conditionalOscillation (f := f) (p := p) (F.mono (le_add_of_nonneg_right
    zero_le_one) _ hA) h₀ h_top (Order.add_one_le_iff.2 hkn)
  rwa [add_sub_cancel_right] at h

/-- The centered maximal conditional oscillation is at most the maximal conditional oscillation:
a centered test at time $`k` is a test of the maximal conditional oscillation at time $`k + 1`. -/
theorem centeredMaximalConditionalOscillation_le_maximalConditionalOscillation (μ : Measure Ω)
    (F : Filtration ℤ m) (f : ℤ → Ω → E) (p : ℝ) :
    centeredMaximalConditionalOscillation μ F f p ≤ maximalConditionalOscillation μ F f p := by
  refine centeredMaximalConditionalOscillation_le_iff.2 fun k A hA h₀ h_top ↦ ?_
  have h := le_maximalConditionalOscillation (f := f) (p := p)
    (F.mono (le_add_of_nonneg_right zero_le_one) _ hA) h₀ h_top
  -- The running oscillation from time `k + 1` is the one after time `k`.
  simpa only [ge_iff_le, gt_iff_lt, Order.add_one_le_iff, add_sub_cancel_right] using h

/-- *Regular filtrations.* Suppose that every $`\mathcal{F}_k`-measurable set $`A` of positive
finite measure lies in an $`\mathcal{F}_{k-1}`-measurable set $`G` with $`\mu G \le K \mu A`. Then
for $`q \ge 0` the conditional {lean}`q`-oscillation is at most $`K^{1/q}` times the centered
conditional {lean}`q`-oscillation. -/
theorem conditionalOscillation_le_mul_centeredConditionalOscillation (hq : 0 ≤ q) {K : ℝ≥0}
    (hK : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
      ∃ G, MeasurableSet[F (k - 1)] G ∧ A ⊆ G ∧ μ G ≤ K * μ A) :
    conditionalOscillation μ F f q ≤ (K : ℝ≥0∞) ^ q⁻¹ * centeredConditionalOscillation μ F f q := by
  refine conditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦ ?_
  obtain ⟨G, hG, hAG, hGK⟩ := hK k A hA h₀ h_top
  have hG_top : μ G < ∞ := hGK.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h_top)
  refine (rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (inv_nonneg.2 hq) hAG hG_top.ne
    hGK).trans ?_
  gcongr
  exact le_centeredConditionalOscillation hG (h₀.trans_le (measure_mono hAG)) hG_top (by omega)

/-- *Regular filtrations.* Suppose that every $`\mathcal{F}_k`-measurable set $`A` of positive
finite measure lies in an $`\mathcal{F}_{k-1}`-measurable set $`G` with $`\mu G \le K \mu A`. Then
for $`q \ge 0` the maximal conditional {lean}`q`-oscillation is at most $`K^{1/q}` times the
centered maximal conditional {lean}`q`-oscillation. -/
theorem maximalConditionalOscillation_le_mul_centeredMaximalConditionalOscillation (hq : 0 ≤ q)
    {K : ℝ≥0} (hK : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
      ∃ G, MeasurableSet[F (k - 1)] G ∧ A ⊆ G ∧ μ G ≤ K * μ A) :
    maximalConditionalOscillation μ F f q ≤
      (K : ℝ≥0∞) ^ q⁻¹ * centeredMaximalConditionalOscillation μ F f q := by
  refine maximalConditionalOscillation_le_iff.2 fun k A hA h₀ h_top ↦ ?_
  obtain ⟨G, hG, hAG, hGK⟩ := hK k A hA h₀ h_top
  have h := le_centeredMaximalConditionalOscillation (f := f) (p := q) hG
    (h₀.trans_le (measure_mono hAG)) (hGK.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h_top))
  -- The running oscillation after time `k - 1` is the one from time `k`.
  simp only [gt_iff_lt, Order.sub_one_lt_iff] at h
  exact (rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (inv_nonneg.2 hq) hAG
    (hGK.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h_top)).ne hGK).trans (by gcongr)

end TauCeti
