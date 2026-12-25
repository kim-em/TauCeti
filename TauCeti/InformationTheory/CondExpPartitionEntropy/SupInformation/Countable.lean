/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.SupInformation.Basic
public import TauCeti.InformationTheory.PartitionEntropy
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Geometric
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.Probability.Martingale.MaximalInequality.Indicator
import scripts.DocRoles

set_option doc.verso true

/-!
# Chung's maximal inequality for countable labels

Let $`a : X \to \iota` be a label with countably many values and measurable atoms on a probability
space, and let $`\mathcal{F}` be a filtration. On the atom {forward_lean}`a ⁻¹' {i}`, the
conditional information given $`\mathcal{F} n` exceeds $`\lambda` only where the conditional
probability of that atom drops below $`\exp(-\lambda)`, and by the maximal inequality for
conditional probabilities ({name}`TauCeti.measure_inter_setOf_exists_condExp_indicator_lt_le`) this
happens at some time on a subset of the atom of measure at most
$`\min(\mu(a^{-1}(\{i\})), \exp(-\lambda))`. Summing these tails over $`\lambda \in \mathbb{N}`
bounds the lower integral of the supremum of the conditional informations over the atom by
$`-p \log p + C p`, where $`p = \mu(a^{-1}(\{i\}))` and $`C = 1 + (1 - \exp (-1))^{-1}`
({name}`TauCeti.tsum_min_exp_neg_pow_le`). Summing over the atoms gives Chung's bound

$`\int^{-} \sup_n I(a \mid \mathcal{F} n)(x) \, d\mu(x) \le H_\mu(a) + C`

({forward}`TauCeti.lintegral_iSup_condInformation_le_countablePartitionEntropy_add`). For a label of
finite entropy the supremum therefore has finite lower integral, so it is integrable and dominates
every conditional information
({name (scope := "TauCeti.InformationTheory.CondExpPartitionEntropy.Information")}`TauCeti.integrable_toReal_iSup_condInformation`,
{name (scope := "TauCeti.InformationTheory.CondExpPartitionEntropy.Information")}`TauCeti.ae_norm_toReal_condInformation_le_iSup`),
the domination needed by the martingale proof of the Shannon–McMillan–Breiman theorem for countable
labels. For finite labels the uniform bound of {name}`TauCeti.lintegral_iSup_condInformation_le`
needs no entropy hypothesis.

## Main results

* {forward}`TauCeti.lintegral_iSup_condInformation_le_countablePartitionEntropy_add`: Chung's
  maximal inequality.
* {forward}`TauCeti.lintegral_iSup_condInformation_lt_top_of_countablePartitionEntropy_ne_top`: for
  a label of finite entropy the supremum has finite lower integral.

## References

* K. L. Chung, _A note on the ergodic theorem of information theory_, Ann. Math. Statist. 32
  (1961), 612–614, the maximal lemma.
-/

public section

open MeasureTheory Set Real Filter Function
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ : Measure X}

/-- *Chung's maximal inequality.* For a label {lean}`a` with countably many values and measurable
atoms on a probability space and a filtration {lean}`ℱ`, the supremum over $`n` of the conditional
information given $`\mathcal{F} n` has lower integral at most
$`H_{\mu}(a) + 1 + (1 - \exp (-1))^{-1}`. No measurability of the supremum is claimed or needed. -/
theorem lintegral_iSup_condInformation_le_countablePartitionEntropy_add [IsProbabilityMeasure μ]
    [Countable ι] {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) (ℱ : Filtration ℕ mX) :
    ∫⁻ x, ⨆ n, condInformation μ (ℱ n) a x ∂μ ≤
      countablePartitionEntropy μ a + (1 + (1 - ENNReal.ofReal (exp (-1)))⁻¹) := by
  set q := ENNReal.ofReal (exp (-1))
  set F : X → ℝ≥0∞ := fun x ↦ ⨆ n, condInformation μ (ℱ n) a x
  have hU : (⋃ i, a ⁻¹' {i}) = univ := by
    ext x
    simp
  have hd := pairwise_disjoint_fiber a
  -- on each atom, the tails are bounded by the atom mass and by the maximal inequality
  have hatom (i : ι) : ∫⁻ x in a ⁻¹' {i}, F x ∂μ ≤
      ENNReal.ofReal (negMulLog (μ.real (a ⁻¹' {i}))) + μ (a ⁻¹' {i}) * (1 + (1 - q)⁻¹) := by
    refine (lintegral_le_tsum_measure_natCast_lt _ F).trans ?_
    have hm (m : ℕ) : μ.restrict (a ⁻¹' {i}) {x | (m : ℝ≥0∞) < F x} ≤
        min (μ (a ⁻¹' {i})) (q ^ m) := by
      rw [Measure.restrict_apply' (ha i)]
      refine le_min (measure_mono inter_subset_right) ?_
      calc μ ({x | (m : ℝ≥0∞) < F x} ∩ a ⁻¹' {i})
          ≤ μ (a ⁻¹' {i} ∩
              {x | ∃ n, (μ[(a ⁻¹' {i}).indicator 1 | ℱ n]) x < exp (-(m : ℝ))}) := by
            refine measure_mono fun x ⟨hx, hxi⟩ ↦ ⟨hxi, ?_⟩
            rw [mem_ofPred_eq] at hx
            obtain ⟨n, hn⟩ := lt_iSup_iff.1 hx
            refine ⟨n, ?_⟩
            have h := condAtomProb_lt_exp_neg_of_lt_condInformation (μ := μ) (Nat.cast_nonneg m)
              (by rwa [ENNReal.ofReal_natCast])
            rwa [condAtomProb_def, mem_singleton_iff.1 (mem_preimage.1 hxi)] at h
        _ ≤ ENNReal.ofReal (exp (-(m : ℝ))) *
              μ {x | ∃ n, (μ[(a ⁻¹' {i}).indicator 1 | ℱ n]) x < exp (-(m : ℝ))} :=
            measure_inter_setOf_exists_condExp_indicator_lt_le (ha i) ℱ _
        _ ≤ ENNReal.ofReal (exp (-(m : ℝ))) * 1 := by gcongr; exact prob_le_one
        _ = q ^ m := by rw [mul_one, ENNReal.ofReal_exp_neg_natCast]
    exact (tsum_le_tsum hm).trans (tsum_min_exp_neg_pow_le prob_le_one)
  calc ∫⁻ x, F x ∂μ = ∫⁻ x in ⋃ i, a ⁻¹' {i}, F x ∂μ := by rw [hU, Measure.restrict_univ]
    _ = ∑' i, ∫⁻ x in a ⁻¹' {i}, F x ∂μ := lintegral_iUnion ha hd F
    _ ≤ ∑' i, (ENNReal.ofReal (negMulLog (μ.real (a ⁻¹' {i}))) +
          μ (a ⁻¹' {i}) * (1 + (1 - q)⁻¹)) := tsum_le_tsum hatom
    _ = countablePartitionEntropy μ a + (1 + (1 - q)⁻¹) := by
        rw [tsum_add, ENNReal.tsum_mul_right, ← measure_iUnion hd ha, hU, measure_univ,
          one_mul, countablePartitionEntropy_def]

/-- For a label of finite entropy with countably many values and measurable atoms on a
probability space, the supremum of the conditional informations along a filtration has finite
lower integral. -/
theorem lintegral_iSup_condInformation_lt_top_of_countablePartitionEntropy_ne_top
    [IsProbabilityMeasure μ] [Countable ι] {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i}))
    (hH : countablePartitionEntropy μ a ≠ ∞) (ℱ : Filtration ℕ mX) :
    ∫⁻ x, ⨆ n, condInformation μ (ℱ n) a x ∂μ < ∞ := by
  refine (lintegral_iSup_condInformation_le_countablePartitionEntropy_add ha ℱ).trans_lt ?_
  exact ENNReal.add_lt_top.2 ⟨hH.lt_top, ENNReal.add_lt_top.2
    ⟨ENNReal.one_lt_top, ENNReal.inv_one_sub_ofReal_exp_neg_one_lt_top⟩⟩

end TauCeti
