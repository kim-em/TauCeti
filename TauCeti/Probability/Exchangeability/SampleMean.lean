/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.IdentDistrib
public import TauCeti.Probability.Exchangeability.Family
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.Probability.Exchangeability.IID
import scripts.DocRoles

set_option doc.verso true

/-!
# The sample mean of an exchangeable family

Let $`\xi i`, $`i \in \iota`, be a finite exchangeable family of strongly measurable random
variables with values in a real normed space $`E`, and let
$`M = (\operatorname{card} \iota)^{-1} \sum_i \xi i` be its sample mean. Swapping two coordinates
$`i` and $`j` preserves the joint law of the family and fixes $`M`, so $`(\xi i, M)` and
$`(\xi j, M)` have the same law
({forward}`TauCeti.Probability.ExchangeableFamily.identDistrib_prod_sampleMean`). Consequently each
coordinate conditions to the mean,

$`\mathbb{E}(\xi j | \sigma(M)) = M`,

as soon as one coordinate is σ-integrable with respect to $`\sigma(M)`
({forward}`TauCeti.Probability.ExchangeableFamily.isRelativeCondExp_sampleMean`); this applies in
particular to i.i.d. families ({forward}`ProbabilityTheory.iIndepFun.isRelativeCondExp_sampleMean`).

The space $`E` need not be separable, and then addition need not be measurable for the product
σ-algebra on $`\iota \to E`. The coordinates take values in the closure $`S` of the union of their
ranges, which is separable, so the sample mean is a measurable function of the coordinates as
elements of $`S`; the joint law of the family in $`\iota \to S` is determined by its law in
$`\iota \to E`, since the inclusion is a measurable embedding.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, §2.6, 2.6.36–2.6.39 (independence and the sample mean for σ-integrable
  functions).
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace TauCeti.Probability

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [mE : MeasurableSpace E] [BorelSpace E] [Fintype ι] {ξ : ι → Ω → E}

/-- *Every coordinate of an exchangeable family has the same joint law with the sample mean.*
For a finite exchangeable family of strongly measurable random variables with values in a real
normed space, the pairs $`(\xi i, M)` and $`(\xi j, M)` are identically distributed, where
$`M = (\operatorname{card} \iota)^{-1} \sum_k \xi k`. The space need not be separable. -/
theorem ExchangeableFamily.identDistrib_prod_sampleMean [IsFiniteMeasure μ]
    (h : ExchangeableFamily μ ξ) (hξ : ∀ i, StronglyMeasurable (ξ i)) (i j : ι) :
    IdentDistrib (fun ω ↦ (ξ i ω, (Fintype.card ι : ℝ)⁻¹ • ∑ k, ξ k ω))
      (fun ω ↦ (ξ j ω, (Fintype.card ι : ℝ)⁻¹ • ∑ k, ξ k ω)) μ μ := by
  classical
  -- The closure `S` of the union of the ranges is a separable closed set containing all values.
  set S : Set E := closure (⋃ k, range (ξ k))
  have hS : IsSeparable S := (isSeparable_iUnion.2 fun k ↦ (hξ k).isSeparable_range).closure
  have : SecondCountableTopology S := hS.secondCountableTopology
  let ξS : ι → Ω → S := fun k ω ↦ ⟨ξ k ω, subset_closure (mem_iUnion.2 ⟨k, mem_range_self ω⟩)⟩
  have hξS (k : ι) : Measurable (ξS k) := (hξ k).measurable.subtype_mk
  -- The inclusion `(ι → S) → (ι → E)` is a measurable embedding.
  have hV : MeasurableEmbedding (Pi.map fun _ : ι ↦ ((↑) : S → E)) :=
    MeasurableEmbedding.piMap (fun _ ↦ .subtypeVal isClosed_closure.measurableSet)
      (toFinite _).countable
  -- Precomposing with the transposition `σ` of `i` and `j` preserves the law in `ι → S`.
  set σ := Equiv.swap i j
  have hlaw : μ.map (fun ω k ↦ ξS k ω) = μ.map (fun ω k ↦ ξS (σ k) ω) := by
    have hE := h.map_eq_of_injective (fun k ↦ (hξ k).measurable.aemeasurable)
      (e := id) (f := σ) Function.injective_id σ.injective
    rw [← hV.comap_map (μ.map fun ω k ↦ ξS k ω), ← hV.comap_map (μ.map fun ω k ↦ ξS (σ k) ω),
      Measure.map_map hV.measurable (Measurable.of_eval fun k ↦ hξS k),
      Measure.map_map hV.measurable (Measurable.of_eval fun k ↦ hξS (σ k))]
    exact congrArg _ hE
  -- The coordinate `i` together with the mean is a continuous function on `ι → S`.
  let ψ : (ι → S) → E × E := fun z ↦ ((z i : E), (Fintype.card ι : ℝ)⁻¹ • ∑ k, (z k : E))
  have hψ : Measurable ψ := by
    have : BorelSpace (ι → S) := Pi.borelSpace
    refine (measurable_subtypeVal.comp (measurable_pi_apply i)).prodMk ?_
    exact Continuous.measurable (by fun_prop)
  have hid : IdentDistrib (fun ω k ↦ ξS k ω) (fun ω k ↦ ξS (σ k) ω) μ μ :=
    ⟨(Measurable.of_eval fun k ↦ hξS k).aemeasurable,
      (Measurable.of_eval fun k ↦ hξS (σ k)).aemeasurable, hlaw⟩
  have hj : (fun ω ↦ (ξ j ω, (Fintype.card ι : ℝ)⁻¹ • ∑ k, ξ k ω)) =
      ψ ∘ fun ω k ↦ ξS (σ k) ω := by
    funext ω
    simp only [Function.comp_apply, ψ, ξS, σ, Equiv.swap_apply_left,
      Equiv.sum_comp (Equiv.swap i j) fun k ↦ ξ k ω]
  rw [hj]
  exact hid.comp hψ

/-- *In an exchangeable family each coordinate conditions to the sample mean.* Let {lean}`ξ` be a
finite exchangeable family of strongly measurable random variables with values in a real normed
space, with sample mean $`M = (\operatorname{card} \iota)^{-1} \sum_k \xi k`. If one coordinate
{lean}`ξ i₀` is σ-integrable with respect to $`\sigma(M)`, then every coordinate {lean}`ξ j` is
σ-integrable with respect to $`\sigma(M)` and {lean}`M` is a relative conditional expectation of
{lean}`ξ j` given $`\sigma(M)`.
-/
theorem ExchangeableFamily.isRelativeCondExp_sampleMean [IsFiniteMeasure μ] {M : Ω → E}
    {hm : mE.comap M ≤ mΩ} (h : ExchangeableFamily μ ξ) (hξ : ∀ i, StronglyMeasurable (ξ i))
    (hMξ : M = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ξ i) {i₀ : ι}
    (hi₀ : SigmaIntegrable (mE.comap M) (ξ i₀) μ) (j : ι) :
    SigmaIntegrable (mE.comap M) (ξ j) μ ∧ IsRelativeCondExp hm μ (ξ j) M := by
  have hM : M = fun ω ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ k, ξ k ω := by
    rw [hMξ]
    ext ω
    simp only [Pi.smul_apply, Finset.sum_apply]
  have hMm : StronglyMeasurable M := by
    rw [hMξ]
    exact (Finset.stronglyMeasurable_sum _ fun i _ ↦ hξ i).const_smul _
  refine TauCeti.isRelativeCondExp_sampleMean hMm.aestronglyMeasurable hMξ (fun k ↦ ?_) hi₀ j
  rw [hM]
  exact h.identDistrib_prod_sampleMean hξ k i₀

/-- *In an i.i.d. family each coordinate conditions to the sample mean.* Let {lean}`ξ` be a finite
family of independent, identically distributed, strongly measurable random variables with values in
a real normed space, with sample mean $`M = (\operatorname{card} \iota)^{-1} \sum_k \xi k`. If one
coordinate {lean}`ξ i₀` is σ-integrable with respect to $`\sigma(M)`, then every coordinate
{lean}`ξ j` is σ-integrable with respect to $`\sigma(M)` and {lean}`M` is a relative conditional
expectation of {lean}`ξ j` given $`\sigma(M)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.isRelativeCondExp_sampleMean {M : Ω → E}
    {hm : mE.comap M ≤ mΩ} (hind : iIndepFun ξ μ) {i₀ : ι}
    (hident : ∀ i, IdentDistrib (ξ i) (ξ i₀) μ μ) (hξ : ∀ i, StronglyMeasurable (ξ i))
    (hMξ : M = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ξ i)
    (hi₀ : SigmaIntegrable (mE.comap M) (ξ i₀) μ) (j : ι) :
    SigmaIntegrable (mE.comap M) (ξ j) μ ∧ IsRelativeCondExp hm μ (ξ j) M :=
  have := hind.isProbabilityMeasure
  (MixedIID.of_iIndepFun_identDistrib_at i₀ hind hident).exchangeableFamily
    |>.isRelativeCondExp_sampleMean hξ hMξ hi₀ j

end TauCeti.Probability
