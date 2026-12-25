/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Specification
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cylinder
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Action
public import Mathlib.MeasureTheory.Measure.Prokhorov
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak closedness of the Gibbs measures of a quasilocal specification

Let $`X` be a subshift of configurations $`I \to S` over a countable index set and a countable
alphabet $`S` with its discrete topology and discrete σ-algebra, so that $`X` is a metrisable Borel
space ({name}`TauCeti.Subshift.instPseudoMetrizableSpace`). When $`S` is finite, $`X` is moreover
compact ({name}`TauCeti.Subshift.instCompactSpace`), and so is the space of probability measures on
$`X` with the weak topology.

A specification $`\gamma` on $`X` is _quasilocal_ ({name}`TauCeti.Specification.IsQuasilocal`) when
the mass $`\gamma_{\Lambda} (C | \omega)` of every cylinder event $`C` is a continuous function of
$`\omega`. For a quasilocal specification the Gibbs probability measures form a weakly closed set,
compact for a finite alphabet ({forward}`TauCeti.Specification.isClosed_setOf_isGibbs`,
{forward}`TauCeti.Specification.isCompact_setOf_isGibbs`); so does the set of solutions of a single
DLR equation on a cylinder event
({forward}`TauCeti.Specification.isClosed_setOf_lintegral_kernel_eq`). The invariant probability
measures on $`X` form a weakly closed set, as for every continuous action on a metrisable Borel
space ({name}`MeasureTheory.ProbabilityMeasure.isClosed_setOf_smulInvariantMeasure`), so the
invariant Gibbs measures do too
({forward}`TauCeti.Specification.isClosed_setOf_mem_gibbsInvariant`).

The _Gibbs set_ {forward}`TauCeti.Specification.gibbsSet` of a specification on any subshift is the
set of its Gibbs probability measures, as a set of {name}`MeasureTheory.ProbabilityMeasure`s
({forward}`TauCeti.Specification.mem_gibbsSet_iff`,
{forward}`TauCeti.Specification.preimage_gibbsMeasures`).

The route: a probability measure $`\mu` is Gibbs iff
$`\int \gamma_{\Lambda}(C \mid \omega)\, d\mu(\omega) = \mu(C)` for every finite $`\Lambda` and
every cylinder event $`C` ({name}`TauCeti.Specification.isGibbs_iff_forall_lintegral_eq`). Both
sides are weakly continuous in $`\mu`: the left one because $`\gamma_{\Lambda} (C | \cdot)` is a
continuous function with values in $`[0, 1]`, the right one because the trace of a cylinder event is
clopen ({name}`TauCeti.continuous_measure_preimage_cylinder`).

## References

* S. Sheffield, _Random surfaces_, Astérisque 304 (2005), Lemma 3.2.2.
* H.-O. Georgii, _Gibbs measures and phase transitions_, 2nd ed., de Gruyter (2011),
  Theorem 14.15.
* V. Gorin, _Lectures on random lozenge tilings_, Cambridge University Press (2021), Lemma 13.7.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S] [MeasurableSpace S]

namespace Specification

section GibbsSet

variable {X : Subshift Γ I S} (γ : Specification X)

/-- The _Gibbs set_ of a specification {lean}`γ`: the probability measures that are Gibbs for
{lean}`γ`. -/
def gibbsSet : Set (ProbabilityMeasure X) :=
  {μ | γ.IsGibbs (μ : Measure X)}

variable {γ}

@[simp]
theorem mem_gibbsSet_iff {μ : ProbabilityMeasure X} :
    μ ∈ γ.gibbsSet ↔ γ.IsGibbs (μ : Measure X) :=
  Iff.rfl

variable (γ) in
/-- The Gibbs set consists of the probability measures whose underlying measures are the Gibbs
probability measures {lean}`γ.gibbsMeasures`. -/
theorem preimage_gibbsMeasures :
    ((↑) : ProbabilityMeasure X → Measure X) ⁻¹' γ.gibbsMeasures = γ.gibbsSet := by
  ext μ
  simp only [mem_preimage, mem_gibbsMeasures_iff, mem_gibbsSet_iff, and_iff_right_iff_imp]
  exact fun _ ↦ inferInstance

end GibbsSet

variable {X : Subshift Γ I S} {γ : Specification X} [Countable I] [Countable S] [DiscreteTopology S]
  [DiscreteMeasurableSpace S]

/-- For a quasilocal specification,
$`\mu \mapsto \int \gamma_{\Lambda}(C \mid \omega)\, d\mu(\omega)` is weakly continuous on the
probability measures, for every measurable cylinder $`C`. -/
private theorem continuous_lintegral_kernel (hγ : γ.IsQuasilocal) (Λ : Finset I)
    {A : Set (I → S)} (hA : A ∈ measurableCylinders fun _ : I => S) :
    Continuous fun μ : ProbabilityMeasure X => ∫⁻ ω, γ.kernel Λ ω ((↑) ⁻¹' A) ∂(μ : Measure X) := by
  have hc : Continuous fun ω : X => γ.kernel Λ ω ((↑) ⁻¹' A) := by
    obtain ⟨s, t, ht, rfl⟩ := (mem_measurableCylinders A).1 hA
    exact isQuasilocal_iff.1 hγ Λ s t ht
  have hle (ω : X) : ((γ.kernel Λ ω ((↑) ⁻¹' A)).toNNReal : ℝ) ≤ 1 :=
    NNReal.coe_le_one.2 <| (ENNReal.toNNReal_mono ENNReal.one_ne_top prob_le_one).trans_eq
      ENNReal.toNNReal_one
  -- `γ_Λ (A | ·)` as a bounded continuous function with values in `[0, 1]`
  let f : X →ᵇ ℝ≥0 := .mkOfBound
    ⟨fun ω => (γ.kernel Λ ω ((↑) ⁻¹' A)).toNNReal,
      ENNReal.continuousOn_toNNReal.comp_continuous hc fun _ => measure_ne_top _ _⟩
    1 fun ω ω' => by
      rw [NNReal.dist_eq]
      exact abs_sub_le_of_nonneg_of_le (by positivity) (hle ω) (by positivity) (hle ω')
  have hf (ω : X) : (f ω : ℝ≥0∞) = γ.kernel Λ ω ((↑) ⁻¹' A) :=
    ENNReal.coe_toNNReal (measure_ne_top _ _)
  simp only [← hf]
  exact ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction f

/-- For a quasilocal specification, the probability measures satisfying the DLR equation
$`\int \gamma_{\Lambda}(C \mid \omega)\, d\mu(\omega) = \mu(C)` of one finite set {lean}`Λ` and one
measurable cylinder $`C` form a weakly closed set. -/
theorem isClosed_setOf_lintegral_kernel_eq (hγ : γ.IsQuasilocal) (Λ : Finset I)
    {A : Set (I → S)} (hA : A ∈ measurableCylinders fun _ : I => S) :
    IsClosed {μ : ProbabilityMeasure X |
      ∫⁻ ω, γ.kernel Λ ω ((↑) ⁻¹' A) ∂(μ : Measure X) = (μ : Measure X) ((↑) ⁻¹' A)} := by
  refine isClosed_eq (continuous_lintegral_kernel hγ Λ hA) ?_
  obtain ⟨s, t, -, rfl⟩ := (mem_measurableCylinders A).1 hA
  exact continuous_measure_preimage_cylinder s t

/-- *Gibbs measures are weakly closed.* For a quasilocal specification on a subshift over a
countable discrete alphabet, the Gibbs probability measures form a weakly closed set. -/
theorem isClosed_setOf_isGibbs (hγ : γ.IsQuasilocal) :
    IsClosed {μ : ProbabilityMeasure X | γ.IsGibbs (μ : Measure X)} := by
  have key : {μ : ProbabilityMeasure X | γ.IsGibbs (μ : Measure X)} =
      ⋂ (Λ : Finset I) (A ∈ measurableCylinders fun _ : I => S),
        {μ : ProbabilityMeasure X | ∫⁻ ω, γ.kernel Λ ω ((↑) ⁻¹' A) ∂(μ : Measure X) =
          (μ : Measure X) ((↑) ⁻¹' A)} := by
    ext μ
    simp only [mem_ofPred_eq, mem_iInter]
    exact isGibbs_iff_forall_lintegral_eq
  rw [key]
  exact isClosed_iInter fun Λ => isClosed_biInter fun A hA =>
    isClosed_setOf_lintegral_kernel_eq hγ Λ hA

/-- For a quasilocal specification on a subshift over a finite alphabet, the Gibbs probability
measures form a weakly compact set. -/
theorem isCompact_setOf_isGibbs [Finite S] (hγ : γ.IsQuasilocal) :
    IsCompact {μ : ProbabilityMeasure X | γ.IsGibbs (μ : Measure X)} :=
  (isClosed_setOf_isGibbs hγ).isCompact

/-- For a quasilocal specification on a subshift over a countable discrete alphabet, the invariant
Gibbs measures $`\mathcal{G}_{\mathrm{inv}}(\gamma)` form a weakly closed set. -/
theorem isClosed_setOf_mem_gibbsInvariant (hγ : γ.IsQuasilocal) :
    IsClosed {μ : ProbabilityMeasure X | (μ : Measure X) ∈ γ.gibbsInvariant} := by
  have key : {μ : ProbabilityMeasure X | (μ : Measure X) ∈ γ.gibbsInvariant} =
      {μ : ProbabilityMeasure X | SMulInvariantMeasure Γ X μ} ∩
        {μ | γ.IsGibbs (μ : Measure X)} := by
    ext μ
    simp only [mem_gibbsInvariant_iff, mem_invariantMeasuresOfMeasureUnivEq_iff, measure_univ,
      and_true, mem_inter_iff, mem_ofPred_eq]
  rw [key]
  exact ProbabilityMeasure.isClosed_setOf_smulInvariantMeasure.inter (isClosed_setOf_isGibbs hγ)

/-- For a quasilocal specification on a subshift over a finite alphabet, the invariant Gibbs
measures $`\mathcal{G}_{\mathrm{inv}}(\gamma)` form a weakly compact set. -/
theorem isCompact_setOf_mem_gibbsInvariant [Finite S] (hγ : γ.IsQuasilocal) :
    IsCompact {μ : ProbabilityMeasure X | (μ : Measure X) ∈ γ.gibbsInvariant} :=
  (isClosed_setOf_mem_gibbsInvariant hγ).isCompact

end Specification

end TauCeti
