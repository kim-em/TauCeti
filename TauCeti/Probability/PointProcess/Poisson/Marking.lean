/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.PointProcess.Marking.Optional
public import TauCeti.Probability.PointProcess.Poisson.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.LocallyFinite
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import scripts.DocRoles

set_option doc.verso true

/-!
# The Poisson Marking Theorem

Attaching mutually independent marks with location-dependent Markov kernel
$`\kappa : \operatorname{Kernel}(X, E)` to the occurrences of a Poisson random measure $`N` with
intensity $`\Lambda` yields a Poisson random measure on $`X \times E` with composition-product
intensity $`\Lambda \otimes_m \kappa`, whose ground projection recovers $`N` almost surely.

Two levels of generality are provided:

* Given a measurable optional occurrence enumeration
  $`e : \Omega \to \iota \to \operatorname{Option}(X)` representing $`N` almost everywhere,
  {forward (full := TauCeti.Probability.IsPoissonRandomMeasure.compProd_optionalTupleMarking)}`IsPoissonRandomMeasure.compProd_optionalTupleMarking`
  constructs the marked Poisson random measure directly on
  $`P \otimes_m \operatorname{comap}(\operatorname{optionalTupleMarking}(\kappa, \iota), e)` (the
  pullback along $`e`, measurable by he, of the optional-tuple marking kernel of $`\kappa` indexed
  by $`\iota`) for any s-finite intensity $`\Lambda` on an arbitrary measurable space $`X`, with no
  standard Borel or simplicity assumption.
* On a standard Borel ground space $`X` with σ-finite intensity $`\Lambda`,
  {forward (full := TauCeti.Probability.IsPoissonRandomMeasure.exists_isMarkovKernel_marking)}`IsPoissonRandomMeasure.exists_isMarkovKernel_marking`
  constructs a realization-level Markov kernel
  $`\eta : \operatorname{Kernel}(\operatorname{Measure}(X), \operatorname{Measure}(X \times E))`
  (without assuming an enumeration in advance) by combining almost-sure integrality and measurable
  occurrence enumeration on the spanning sets of $`\Lambda`, applied to $`(\Omega, P)` via
  $`P \otimes_m \operatorname{comap}(\eta, N)` (the pullback of $`\eta` along $`N`, measurable by
  hN). Atomic intensities and repeated occurrences at one location are allowed.

## References

* G. Last and M. Penrose, _Lectures on the Poisson Process_, Cambridge University Press,
  2018, Chapter 5, Theorem 5.6 (Marking Theorem).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

section Enumeration

variable {Ω X E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
  [Countable ι] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- *Enumeration-relative Poisson Marking Theorem.* Independently marking an almost-everywhere
optional occurrence enumeration of a Poisson random measure with s-finite intensity {lean}`Λ` by a
Markov kernel {lean}`κ` produces a Poisson random measure with intensity {lean}`Λ ⊗ₘ κ`. Neither
standard Borel structure on {lean}`X` nor simplicity of {lean}`N` is required. -/
theorem IsPoissonRandomMeasure.compProd_optionalTupleMarking [SFinite Λ]
    (hN : IsPoissonRandomMeasure P N Λ) (κ : Kernel X E) [IsMarkovKernel κ]
    {e : Ω → ι → Option X} (he : Measurable e)
    (hae : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i ↦ (e ω i).elim 0 Measure.dirac)) :
    IsPoissonRandomMeasure (P ⊗ₘ (κ.optionalTupleMarking ι).comap e he) Prod.snd (Λ ⊗ₘ κ) := by
  let := hN.isProbabilityMeasure
  refine isPoissonRandomMeasure_of_laplaceFunctional measurable_snd fun f hf ↦ ?_
  rw [Measure.laplaceFunctional_def, Measure.lintegral_compProd (by fun_prop)]
  simp_rw [Kernel.comap_apply,
    Kernel.lintegral_expNeg_optionalTupleMarking_eq_expNeg_lintegral κ _ hf]
  rw [lintegral_congr_ae (hae.mono fun ω hω ↦ by rw [← hω]),
    ← Measure.laplaceFunctional_def, hN.laplaceFunctional_eq_expNeg (by fun_prop),
    Measure.lintegral_compProd (by fun_prop)]
  congr 2
  refine lintegral_congr fun a ↦ ?_
  have hle := lintegral_coe_expNeg_le_one (μ := κ a) fun b ↦ f (a, b)
  rw [ENNReal.coe_expNeg_toENNReal_neg_log hle,
    lintegral_sub (by fun_prop) (hle.trans_lt ENNReal.one_lt_top).ne
      (ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)),
    lintegral_const, measure_univ, one_mul]

/-- Marginal form of {name}`IsPoissonRandomMeasure.compProd_optionalTupleMarking`: the mixture of
marked laws over {lean}`P` along an almost-everywhere measurable optional enumeration is a canonical
Poisson random measure on {lean}`Measure (X × E)` with intensity {lean}`Λ ⊗ₘ κ`. -/
theorem IsPoissonRandomMeasure.bind_optionalTupleMarking [SFinite Λ]
    (hN : IsPoissonRandomMeasure P N Λ) (κ : Kernel X E) [IsMarkovKernel κ]
    {e : Ω → ι → Option X} (he : AEMeasurable e P)
    (hae : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i ↦ (e ω i).elim 0 Measure.dirac)) :
    IsPoissonRandomMeasure (P.bind fun ω ↦ κ.optionalTupleMarking ι (e ω)) id (Λ ⊗ₘ κ) := by
  let := hN.isProbabilityMeasure
  have hbind : (P.bind fun ω ↦ κ.optionalTupleMarking ι (e ω)) =
      P.bind fun ω ↦ κ.optionalTupleMarking ι (he.mk e ω) :=
    Measure.bind_congr_right (he.ae_eq_mk.mono fun _ hω ↦ congrArg (κ.optionalTupleMarking ι) hω)
  rw [hbind]
  let η := (κ.optionalTupleMarking ι).comap (he.mk e) he.measurable_mk
  have hmap : (P ⊗ₘ η).map Prod.snd = P.bind (fun ω ↦ κ.optionalTupleMarking ι (he.mk e ω)) := by
    rw [← Measure.snd, Measure.snd_compProd]
    simp only [η, Kernel.coe_comap, Function.comp_def]
  have hae' : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i ↦ (he.mk e ω i).elim 0 Measure.dirac) := by
    filter_upwards [hae, he.ae_eq_mk] with ω hω hmk
    simpa only [← hmk] using hω
  exact (hN.compProd_optionalTupleMarking κ he.measurable_mk hae').of_identDistrib measurable_id
    ⟨measurable_snd.aemeasurable, measurable_id.aemeasurable, by rw [Measure.map_id, hmap]⟩

/-- On a countably generated ground space with σ-finite intensity {lean}`Λ`, projecting an
optional-tuple marked realization onto the first coordinate recovers the entire ground realization
$`N(z_1)`, with $`z_1` the first component of $`z`, almost surely. -/
theorem IsPoissonRandomMeasure.ae_map_fst_compProd_optionalTupleMarking
    [MeasurableSpace.CountablyGenerated X] [SigmaFinite Λ]
    (hN : IsPoissonRandomMeasure P N Λ) (κ : Kernel X E) [IsMarkovKernel κ]
    {e : Ω → ι → Option X} (he : Measurable e)
    (hae : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i ↦ (e ω i).elim 0 Measure.dirac)) :
    ∀ᵐ z ∂(P ⊗ₘ (κ.optionalTupleMarking ι).comap e he), z.2.map Prod.fst = N z.1 :=
  κ.ae_map_fst_compProd_optionalTupleMarking he hae (measurableSet_spanningSets Λ)
    (iUnion_spanningSets Λ) hN.ae_ne_top_spanningSets

end Enumeration

section StandardBorel

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace E] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]

/-- *The Poisson Marking Theorem* (Last–Penrose, Theorem 5.6). For any Poisson random measure
{lean}`N` with σ-finite intensity {lean}`Λ` on a standard Borel space {lean}`X` and any Markov
kernel {lean}`κ : Kernel X E`, there exists a realization-level Markov kernel
$`\eta : \operatorname{Kernel}(\operatorname{Measure}(X), \operatorname{Measure}(X \times E))` such
that under $`P \otimes_{\mathrm{m}} (\eta \circ N)`, the second coordinate is a Poisson random
measure with intensity {lean}`Λ ⊗ₘ κ` whose ground projection almost surely equals {lean}`N`.
Because $`\eta` acts on {lean}`Measure X` alone, the marked realization is conditionally
independent of {lean}`Ω` given {lean}`N`. Atomic intensities and multiple occurrences at one
location are allowed. -/
theorem IsPoissonRandomMeasure.exists_isMarkovKernel_marking
    (hN : IsPoissonRandomMeasure P N Λ) (κ : Kernel X E) [IsMarkovKernel κ] :
    ∃ η : Kernel (Measure X) (Measure (X × E)),
      IsMarkovKernel η ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) Prod.snd (Λ ⊗ₘ κ) ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), z.2.map Prod.fst = N z.1 := by
  have hN' : IsPoissonRandomMeasure (P.map N) id Λ :=
    hN.of_identDistrib measurable_id
      ⟨hN.measurable.aemeasurable, measurable_id.aemeasurable, Measure.map_id.symm⟩
  obtain ⟨e, he, hae⟩ := measurable_id.aemeasurable.exists_ae_occurrence_enumeration_of_cover
    hN'.ae_isIntegerValued (spanningSets Λ) (measurableSet_spanningSets Λ) (iUnion_spanningSets Λ)
    hN'.ae_ne_top_spanningSets
  have haeN : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i ↦ (e (N ω) i).elim 0 Measure.dirac) :=
    ae_of_ae_map hN.measurable.aemeasurable hae
  refine ⟨(κ.optionalTupleMarking ℕ).comap e he, inferInstance, ?_, ?_⟩
  · rw [← Kernel.comap_comp_right]
    exact hN.compProd_optionalTupleMarking κ (he.comp hN.measurable) haeN
  · rw [← Kernel.comap_comp_right]
    exact hN.ae_map_fst_compProd_optionalTupleMarking κ (he.comp hN.measurable) haeN

/-- Independent i.i.d. marking specialization of
{name}`IsPoissonRandomMeasure.exists_isMarkovKernel_marking`: attaching independent marks with
common probability law {lean}`Q` via a realization-level Markov kernel produces a Poisson random
measure with product intensity {lean}`Λ.prod Q` whose ground projection recovers {lean}`N` almost
surely. -/
theorem IsPoissonRandomMeasure.exists_isMarkovKernel_marking_prod
    (hN : IsPoissonRandomMeasure P N Λ) (Q : Measure E) [IsProbabilityMeasure Q] :
    ∃ η : Kernel (Measure X) (Measure (X × E)),
      IsMarkovKernel η ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) Prod.snd (Λ.prod Q) ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), z.2.map Prod.fst = N z.1 := by
  let := hN.isProbabilityMeasure
  obtain ⟨η, hη, hP, hproj⟩ := hN.exists_isMarkovKernel_marking (Kernel.const X Q)
  rw [Measure.compProd_const] at hP
  exact ⟨η, hη, hP, hproj⟩

end StandardBorel

end TauCeti.Probability
