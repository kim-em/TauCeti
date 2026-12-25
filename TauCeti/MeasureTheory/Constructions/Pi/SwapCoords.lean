/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import scripts.DocRoles

set_option doc.verso true

/-!
# Exchanging coordinates between two samples of a product measure

For $`\delta : \iota \to \operatorname{Bool}`, {forward_lean}`TauCeti.swapCoords δ` exchanges the
coordinates $`p_1(k)` and $`p_2(k)` of a pair $`p` of families for the indices $`k` with
$`\delta(k) = \operatorname{false}`. It is a measurable involution
({forward}`TauCeti.swapCoordsEquiv`), and it preserves
$`\operatorname{Measure.pi}(\mu) \otimes \operatorname{Measure.pi}(\mu)`
({forward}`TauCeti.measurePreserving_swapCoordsEquiv`): exchanging any chosen set of coordinates
between two independent samples of a finite product measure does not change the law of the pair.
-/

public section

open MeasureTheory

namespace TauCeti

variable {ι E : Type*}

/-- Exchange the coordinates $`p_1(k)` and $`p_2(k)` of a pair {lean}`p` of families for the indices
$`k` with $`\delta(k) = \operatorname{false}`, and keep them for the indices with
$`\delta(k) = \operatorname{true}`. -/
def swapCoords (δ : ι → Bool) (p : (ι → E) × (ι → E)) : (ι → E) × (ι → E) :=
  (fun k ↦ if δ k then p.1 k else p.2 k, fun k ↦ if δ k then p.2 k else p.1 k)

/-- The first family of {lean}`swapCoords δ p` takes {lean}`p.1 k` where {lean}`δ k` holds and
{lean}`p.2 k` elsewhere. -/
@[simp]
theorem swapCoords_fst (δ : ι → Bool) (p : (ι → E) × (ι → E)) (k : ι) :
    (swapCoords δ p).1 k = if δ k then p.1 k else p.2 k :=
  (rfl)

/-- The second family of {lean}`swapCoords δ p` takes {lean}`p.2 k` where {lean}`δ k` holds and
{lean}`p.1 k` elsewhere. -/
@[simp]
theorem swapCoords_snd (δ : ι → Bool) (p : (ι → E) × (ι → E)) (k : ι) :
    (swapCoords δ p).2 k = if δ k then p.2 k else p.1 k :=
  (rfl)

theorem involutive_swapCoords (δ : ι → Bool) : Function.Involutive (swapCoords (E := E) δ) :=
  fun _ ↦ by ext k <;> cases h : δ k <;> simp [h]

theorem measurable_swapCoords [MeasurableSpace E] (δ : ι → Bool) :
    Measurable (swapCoords (E := E) δ) := by
  refine (Measurable.of_eval fun k ↦ ?_).prodMk (Measurable.of_eval fun k ↦ ?_) <;> cases δ k <;>
    exact (measurable_pi_apply k).comp (by first | exact measurable_fst | exact measurable_snd)

/-- {lean}`swapCoords δ` as a measurable involution of $`(\iota \to E) \times (\iota \to E)`. -/
noncomputable def swapCoordsEquiv [MeasurableSpace E] (δ : ι → Bool) :
    ((ι → E) × (ι → E)) ≃ᵐ ((ι → E) × (ι → E)) :=
  MeasurableEquiv.ofInvolutive (swapCoords δ) (involutive_swapCoords δ) (measurable_swapCoords δ)

/-- The measurable equivalence {lean}`swapCoordsEquiv (E := E) δ` applies {lean}`swapCoords δ`. -/
@[simp]
theorem coe_swapCoordsEquiv [MeasurableSpace E] (δ : ι → Bool) :
    ⇑(swapCoordsEquiv (E := E) δ) = swapCoords δ :=
  (rfl)

/-- {lean}`swapCoordsEquiv (E := E) δ` is its own inverse. -/
@[simp]
theorem swapCoordsEquiv_symm [MeasurableSpace E] (δ : ι → Bool) :
    (swapCoordsEquiv (E := E) δ).symm = swapCoordsEquiv δ :=
  (rfl)

/-- Exchanging any chosen set of coordinates between two independent samples of a finite product
measure preserves the law of the pair: {lean}`swapCoordsEquiv (E := E) δ` preserves
{lean}`(Measure.pi μ).prod (Measure.pi μ)`. -/
theorem measurePreserving_swapCoordsEquiv [MeasurableSpace E] [Fintype ι] (μ : ι → Measure E)
    [∀ k, SigmaFinite (μ k)] (δ : ι → Bool) :
    MeasurePreserving (swapCoordsEquiv (E := E) δ)
      ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow E E ι
  have he := measurePreserving_arrowProdEquivProdArrow E E ι μ μ
  let step : ι → E × E → E × E := fun k p ↦ if δ k then p else p.swap
  have hstep_meas (k : ι) : Measurable (step k) := by
    cases h : δ k <;> simpa [step, h] using (by first | exact measurable_swap | exact measurable_id)
  have hstep_map (k : ι) : ((μ k).prod (μ k)).map (step k) = (μ k).prod (μ k) := by
    cases h : δ k <;> [simpa [step, h] using Measure.prod_swap; simp [step, h]]
  have hpi : MeasurePreserving (fun h k ↦ step k (h k))
      (Measure.pi fun k ↦ (μ k).prod (μ k)) (Measure.pi fun k ↦ (μ k).prod (μ k)) := by
    refine ⟨Measurable.of_eval fun k ↦ (hstep_meas k).comp (measurable_pi_apply k), ?_⟩
    have (k : ι) : SigmaFinite (((μ k).prod (μ k)).map (step k)) :=
      (hstep_map k).symm ▸ inferInstance
    rw [Measure.pi_map_pi fun k ↦ (hstep_meas k).aemeasurable]; simp only [hstep_map]
  have hcomp : (swapCoordsEquiv (E := E) δ : ((ι → E) × (ι → E)) → ((ι → E) × (ι → E))) =
      e ∘ (fun h k ↦ step k (h k)) ∘ e.symm := by
    ext ⟨_, _⟩ k <;> cases h : δ k <;> simp [h, e, step]
  exact ⟨(swapCoordsEquiv δ).measurable, hcomp ▸ (he.comp (hpi.comp he.symm)).map_eq⟩

end TauCeti
