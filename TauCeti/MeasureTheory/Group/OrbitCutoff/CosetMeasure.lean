/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Coset measures from orbit cutoffs

$`\operatorname{cosetMeasure}(\mu, \nu, i)` is $`\mu` weighted on $`G` by a cutoff for the left
translation action through $`i`. The quotient interpretation concerns left $`i(H)`-invariant
integrands: the cutoff must be normalized for $`\nu`, with the measurability and measure invariance
hypotheses of the orbit-cutoff integration theorems.

For a closed embedding $`i` of second-countable locally compact groups, with $`G` Hausdorff and both
measurable spaces Borel, {forward}`MeasureTheory.Measure.measurePreserving_cosetMeasure` unfolds
$`\operatorname{cosetMeasure}(\mu, \nu, i) \times \nu` to $`\mu` under
$`(g, a) \mapsto i(a) \cdot g`. Here $`\mu` and $`\nu` are left Haar measures and $`\nu` is also
right invariant.

## References

* N. Bourbaki, _Intégration_, chapitre VII, Hermann, 1963.

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), the file src/Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean (the source's coset measure
definition).
-/

public section

open MeasureTheory Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {G H : Type*} [Group G] [MeasurableSpace G] [Group H] [MeasurableSpace H]

/-- The cutoff-weighted measure on {lean}`G` for the action of {lean}`H` by left translation through
{lean}`i`, using {lean}`μ` on {lean}`G` and {lean}`ν` on {lean}`H`. It represents quotient integrals
of invariant functions under the orbit-cutoff and measure hypotheses, not for arbitrary inputs. -/
noncomputable def cosetMeasure (μ : Measure G) (ν : Measure H) (i : H →* G) : Measure G :=
  letI := MulAction.compHom G i
  ν.cutoffMeasure μ

/-- The measure {lean}`μ.cosetMeasure ν i` is
{lean}`letI := MulAction.compHom G i; ν.cutoffMeasure μ` for the action of {lean}`H` on {lean}`G` by
left translation through {lean}`i`. -/
theorem cosetMeasure_def (μ : Measure G) (ν : Measure H) (i : H →* G) :
    μ.cosetMeasure ν i = letI := MulAction.compHom G i; ν.cutoffMeasure μ :=
  (rfl)

/-- The coset measure of the zero measure is zero. -/
@[simp]
theorem cosetMeasure_zero (ν : Measure H) (i : H →* G) : (0 : Measure G).cosetMeasure ν i = 0 := by
  let := MulAction.compHom G i
  rw [cosetMeasure_def, cutoffMeasure_zero]

/-- The coset measure is additive in the measure on {lean}`G`. -/
theorem cosetMeasure_add (μ μ' : Measure G) (ν : Measure H) (i : H →* G) :
    (μ + μ').cosetMeasure ν i = μ.cosetMeasure ν i + μ'.cosetMeasure ν i := by
  let := MulAction.compHom G i
  rw [cosetMeasure_def, cosetMeasure_def, cosetMeasure_def, cutoffMeasure_add]

/-- The coset measure commutes with scaling the measure on {lean}`G`. -/
theorem cosetMeasure_smul (c : ℝ≥0∞) (μ : Measure G) (ν : Measure H) (i : H →* G) :
    (c • μ).cosetMeasure ν i = c • μ.cosetMeasure ν i := by
  let := MulAction.compHom G i
  rw [cosetMeasure_def, cosetMeasure_def, cutoffMeasure_smul]

instance (μ : Measure G) [SFinite μ] (ν : Measure H) (i : H →* G) :
    SFinite (μ.cosetMeasure ν i) := by
  let := MulAction.compHom G i
  rw [cosetMeasure_def]
  infer_instance

/-- *Unfolding along a closed subgroup.* For a closed embedding $`i : H \to G`, a left Haar measure
{lean}`μ` on {lean}`G` and a left Haar measure {lean}`ν` on {lean}`H` that is also right invariant,
the map $`(g, a) \mapsto i(a) g` carries {lean}`(μ.cosetMeasure ν i).prod ν` to {lean}`μ`. -/
theorem measurePreserving_cosetMeasure [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [BorelSpace H] (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    [ν.IsMulRightInvariant] {i : H →* G} (hi : IsClosedEmbedding i) :
    MeasurePreserving (fun p : G × H ↦ i p.2 * p.1) ((μ.cosetMeasure ν i).prod ν) μ := by
  -- `μ.cosetMeasure ν i` is the cutoff measure of the proper action of `H` through `i`, and
  -- `h • g` is `i h * g` for this action.
  let := MulAction.compHom G i
  have : SMulInvariantMeasure H G μ := ⟨by simp [MulAction.compHom_smul_def]⟩
  have : MeasurableSMul₂ H G :=
    ⟨((hi.continuous.comp continuous_fst).mul continuous_snd).measurable⟩
  have : ProperSMul H G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  have : ν.IsInvInvariant := isInvInvariant_of_isMulRightInvariant ν
  rw [cosetMeasure_def]
  exact measurePreserving_cutoffMeasure

end MeasureTheory.Measure
