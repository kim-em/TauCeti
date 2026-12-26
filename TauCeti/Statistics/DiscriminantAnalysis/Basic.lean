/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import scripts.DocRoles

set_option doc.verso true

/-!
# Labelled two-class models

{forward (full := TauCeti.Statistics.DiscriminantAnalysis.classModel)}`classModel` applied to $`p`
and $`Q` models the joint law of a feature and its Boolean class label, with prior $`p` on
{name}`true` and class-conditional measures $`Q`. When the class measures are probabilities,
{forward (full := TauCeti.Statistics.DiscriminantAnalysis.map_fst_classModel)}`map_fst_classModel`
gives the feature marginal against which to integrate a posterior probability of {name}`true`, and
{forward (full := TauCeti.Statistics.DiscriminantAnalysis.classModel_prod_true)}`classModel_prod_true`
gives the mass that integral must match on each measurable feature set.

The construction uses {name}`MeasureTheory.Measure.map` to attach labels before mixing the measures.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Statistics.DiscriminantAnalysis

variable {X : Type*} [MeasurableSpace X]

/-- The labelled measure for prior {lean}`p` and class measures {lean}`Q`: the {name}`true` class is
weighted by {lean}`p` and the {name}`false` class by $`1 - p`. The class measures need not be
normalized. -/
noncomputable def classModel (p : unitInterval) (Q : Bool → Measure X) : Measure (X × Bool) :=
  unitInterval.toNNReal p • (Q true).map (fun x ↦ (x, true)) +
    unitInterval.toNNReal (unitInterval.symm p) • (Q false).map (fun x ↦ (x, false))

/-- The labelled model is the prior-weighted sum of the two labelled pushforwards. -/
theorem classModel_eq_add (p : unitInterval) (Q : Bool → Measure X) :
    classModel p Q =
      unitInterval.toNNReal p • (Q true).map (fun x ↦ (x, true)) +
        unitInterval.toNNReal (unitInterval.symm p) • (Q false).map (fun x ↦ (x, false)) := by
  rw [classModel]

/-- The mass of a set in the labelled model is the weighted sum of its two class sections,
without a measurability assumption on the set. -/
@[simp low]
theorem classModel_apply (p : unitInterval) (Q : Bool → Measure X) (s : Set (X × Bool)) :
    classModel p Q s =
      (unitInterval.toNNReal p : ℝ≥0∞) * Q true ((fun x ↦ (x, true)) ⁻¹' s) +
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) *
          Q false ((fun x ↦ (x, false)) ⁻¹' s) := by
  simp only [classModel_eq_add, add_apply, Measure.coe_nnreal_smul_apply,
    (measurableEmbedding_prod_mk_right true).map_apply,
    (measurableEmbedding_prod_mk_right false).map_apply]

/-- The feature marginal of {lean}`classModel p Q` is the mixture of {lean}`Q true` and
{lean}`Q false` with weights {lean}`p` and $`1 - p`. -/
@[simp]
theorem map_fst_classModel (p : unitInterval) (Q : Bool → Measure X) :
    (classModel p Q).map Prod.fst =
      unitInterval.toNNReal p • Q true + unitInterval.toNNReal (unitInterval.symm p) • Q false := by
  have hfst : Measurable (Prod.fst : X × Bool → X) := measurable_fst
  have hlabel (b : Bool) : Measurable (fun x : X ↦ (x, b)) :=
    (measurableEmbedding_prod_mk_right b).measurable
  rw [classModel_eq_add]
  simp only [Measure.map_add _ _ hfst, Measure.map_smul _ hfst.aemeasurable,
    Measure.map_map hfst (hlabel _), Function.comp_def, Measure.map_id']

/-- Finite class measures give a finite labelled model. -/
instance isFiniteMeasure_classModel (p : unitInterval) (Q : Bool → Measure X)
    [∀ b, IsFiniteMeasure (Q b)] : IsFiniteMeasure (classModel p Q) := by
  apply (Measure.isFiniteMeasure_map_iff (f := Prod.fst) measurable_fst.aemeasurable).mp
  rw [map_fst_classModel]
  infer_instance

/-- Probability class measures give a probability labelled model. -/
instance isProbabilityMeasure_classModel (p : unitInterval) (Q : Bool → Measure X)
    [∀ b, IsProbabilityMeasure (Q b)] : IsProbabilityMeasure (classModel p Q) where
  measure_univ := by
    simp only [classModel_apply, Set.preimage_univ, measure_univ, mul_one,
      ← ENNReal.coe_add, unitInterval.toNNReal_add_toNNReal_symm, ENNReal.coe_one]

/-- In {lean}`classModel p Q`, the mass of the features in {lean}`A` labelled {name}`true` is
{lean}`p` times the mass of {lean}`A` under {lean}`Q true`, even when {lean}`A` is not measurable.
-/
@[simp]
theorem classModel_prod_true (p : unitInterval) (Q : Bool → Measure X) (A : Set X) :
    classModel p Q (A ×ˢ ({true} : Set Bool)) = (unitInterval.toNNReal p : ℝ≥0∞) * Q true A := by
  have htrue : true ∈ ({true} : Set Bool) := Set.mem_singleton _
  have hfalse : false ∉ ({true} : Set Bool) := by simp
  rw [classModel_apply]
  simp only [Set.mk_preimage_prod_left htrue,
    Set.mk_preimage_prod_left_eq_empty hfalse, measure_empty, mul_zero, add_zero]

end TauCeti.Statistics.DiscriminantAnalysis
