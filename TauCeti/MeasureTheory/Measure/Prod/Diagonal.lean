/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.Measure.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagonal is null when a factor gives no mass to points

If the second factor $`\nu` of a product measure {name}`MeasureTheory.Measure.prod` μ ν gives no
mass to points, then almost every pair has distinct coordinates
({forward}`MeasureTheory.Measure.ae_fst_ne_snd_prod`). This is the diagonal case of
{name}`MeasureTheory.Measure.prod_graph_eq_zero`; no sigma-finiteness is needed. The same holds for
products of probability measures ({forward}`MeasureTheory.ProbabilityMeasure.ae_fst_ne_snd_prod`).
Consequently, random variables $`U` and $`V` placed on the independent coordinates of
{name}`MeasureTheory.Measure.prod` P Q agree only on a null set when the law of $`V` gives no mass
to points ({forward}`ProbabilityTheory.HasLaw.prod_setOf_eq_eq_zero`).
-/

public section

namespace MeasureTheory.Measure

/-- *The diagonal is null.* Under a product measure whose second factor gives no mass to
points, almost every pair has distinct coordinates. No sigma-finiteness assumption is needed. -/
theorem ae_fst_ne_snd_prod {α : Type*} [MeasurableSpace α] [MeasurableEq α] (μ ν : Measure α)
    [NullSingletonClass ν] : ∀ᵐ z ∂μ.prod ν, z.1 ≠ z.2 :=
  (measure_eq_zero_iff_ae_notMem.1 (prod_graph_eq_zero (μ := μ) (ν := ν) measurable_id)).mono
    fun _ hz h ↦ hz h.symm

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

/-- *The diagonal is null* for a product of probability measures whose second factor gives no
mass to points. -/
theorem ae_fst_ne_snd_prod {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (μ ν : ProbabilityMeasure α) [NullSingletonClass (ν : Measure α)] :
    ∀ᵐ z ∂(μ.prod ν : Measure (α × α)), z.1 ≠ z.2 := by
  rw [toMeasure_prod]
  exact Measure.ae_fst_ne_snd_prod _ _

end MeasureTheory.ProbabilityMeasure

namespace ProbabilityTheory.HasLaw

open MeasureTheory

/-- *Independent random variables almost surely differ when one law gives no mass to points.* If
{lean}`U` is almost everywhere measurable under {lean}`P` and the law {lean}`ν` of {lean}`V` under
{lean}`Q` gives no mass to points, then {lean}`U ∘ Prod.fst` and {lean}`V ∘ Prod.snd` agree only on
a {lean}`P.prod Q`-null set. In particular two independent copies of such a {lean}`U` on
{lean}`P.prod P` agree only on a null set. No s-finiteness is needed: if {lean}`Q` is not s-finite,
then {lean}`P.prod Q = 0`. -/
theorem prod_setOf_eq_eq_zero {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableEq α] {P : Measure Ω} {Q : Measure Ω'} {U : Ω → α}
    {V : Ω' → α} {ν : Measure α} [NullSingletonClass ν] (hU : AEMeasurable U P)
    (hV : HasLaw V ν Q) : (P.prod Q) {z | U z.1 = V z.2} = 0 := by
  by_cases hQ : SFinite Q
  swap
  · simp [Measure.prod_eq_zero_of_not_sfinite hQ]
  have hset : {z : Ω × Ω' | U z.1 = V z.2} = Prod.map U V ⁻¹' Set.diagonal α := by
    ext z
    simp [Set.mem_diagonal_iff]
  rw [hset, ← Measure.map_apply_of_aemeasurable (hU.prodMap hV.aemeasurable)
    measurableSet_diagonal, ← Measure.map_prod_map_of_aemeasurable P Q hU hV.aemeasurable,
    hV.map_eq]
  exact measure_eq_zero_iff_ae_notMem.2
    ((Measure.ae_fst_ne_snd_prod _ ν).mono fun _ hz h ↦ hz (Set.mem_diagonal_iff.1 h))

end ProbabilityTheory.HasLaw
