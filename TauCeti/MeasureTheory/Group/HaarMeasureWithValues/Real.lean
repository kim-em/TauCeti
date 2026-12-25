/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Real-valued Haar measures from Haar measures

A left-invariant measure $`m` on a topological group $`G` that is finite on compact sets restricts
to an $`\mathbb{R}`-valued Haar measure on the compact open subsets of $`G`,
$`K \mapsto m(K) \in \mathbb{R}` ({forward}`TauCeti.HaarMeasureWithValues.ofMeasure`). By uniqueness
of ring-valued Haar measures, when $`m` is a Haar measure and $`U_0` is a compact open subgroup, the
$`\mathbb{R}`-valued Haar measure normalised on $`U_0` is $`K \mapsto m(K) / m(U_0)`
({forward}`TauCeti.HaarMeasureWithValues.normalized_real_apply`). So the volumes of compact open
sets defined over an arbitrary coefficient ring agree over $`\mathbb{R}` with the ones given by
Mathlib's Haar measure, for instance
{name (scope := "Mathlib.MeasureTheory.Measure.Haar.Basic")}`MeasureTheory.Measure.haar`.
-/

public section

open MeasureTheory TopologicalSpace
open scoped Pointwise

namespace TauCeti.HaarMeasureWithValues

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

/-- The $`\mathbb{R}`-valued Haar measure {lean}`fun K => m.real K` on the compact open subsets of
{lean}`G` defined by a left-invariant measure {lean}`m` that is finite on compact sets. -/
noncomputable def ofMeasure (m : Measure G) [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m] :
    HaarMeasureWithValues ℝ G where
  toFun K := m.real K
  map_bot' := by simp [Measure.real]
  map_sup' K L h := measureReal_union₀ L.isOpen.measurableSet.nullMeasurableSet h.aedisjoint
    K.isCompact.measure_lt_top.ne L.isCompact.measure_lt_top.ne
  map_smul' g K := by simp [Measure.real, measure_smul m g (K : Set G)]

@[simp]
theorem ofMeasure_apply (m : Measure G) [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m]
    (K : CompactOpens G) : ofMeasure m K = m.real K :=
  (rfl)

/-- *Comparison with Mathlib's Haar measures.* For a Haar measure {lean}`m` on {lean}`G` and a
compact open subgroup {lean}`U₀`, the $`\mathbb{R}`-valued Haar measure normalised on {lean}`U₀`
gives a compact open set {lean}`K` the volume $`m(K) / m(U_0)`. -/
theorem normalized_real_apply {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (h : HasUnitProOrder ℝ U₀) (m : Measure G) [m.IsHaarMeasure] (K : CompactOpens G) :
    normalized ℝ U₀ hU₀ h K = m.real K / m.real (U₀ : Set G) := by
  have h0 : m.real (U₀ : Set G) ≠ 0 :=
    (ENNReal.toReal_pos (U₀.isOpen.measure_ne_zero m ⟨1, U₀.one_mem⟩)
      hU₀.measure_lt_top.ne).ne'
  rw [eq_div_iff h0]
  simpa using ((ofMeasure m).apply_eq_normalized_mul hU₀ h K).symm

end TauCeti.HaarMeasureWithValues
