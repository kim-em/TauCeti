/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Collapsing a set to an atom of a σ-algebra

Given a σ-algebra $`m` on $`\Omega` and a set $`s`, the sets of $`m` that either contain $`s` or are
disjoint from it form a sub-σ-algebra
{forward_lean (ns := MeasurableSpace)}`MeasurableSpace.collapse m s` of $`m`. It keeps every
$`m`-measurable subset of $`s^c`, while it sees $`s` only as a whole: when $`s` is nonempty and
$`m`-measurable, $`s` is an atom of
{forward_lean (ns := MeasurableSpace)}`MeasurableSpace.collapse m s`. Consequently every function
that is strongly measurable for {forward_lean (ns := MeasurableSpace)}`MeasurableSpace.collapse m s`
is constant on $`s`.

Such σ-algebras give simple filtrations: for an antitone family of sets the collapsed σ-algebras
increase, and the conditional expectation with respect to
{forward_lean (ns := MeasurableSpace)}`MeasurableSpace.collapse m s` averages over $`s`.

## Main declarations

* {forward}`MeasurableSpace.collapse`: the sub-σ-algebra of $`m` of sets containing or disjoint from
  $`s`.
* {forward}`MeasurableSpace.measurableSet_collapse_iff`: its measurable sets.
* {forward}`MeasurableSpace.collapse_le`, {forward}`MeasurableSpace.collapse_anti`,
  {forward}`MeasurableSpace.collapse_empty`: it is a sub-σ-algebra of $`m`, antitone in $`s`, and
  equal to $`m` for $`s = \emptyset`.
* {forward}`MeasurableSpace.iInf_collapse`: for a nonempty directed family of sets, the infimum of
  the collapsed σ-algebras collapses the union, which identifies the tail of a filtration built from
  them.
* {forward}`MeasureTheory.StronglyMeasurable.apply_eq_of_collapse`: a function strongly measurable
  for {forward_lean (ns := MeasurableSpace)}`MeasurableSpace.collapse m s` takes a single value on
  $`s`.
-/

public section

open MeasureTheory Set

namespace MeasurableSpace

variable {Ω : Type*}

/-- The sub-σ-algebra of {lean}`m` whose measurable sets are the {lean}`m`-measurable sets that
either contain {lean}`s` or are disjoint from {lean}`s`. On $`s^c` it keeps every
{lean}`m`-measurable set, while {lean}`s` is not split. -/
@[instance_reducible]
protected def collapse (m : MeasurableSpace Ω) (s : Set Ω) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[m] A ∧ (s ⊆ A ∨ Disjoint A s)
  measurableSet_empty := ⟨MeasurableSet.empty, Or.inr (empty_disjoint s)⟩
  measurableSet_compl A hA := by
    refine ⟨hA.1.compl, hA.2.symm.imp (fun h => ?_) fun h => ?_⟩
    · exact subset_compl_comm.1 h.subset_compl_right
    · exact disjoint_compl_left_iff_subset.2 h
  measurableSet_iUnion A hA := by
    refine ⟨MeasurableSet.iUnion fun i => (hA i).1, ?_⟩
    by_cases h : ∃ i, s ⊆ A i
    · obtain ⟨i, hi⟩ := h
      exact Or.inl (hi.trans (subset_iUnion A i))
    · push Not at h
      exact Or.inr (disjoint_iUnion_left.2 fun i => (hA i).2.resolve_left (h i))

variable {m : MeasurableSpace Ω} {s t A : Set Ω}

/-- The measurable sets of {lean}`m.collapse s` are the {lean}`m`-measurable sets that contain
{lean}`s` or are disjoint from it. -/
@[simp]
theorem measurableSet_collapse_iff :
    MeasurableSet[m.collapse s] A ↔ MeasurableSet[m] A ∧ (s ⊆ A ∨ Disjoint A s) :=
  Iff.rfl

/-- An {lean}`m`-measurable set containing {lean}`s` is measurable for {lean}`m.collapse s`. -/
theorem measurableSet_collapse_of_subset (hA : MeasurableSet[m] A) (h : s ⊆ A) :
    MeasurableSet[m.collapse s] A :=
  ⟨hA, Or.inl h⟩

/-- An {lean}`m`-measurable set disjoint from {lean}`s` is measurable for {lean}`m.collapse s`. -/
theorem measurableSet_collapse_of_disjoint (hA : MeasurableSet[m] A) (h : Disjoint A s) :
    MeasurableSet[m.collapse s] A :=
  ⟨hA, Or.inr h⟩

/-- A measurable set is measurable for the σ-algebra collapsing it. -/
theorem measurableSet_collapse_self (hs : MeasurableSet[m] s) : MeasurableSet[m.collapse s] s :=
  measurableSet_collapse_of_subset hs subset_rfl

/-- Collapsing a set gives a sub-σ-algebra. -/
theorem collapse_le (m : MeasurableSpace Ω) (s : Set Ω) : m.collapse s ≤ m :=
  fun _ hA => (measurableSet_collapse_iff.1 hA).1

/-- Collapsing a larger set gives a smaller σ-algebra. -/
theorem collapse_anti (m : MeasurableSpace Ω) : Antitone m.collapse := by
  intro s t hst A hA
  obtain ⟨hA, h⟩ := measurableSet_collapse_iff.1 hA
  exact ⟨hA, h.imp (fun h => hst.trans h) fun h => h.mono_right hst⟩

/-- Collapsing the empty set changes nothing. -/
@[simp]
theorem collapse_empty (m : MeasurableSpace Ω) : m.collapse ∅ = m :=
  le_antisymm (collapse_le m ∅) fun _ hA => ⟨hA, Or.inl (empty_subset _)⟩

/-- For a nonempty directed family of sets, the infimum of the collapsed σ-algebras collapses the
union. -/
theorem iInf_collapse {ι : Sort*} [Nonempty ι] {s : ι → Set Ω} (hs : Directed (· ⊆ ·) s) :
    ⨅ i, m.collapse (s i) = m.collapse (⋃ i, s i) := by
  refine le_antisymm (fun A hA => ?_) (le_iInf fun i => collapse_anti m (subset_iUnion s i))
  simp only [MeasurableSpace.measurableSet_iInf, measurableSet_collapse_iff] at hA
  refine measurableSet_collapse_iff.2 ⟨(hA (Classical.arbitrary ι)).1, ?_⟩
  by_cases h : ∃ i, ¬Disjoint A (s i)
  · obtain ⟨i, hi⟩ := h
    refine Or.inl (iUnion_subset fun j => ?_)
    obtain ⟨k, hik, hjk⟩ := hs i j
    exact hjk.trans ((hA k).2.resolve_right fun hk => hi (hk.mono_right hik))
  · push Not at h
    exact Or.inr (disjoint_iUnion_right.2 h)

end MeasurableSpace

namespace MeasureTheory.StronglyMeasurable

variable {Ω β : Type*} [TopologicalSpace β] [T2Space β] {m : MeasurableSpace Ω} {s : Set Ω}
  {g : Ω → β}

/-- A function that is strongly measurable for the σ-algebra collapsing {lean}`s` takes a single
value on {lean}`s`. -/
theorem apply_eq_of_collapse (hg : StronglyMeasurable[m.collapse s] g) {x y : Ω} (hx : x ∈ s)
    (hy : y ∈ s) : g x = g y := by
  -- Each simple approximant is constant on `s`: its fibre through `x` meets `s`, so contains it.
  have happrox : ∀ n, hg.approx n x = hg.approx n y := fun n => by
    have hfib := MeasurableSpace.measurableSet_collapse_iff.1
      (@SimpleFunc.measurableSet_fiber _ _ (m.collapse s) (hg.approx n) (hg.approx n x))
    rcases hfib.2 with hsub | hdisj
    · exact (hsub hy).symm
    · exact absurd hx (hdisj.notMem_of_mem_left rfl)
  exact tendsto_nhds_unique (hg.tendsto_approx x) (funext happrox ▸ hg.tendsto_approx y)

end MeasureTheory.StronglyMeasurable
