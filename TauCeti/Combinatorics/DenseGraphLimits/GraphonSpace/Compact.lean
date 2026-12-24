/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Complete
public import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.TotallyBounded
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import scripts.DocRoles

set_option doc.verso true

/-!
# Graphon space is compact

The canonical graphon space
{forward_lean (ns := TauCeti.DenseGraphLimits.GraphonSpaceI)}`GraphonSpaceI` is a compact metric
space (the Lovász--Szegedy compactness theorem). It combines completeness of unit-interval graphons
with total boundedness of their cut-distance quotient. The graphon space over an atomless standard
Borel carrier is isometric to
{forward_lean (ns := TauCeti.DenseGraphLimits.GraphonSpaceI)}`GraphonSpaceI`
({forward}`TauCeti.DenseGraphLimits.isometryEquivGraphonSpaceI`), so it is compact too, and hence
complete.

Compactness passes to the mixing measures:
{forward_lean (ns := TauCeti.DenseGraphLimits)}`MeasureTheory.ProbabilityMeasure GraphonSpaceI` is
compact and metrizable (the compact-space direction of Prokhorov's theorem), so every sequence of
probability measures on the graphon space has a weakly convergent subsequence
({forward (full := TauCeti.DenseGraphLimits.exists_subseq_tendsto_probabilityMeasure)}`exists_subseq_tendsto_probabilityMeasure`).

## Main results

* {forward}`TauCeti.DenseGraphLimits.GraphonSpaceI.instCompactSpace` --
  {forward_lean (ns := TauCeti.DenseGraphLimits.GraphonSpaceI)}`GraphonSpaceI` is compact.
* {forward}`TauCeti.DenseGraphLimits.GraphonSpace.instCompactSpace` -- the graphon space over an
  atomless standard Borel carrier is compact.
* {forward}`TauCeti.DenseGraphLimits.exists_subseq_tendsto_probabilityMeasure` -- every sequence of
  probability measures on
  {forward_lean (ns := TauCeti.DenseGraphLimits.GraphonSpaceI)}`GraphonSpaceI` has a weakly
  convergent subsequence.

## References

* L. Lovász and B. Szegedy, _Szemerédi's Lemma for the Analyst_, GAFA 17 (2007), Theorem 5.1.
* L. Lovász, _Large Networks and Graph Limits_, AMS Colloquium Publications 60 (2012),
  Theorem 9.23.
* S. Janson, _Graphons, cut norm and distance, couplings and rearrangements_, NYJM Monographs 4
  (2013), Theorem A.7.
-/

public section

noncomputable section

open Filter MeasureTheory

open scoped Topology unitInterval

namespace TauCeti

namespace DenseGraphLimits

/-- *Lovász--Szegedy compactness.* The cut-distance quotient of unit-interval graphons is a
compact metric space. This supplies compactness for graphon-space arguments. -/
instance GraphonSpaceI.instCompactSpace : CompactSpace GraphonSpaceI :=
  ⟨isCompact_iff_totallyBounded_isComplete.2 ⟨totallyBounded_graphonSpaceI, isComplete_univ⟩⟩

/-- *Lovász--Szegedy compactness over atomless standard Borel carriers.* The cut-distance
quotient of graphons on a standard Borel space with an atomless probability measure is a compact
metric space, being isometric to {name}`GraphonSpaceI`. -/
instance GraphonSpace.instCompactSpace {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    CompactSpace (GraphonSpace Ω μ) :=
  isometryEquivGraphonSpaceI.symm.toHomeomorph.compactSpace

/-- *Compactness extraction.* Every sequence of probability measures on {name}`GraphonSpaceI` has a
weakly convergent subsequence: the graphon space is a compact metric space, so its space of
probability measures is compact and metrizable (the compact-space direction of Prokhorov's
theorem, with no tightness argument). -/
theorem exists_subseq_tendsto_probabilityMeasure (Ps : ℕ → ProbabilityMeasure GraphonSpaceI) :
    ∃ (P : ProbabilityMeasure GraphonSpaceI) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (Ps ∘ φ) atTop (𝓝 P) :=
  CompactSpace.tendsto_subseq Ps

end DenseGraphLimits

end TauCeti
