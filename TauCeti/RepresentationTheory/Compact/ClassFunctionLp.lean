/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Conjugation
public import TauCeti.RepresentationTheory.Compact.Character.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters are class functions in $`L^2(G)`

The character of a finite-dimensional continuous representation of a compact group is a class
function: it is constant on conjugacy classes.  Passing to $`L^2(G)` this becomes a statement about
an almost-everywhere equivalence class, and the correct home for it is the closed subspace
{name}`TauCeti.classFunctionLp` of classes fixed by every conjugation.

This file proves that a continuous class function lands in that subspace, and specializes to
characters. Together with the orthogonality relations of
{module}`TauCeti.RepresentationTheory.Compact.Character.Basic` this says the irreducible characters
form an orthonormal system _inside_ {name}`TauCeti.classFunctionLp`; that they are a Hilbert basis
of it -- the compact-group form of "the irreducible characters are a basis of the class functions"
-- needs the Peter-Weyl theorem and is proved in
{module -checked}`TauCeti.RepresentationTheory.Compact.Character.Basis`.

## Main statements

* {forward}`TauCeti.toLp_mem_classFunctionLp`: a continuous class function on a compact group
  defines an element of {name}`TauCeti.classFunctionLp`.
* {forward}`ContRepresentation.characterLp_mem_classFunctionLp`: the character of a
  finite-dimensional continuous representation is a class function in $`L^2(G)`.

## References

* Daniel Bump, _Lie Groups_, second edition, Chapter 2.
-/

public section

open _root_.ContRepresentation

open MeasureTheory
open scoped ENNReal

namespace TauCeti

section ClassFunction

variable {𝕜 G E : Type*} [NormedRing 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [SecondCountableTopologyEither G E]

/-- *A continuous class function is a class function in {name}`Lp`.*  A continuous function on a
compact group that is constant on conjugacy classes has a class in {name}`Lp` fixed by every
conjugation. -/
theorem toLp_mem_classFunctionLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : C(G, E))
    (hF : ∀ g h : G, F (h * g * h⁻¹) = F g) :
    ContinuousMap.toLp p (haarProb G) 𝕜 F ∈ classFunctionLp 𝕜 E p (haarProb G) :=
  mem_classFunctionLp_of_ae_eq_of_conj_invariant 𝕜
    (ContinuousMap.coeFn_toLp (E := E) (𝕜 := 𝕜) (p := p) (haarProb G) F) hF

end ClassFunction

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- *A character is a class function in $`L^2(G)`.*  The class of the character of a
finite-dimensional continuous representation of a compact group is fixed by every conjugation,
the almost-everywhere form of its pointwise invariance on conjugacy classes. -/
theorem _root_.ContRepresentation.characterLp_mem_classFunctionLp
    (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    characterLp π hπ ∈ classFunctionLp 𝕜 𝕜 2 (haarProb G) := by
  rw [characterLp_def]
  exact toLp_mem_classFunctionLp (𝕜 := 𝕜) 2 (character π hπ) fun g h ↦ character_conj π hπ g h

end ContRepresentation

end TauCeti
