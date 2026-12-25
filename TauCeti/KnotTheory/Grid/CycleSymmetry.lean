/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Equiv.Basic
public import TauCeti.KnotTheory.Grid.BasicCycles
public import TauCeti.KnotTheory.Grid.Differential.Symmetry
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetries of the fully blocked grid complex act on cycles and boundaries

The differential-symmetry file shows that the diagonal reflection and the $`O`/$`X` marking swap of
a grid diagram are chain symmetries of the fully blocked grid complex: the marking swap fixes the
differential outright, while the reflection intertwines the differentials of $`G` and
{name}`TauCeti.GridDiagram.transpose` of $`G` through the chain relabeling
{name (full := TauCeti.GridChain.transposeEquiv)}`GridChain.transposeEquiv`. This file records the
immediate consequence one level up, on the kernel and range submodules from
{module}`TauCeti.KnotTheory.Grid.BasicCycles`: a chain symmetry carries cycles to cycles and
boundaries to boundaries.

Because these are equalities of submodules under a linear automorphism, they package as linear
equivalences between the cycle (resp. boundary) submodules of a diagram and its reflected or
marking-swapped counterpart. These chain-level symmetry equivalences need no square-zero input.

## Main results

* {forward}`TauCeti.GridDiagram.fullyBlockedCycles_transpose`,
  {forward}`TauCeti.GridDiagram.fullyBlockedBoundaries_transpose`: the transpose chain relabeling
  maps the cycles (resp. boundaries) of $`G` onto those of
  {forward_lean (ns := TauCeti)}`(G : GridDiagram n).transpose`.
* {forward}`TauCeti.GridDiagram.fullyBlockedCycles_swapMarkings`,
  {forward}`TauCeti.GridDiagram.fullyBlockedBoundaries_swapMarkings`: swapping the $`O` and $`X`
  markings leaves the cycle and boundary submodules unchanged.
* {name}`LinearEquiv.map_ker_of_intertwine`: the reusable kernel transport lemma used by the
  cycle-symmetry equivalences.
* {forward}`TauCeti.GridDiagram.fullyBlockedCyclesTransposeEquiv`,
  {forward}`TauCeti.GridDiagram.fullyBlockedBoundariesTransposeEquiv`: the same statements packaged
  as linear equivalences of submodules, characterized on elements by
  {forward}`TauCeti.GridDiagram.fullyBlockedCyclesTransposeEquiv_apply` and
  {forward}`TauCeti.GridDiagram.fullyBlockedBoundariesTransposeEquiv_apply`, which record that
  each acts by the underlying chain relabeling.

## References

The underlying chain symmetries follow Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and
Links*, Chapter 3.
-/

public section

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The pointwise transpose intertwining of the fully blocked differentials of {lean}`G` and
{lean}`G.transpose`, extracted from {name}`fullyBlockedDifferential_transpose`. -/
private theorem fullyBlockedDifferential_transpose_apply (d : GridChain (ZMod 2) n) :
    G.transpose.fullyBlockedDifferential (GridChain.transposeEquiv (ZMod 2) n d) =
      GridChain.transposeEquiv (ZMod 2) n (G.fullyBlockedDifferential d) := by
  have := DFunLike.congr_fun G.fullyBlockedDifferential_transpose d
  simpa using this

/-- The transpose chain relabeling carries the fully blocked cycles of {lean}`G` onto those of
{lean}`G.transpose`. -/
theorem fullyBlockedCycles_transpose :
    Submodule.map (GridChain.transposeEquiv (ZMod 2) n : _ →ₗ[ZMod 2] _) G.fullyBlockedCycles =
      G.transpose.fullyBlockedCycles := by
  rw [G.fullyBlockedCycles_eq_ker, G.transpose.fullyBlockedCycles_eq_ker]
  exact LinearEquiv.map_ker_of_intertwine _ _ _ _ G.fullyBlockedDifferential_transpose_apply

/-- The transpose chain relabeling carries the fully blocked boundaries of {lean}`G` onto those of
{lean}`G.transpose`. -/
theorem fullyBlockedBoundaries_transpose :
    Submodule.map (GridChain.transposeEquiv (ZMod 2) n : _ →ₗ[ZMod 2] _) G.fullyBlockedBoundaries =
      G.transpose.fullyBlockedBoundaries := by
  rw [G.fullyBlockedBoundaries_eq_range, G.transpose.fullyBlockedBoundaries_eq_range]
  exact LinearEquiv.map_range_of_intertwine _ _ _ _ G.fullyBlockedDifferential_transpose_apply

/-- Swapping the {name}`O` and {name}`X` markings leaves the fully blocked cycle submodule
unchanged, since it fixes the differential. -/
@[simp]
theorem fullyBlockedCycles_swapMarkings :
    G.swapMarkings.fullyBlockedCycles = G.fullyBlockedCycles := by
  rw [G.swapMarkings.fullyBlockedCycles_eq_ker, G.fullyBlockedCycles_eq_ker,
    fullyBlockedDifferential_swapMarkings]

/-- Swapping the {name}`O` and {name}`X` markings leaves the fully blocked boundary submodule
unchanged, since it fixes the differential. -/
@[simp]
theorem fullyBlockedBoundaries_swapMarkings :
    G.swapMarkings.fullyBlockedBoundaries = G.fullyBlockedBoundaries := by
  rw [G.swapMarkings.fullyBlockedBoundaries_eq_range, G.fullyBlockedBoundaries_eq_range,
    fullyBlockedDifferential_swapMarkings]

/-- The diagonal reflection as a linear equivalence between the fully blocked cycles of {lean}`G`
and those of {lean}`G.transpose`. -/
noncomputable def fullyBlockedCyclesTransposeEquiv :
    G.fullyBlockedCycles ≃ₗ[ZMod 2] G.transpose.fullyBlockedCycles :=
  (GridChain.transposeEquiv (ZMod 2) n).ofSubmodules _ _ G.fullyBlockedCycles_transpose

/-- The diagonal reflection as a linear equivalence between the fully blocked boundaries of
{lean}`G` and those of {lean}`G.transpose`. -/
noncomputable def fullyBlockedBoundariesTransposeEquiv :
    G.fullyBlockedBoundaries ≃ₗ[ZMod 2] G.transpose.fullyBlockedBoundaries :=
  (GridChain.transposeEquiv (ZMod 2) n).ofSubmodules _ _ G.fullyBlockedBoundaries_transpose

/-- The transpose cycle equivalence acts by the underlying transpose chain relabeling. -/
@[simp]
theorem fullyBlockedCyclesTransposeEquiv_apply (c : G.fullyBlockedCycles) :
    (G.fullyBlockedCyclesTransposeEquiv c : GridChain (ZMod 2) n) =
      GridChain.transposeEquiv (ZMod 2) n c := by
  exact (GridChain.transposeEquiv (ZMod 2) n).ofSubmodules_apply
    G.fullyBlockedCycles_transpose c

/-- The transpose boundary equivalence acts by the underlying transpose chain relabeling. -/
@[simp]
theorem fullyBlockedBoundariesTransposeEquiv_apply (c : G.fullyBlockedBoundaries) :
    (G.fullyBlockedBoundariesTransposeEquiv c : GridChain (ZMod 2) n) =
      GridChain.transposeEquiv (ZMod 2) n c := by
  exact (GridChain.transposeEquiv (ZMod 2) n).ofSubmodules_apply
    G.fullyBlockedBoundaries_transpose c

/-- The inverse of the diagonal-reflection cycle equivalence acts on underlying chains by the
inverse transpose chain relabeling: the transpose equivalence swaps rows and columns of the
underlying chain and inverting the cycle-level equivalence undoes exactly that. -/
@[simp]
theorem fullyBlockedCyclesTransposeEquiv_symm_apply (c : G.transpose.fullyBlockedCycles) :
    ((G.fullyBlockedCyclesTransposeEquiv.symm c : G.fullyBlockedCycles) :
        GridChain (ZMod 2) n) =
      (GridChain.transposeEquiv (ZMod 2) n).symm (c : GridChain (ZMod 2) n) := by
  exact (GridChain.transposeEquiv (ZMod 2) n).ofSubmodules_symm_apply
    G.fullyBlockedCycles_transpose c

/-- The marking swap as a linear equivalence between the fully blocked cycles of {lean}`G` and those
of {lean}`G.swapMarkings`. The two cycle submodules of {name}`GridChain` coincide, since the marking
swap fixes the differential, so this is transport along that equality. -/
noncomputable def fullyBlockedCyclesSwapMarkingsEquiv :
    G.fullyBlockedCycles ≃ₗ[ZMod 2] G.swapMarkings.fullyBlockedCycles :=
  LinearEquiv.ofEq _ _ G.fullyBlockedCycles_swapMarkings.symm

/-- The marking-swap cycle equivalence preserves underlying chains. -/
@[simp]
theorem fullyBlockedCyclesSwapMarkingsEquiv_apply (c : G.fullyBlockedCycles) :
    ((G.fullyBlockedCyclesSwapMarkingsEquiv c : G.swapMarkings.fullyBlockedCycles) :
        GridChain (ZMod 2) n) = (c : GridChain (ZMod 2) n) := by
  simp [fullyBlockedCyclesSwapMarkingsEquiv]

/-- The inverse of the marking-swap cycle equivalence preserves underlying chains. -/
@[simp]
theorem fullyBlockedCyclesSwapMarkingsEquiv_symm_apply (c : G.swapMarkings.fullyBlockedCycles) :
    ((G.fullyBlockedCyclesSwapMarkingsEquiv.symm c : G.fullyBlockedCycles) :
        GridChain (ZMod 2) n) = (c : GridChain (ZMod 2) n) := by
  simp [fullyBlockedCyclesSwapMarkingsEquiv]

end GridDiagram

end TauCeti
