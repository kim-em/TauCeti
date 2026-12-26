/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting CW complexes to a higher universe

The cells of a classical CW complex $`C` in $`X` of type {forward_lean}`Type w` are indexed by types
in {forward_lean}`Type w`, so a CW structure on $`C` is not by itself a CW structure on a copy of
$`C` in a larger universe. This file lifts it along {name}`ULift`: if $`C` is a CW complex relative
to $`D` in $`X`, then {forward_lean}`ULift.down ⁻¹' C` is a CW complex relative to
{forward_lean}`ULift.down ⁻¹' D` in {forward_lean}`ULift.{v} X`
({forward}`Topology.RelCWComplex.ulift`), whose $`n`-cells are the lifts
$`\operatorname{ULift}(\operatorname{cell}(C, n))` of the $`n`-cells of $`C`
({forward}`Topology.RelCWComplex.uliftCellEquiv`) and whose characteristic maps are those of $`C`
followed by {name}`ULift.up` ({forward}`Topology.RelCWComplex.coe_map_ulift`). It is finite when
$`C` is.

Consequently {forward_lean}`ULift.{v} X` has finite CW type when $`X` has
({forward}`TauCeti.FiniteCWType.ulift`). This is how invariants computed from finite CW models, such
as the Euler characteristic, are compared for homeomorphic spaces in different universes.

## Main definitions

* {forward}`Topology.RelCWComplex.ulift`: the CW structure on {forward_lean}`ULift.down ⁻¹' C`
  relative to {forward_lean}`ULift.down ⁻¹' D`.
* {forward}`Topology.RelCWComplex.uliftCellEquiv`: its $`n`-cells are the $`n`-cells of $`C`.
* {forward}`Topology.CWComplex.ulift`: the lift of an absolute CW complex, with empty base.
* {forward}`Topology.CWComplex.uliftCellEquiv`: its $`n`-cells are the $`n`-cells of $`C`.
* {forward}`ContinuousMap.HomotopyEquiv.ulift`: a homotopy equivalence $`X \simeq_{h} C` lifted to
  $`\operatorname{ULift}(X) \simeq_{h} \operatorname{down}^{-1}(C)`; its forward and inverse maps
  are described by {forward}`ContinuousMap.HomotopyEquiv.ulift_apply` and
  {forward}`ContinuousMap.HomotopyEquiv.ulift_symm_apply`.

## Main results

* {forward}`Topology.RelCWComplex.finite_ulift`, {forward}`Topology.CWComplex.finite_ulift`: the
  lift of a finite (relative) CW complex is finite.
* {forward}`TauCeti.FiniteCWType.ulift`: {forward_lean}`ULift.{v} X` has finite CW type when $`X`
  has.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0 and the Appendix, for CW complexes and relative CW complexes.
-/

public section

noncomputable section

open Function Metric Set

universe v w

namespace Topology.RelCWComplex

variable {X : Type w} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- The characteristic map of a cell of {lean}`C`, followed by {name}`ULift.up`. -/
private def uliftCellMap (n : ℕ) (i : cell C n) : PartialEquiv (Fin n → ℝ) (ULift.{v} X) :=
  (map n i).transEquiv Equiv.ulift.symm

private lemma coe_uliftCellMap (n : ℕ) (i : cell C n) :
    ⇑(uliftCellMap.{v} n i) = ULift.up ∘ map n i :=
  rfl

private lemma image_uliftCellMap (n : ℕ) (i : cell C n) (s : Set (Fin n → ℝ)) :
    uliftCellMap.{v} n i '' s = ULift.down ⁻¹' (map n i '' s) := by
  ext ⟨x⟩
  simp [coe_uliftCellMap]

/-- *The lift of a relative CW complex to a higher universe.* If {lean}`C` is a CW complex relative
to {lean}`D` in {lean}`X`, then {lean}`ULift.down ⁻¹' C` is a CW complex relative to
{lean}`ULift.down ⁻¹' D` in {lean}`ULift.{v} X`, with the cells of {lean}`C`, lifted to
{name}`ULift`, and the characteristic maps of {lean}`C` followed by {name}`ULift.up`. -/
@[instance_reducible]
def ulift : RelCWComplex (ULift.down ⁻¹' C : Set (ULift.{v} X)) (ULift.down ⁻¹' D) where
  cell n := ULift.{v} (cell C n)
  map n i := uliftCellMap n i.down
  source_eq n i := source_eq n i.down
  continuousOn n i := continuous_uliftUp.comp_continuousOn (continuousOn n i.down)
  continuousOn_symm n i :=
    (continuousOn_symm n i.down).comp continuous_uliftDown.continuousOn fun _ hy ↦ hy
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
    simp only [onFun, image_uliftCellMap]
    refine (pairwiseDisjoint (C := C) (mem_univ ⟨n, i.down⟩) (mem_univ ⟨m, j.down⟩) ?_).preimage _
    rintro h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact hne (congrArg (Sigma.mk n) (ULift.ext (eq_of_heq h)))
  disjointBase' n i := by
    rw [image_uliftCellMap]
    exact (disjointBase (C := C) n i.down).preimage _
  mapsTo n i := by
    obtain ⟨I, hI⟩ := RelCWComplex.mapsTo n i.down
    refine ⟨fun m ↦ (I m).map ⟨ULift.up, ULift.up_injective⟩, fun x hx ↦ ?_⟩
    rcases hI hx with hxD | hx
    · exact .inl hxD
    · obtain ⟨m, hm, j, hj, hxj⟩ := by simpa only [mem_iUnion] using hx
      refine .inr (mem_iUnion₂.2 ⟨m, hm, mem_iUnion₂.2 ⟨⟨j⟩, Finset.mem_map_of_mem _ hj, ?_⟩⟩)
      rw [image_uliftCellMap]
      exact hxj
  closed' A hAC hA := by
    -- `A` is the preimage of `ULift.up ⁻¹' A` under the homeomorphism `ULift.down`.
    rw [← Homeomorph.ulift.symm.isClosed_preimage]
    refine RelCWComplex.closed' (C := C) _ (fun x hx ↦ hAC hx) ⟨fun n j ↦ ?_, ?_⟩
    · have := (hA.1 n ⟨j⟩).preimage continuous_uliftUp
      rwa [image_uliftCellMap, preimage_inter] at this
    · exact hA.2.preimage continuous_uliftUp
  isClosedBase := (isClosedBase C).preimage continuous_uliftDown
  union' := by
    simp only [image_uliftCellMap, ← preimage_iUnion, ← preimage_union]
    refine congrArg (ULift.down ⁻¹' ·) (Eq.trans ?_ (RelCWComplex.union' (C := C)))
    exact congrArg (D ∪ ·) <| iUnion_congr fun n ↦
      ULift.down_surjective.iUnion_comp fun j ↦ map n j '' closedBall 0 1

/-- The {lean}`n`-cells of the lift {name}`Topology.RelCWComplex.ulift` are the {lean}`n`-cells of
{lean}`C`. -/
def uliftCellEquiv (n : ℕ) :
    @cell (ULift.{v} X) _ (ULift.down ⁻¹' C) (ULift.down ⁻¹' D) ulift n ≃ cell C n :=
  Equiv.ulift

private lemma map_ulift_eq_uliftCellMap (n : ℕ)
    (i : @cell (ULift.{v} X) _ (ULift.down ⁻¹' C) (ULift.down ⁻¹' D) ulift n) :
    @map (ULift.{v} X) _ (ULift.down ⁻¹' C) (ULift.down ⁻¹' D) ulift n i =
      uliftCellMap n (uliftCellEquiv n i) :=
  rfl

/-- The characteristic maps of the lift {name}`Topology.RelCWComplex.ulift` are those of {lean}`C`
followed by {name}`ULift.up`. -/
@[simp]
lemma coe_map_ulift (n : ℕ)
    (i : @cell (ULift.{v} X) _ (ULift.down ⁻¹' C) (ULift.down ⁻¹' D) ulift n) :
    ⇑(@map (ULift.{v} X) _ (ULift.down ⁻¹' C) (ULift.down ⁻¹' D) ulift n i) =
      ULift.up ∘ map n (uliftCellEquiv n i) := by
  rw [map_ulift_eq_uliftCellMap, coe_uliftCellMap]

/-- The lift of a finite relative CW complex to a higher universe is finite. -/
lemma finite_ulift [RelCWComplex.Finite C] :
    @RelCWComplex.Finite (ULift.{v} X) _ (ULift.down ⁻¹' C) (ULift.down ⁻¹' D) ulift :=
  letI : RelCWComplex (ULift.down ⁻¹' C : Set (ULift.{v} X)) (ULift.down ⁻¹' D) := ulift
  { eventually_isEmpty_cell := (FiniteDimensional.eventually_isEmpty_cell (C := C)).mono
      fun _ h ↦ (uliftCellEquiv _).isEmpty_congr.2 h
    finite_cell n := (uliftCellEquiv n).finite_iff.2 (FiniteType.finite_cell n) }

end Topology.RelCWComplex

namespace Topology.CWComplex

variable {X : Type w} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- The lift of a CW complex {lean}`C` in {lean}`X` to the CW complex {lean}`ULift.down ⁻¹' C` in
{lean}`ULift.{v} X`: {name}`Topology.RelCWComplex.ulift` with empty base, since the preimage of the
empty base is empty. -/
@[expose, instance_reducible]
def ulift : CWComplex (ULift.down ⁻¹' C : Set (ULift.{v} X)) :=
  @RelCWComplex.toCWComplex _ _ _ (RelCWComplex.ulift (C := C) (D := ∅))

/-- The {lean}`n`-cells of the lift {name}`Topology.CWComplex.ulift` are the {lean}`n`-cells of
{lean}`C`. -/
def uliftCellEquiv (n : ℕ) :
    @cell (ULift.{v} X) _ (ULift.down ⁻¹' C) ∅ (@instRelCWComplex _ _ _ ulift) n ≃ cell C n :=
  -- The base `ULift.down ⁻¹' ∅` of the relative lift is `∅` by definition of the preimage.
  RelCWComplex.uliftCellEquiv (D := ∅) n

/-- The lift of a finite CW complex to a higher universe is finite. -/
instance finite_ulift [RelCWComplex.Finite C] :
    @RelCWComplex.Finite (ULift.{v} X) _ (ULift.down ⁻¹' C) ∅ (@instRelCWComplex _ _ _ ulift) :=
  -- The base `ULift.down ⁻¹' ∅` of the relative lift is `∅` by definition of the preimage.
  RelCWComplex.finite_ulift (D := ∅)

end Topology.CWComplex

/-- A homotopy equivalence $`X \simeq_{h} C` with a subset {lean}`C` of {lean}`Y` lifts to a
homotopy equivalence $`\operatorname{ULift}(X) \simeq_{h} \operatorname{down}^{-1}(C)` with the
preimage of {lean}`C` in {lean}`ULift.{v} Y`.
-/
def ContinuousMap.HomotopyEquiv.ulift {X : Type*} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] {C : Set Y} (e : ContinuousMap.HomotopyEquiv X C) :
    ContinuousMap.HomotopyEquiv (ULift.{v} X) (ULift.down ⁻¹' C : Set (ULift.{v} Y)) :=
  (Homeomorph.ulift.toHomotopyEquiv.trans e).trans
    (Homeomorph.ulift.subtype fun _ ↦ Iff.rfl).symm.toHomotopyEquiv

/-- The forward map of {name}`ContinuousMap.HomotopyEquiv.ulift` is {lean}`e` followed by
{name}`ULift.up`. -/
@[simp]
lemma ContinuousMap.HomotopyEquiv.ulift_apply {X : Type*} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] {C : Set Y} (e : ContinuousMap.HomotopyEquiv X C) (x : ULift.{v} X) :
    e.ulift x = ⟨ULift.up (e x.down), (e x.down).property⟩ :=
  (rfl)

/-- The inverse map of {name}`ContinuousMap.HomotopyEquiv.ulift` is {name}`ULift.down` followed by
the inverse of {lean}`e`. -/
@[simp]
lemma ContinuousMap.HomotopyEquiv.ulift_symm_apply {X : Type*} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] {C : Set Y} (e : ContinuousMap.HomotopyEquiv X C)
    (y : (ULift.down ⁻¹' C : Set (ULift.{v} Y))) :
    e.ulift.symm y = ULift.up (e.symm ⟨y.val.down, y.property⟩) :=
  (rfl)

namespace TauCeti

open Topology Topology.RelCWComplex

/-- *Finite CW type is preserved by {name}`ULift`.* If {lean}`X` is homotopy equivalent to a finite
CW complex $`C` in $`Y`, then {lean}`ULift.{v} X` is homotopy equivalent to its lift
{forward_lean}`ULift.down ⁻¹' C` in {forward_lean}`ULift.{v} Y`. -/
instance FiniteCWType.ulift (X : Type w) [TopologicalSpace X] [h : FiniteCWType X] :
    FiniteCWType (ULift.{v} X) := by
  obtain ⟨Y, _, _, C, _, _, ⟨e⟩⟩ := h.exists_homotopyEquiv
  exact ⟨ULift.{v} Y, _, inferInstance, _, CWComplex.ulift (C := C),
    CWComplex.finite_ulift (C := C), ⟨e.ulift⟩⟩

end TauCeti
