/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Homotopic
public import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
public import TauCeti.Topology.CWComplex.Abstract.TwoCellAttachment
public import TauCeti.Topology.CWComplex.Classical.DeltaGenerated

import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The cellular classifying space of a presented group

For a group presentation $`\langle S | R\rangle`, the cellular classifying space
{forward_lean}`TauCeti.cellularClassifyingSpace R` is obtained from the presentation complex
{forward_lean}`TauCeti.PresentationComplex R` by attaching cells of dimension at least $`3` to kill
all of its higher homotopy groups: it is {lean}`TauCeti.killHomotopyGroups 2` of the presentation
complex, based at its vertex. The presentation complex is Hausdorff, since it is built from a wedge
of circles by attaching disks ({name}`TauCeti.TwoCellAttachment.instT2Space`), and path connected.
So the cellular classifying space is a Hausdorff, path-connected
$`K(\operatorname{PresentedGroup}(R), 1)`
({forward}`TauCeti.isEilenbergMacLaneSpaceOne_cellularClassifyingSpace`). Its fundamental group is
identified with the presented group
({forward}`TauCeti.cellularClassifyingSpaceFundamentalGroupMulEquiv`) by the inclusion of the
presentation complex: the generator $`s` corresponds to the loop around the $`s`-th circle of the
presentation complex.

Every group $`G` has the tautological presentation, whose generators are the elements of $`G` and
whose relators are the kernel of the evaluation map a group homomorphism from {name}`FreeGroup` $`G`
to $`G`, so every group has a cellular classifying space, with no finiteness, countability or
presentation hypothesis. This is the cellular counterpart of Milnor's classifying space
{name}`TauCeti.classifyingSpace` of $`G`; the existence theorem,
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Comparison")}`TauCeti.exists_isEilenbergMacLaneSpaceOne_cellularClassifyingSpace`,
is stated in {module -checked}`TauCeti.AlgebraicTopology.ClassifyingSpace.Comparison` together with
the standing hypotheses of covering-space theory, the second of which is transported from Milnor's
model.

Maps out of this model have the expected universal property: every homomorphism from its fundamental
group to the fundamental group of a space with vanishing higher homotopy groups is induced by a
pointed map ({forward}`TauCeti.exists_mapOfEq_cellularClassifyingSpace`). The map is first
constructed on the presentation complex and then extended across the cells that kill the higher
homotopy groups.

The cellular classifying space is a CW complex
({forward}`TauCeti.instCWComplexCellularClassifyingSpace`): the presentation complex is one
({name}`TauCeti.PresentationComplex.instCWComplex`), with no cells of dimension above $`2`, and the
cells killing the higher homotopy groups have dimension at least $`3`. In particular it has CW type,
so the theory of classical CW complexes, such as Whitehead's theorem, applies to it, and, as a
Hausdorff CW complex, it is delta-generated and hence locally path-connected
({name}`TauCeti.instDeltaGeneratedSpaceOfCWComplexUniv`). Its only $`0`-cell is the base point
({forward}`TauCeti.skeletonLT_one_cellularClassifyingSpace`), and as a path-connected Hausdorff CW
complex ({forward}`TauCeti.instPathConnectedSpaceCellularClassifyingSpace`), pointed maps realizing
a homomorphism of fundamental groups are unique up to homotopy relative to the base point
({name}`TauCeti.homotopicRel_of_mapOfEq_eq_of_cwComplex`). If the presentation complex is already
aspherical, as it is for a presentation of a free group without relators, the cells killing the
higher homotopy groups change nothing up to homotopy: by Whitehead's theorem the inclusion of the
presentation complex is a homotopy equivalence
({forward}`TauCeti.PresentationComplex.homotopyEquivCellularClassifyingSpace`).

## Main definitions

* {forward_lean}`TauCeti.cellularClassifyingSpace R`: the presentation complex of
  $`\langle S | R\rangle` with its higher homotopy groups killed.
* {forward_lean}`TauCeti.cellularClassifyingSpaceBasepoint R`: its base point, the vertex of the
  presentation complex.
* {forward_lean}`TauCeti.cellularClassifyingSpaceFundamentalGroupMulEquiv R`: the isomorphism of its
  fundamental group with {forward_lean}`PresentedGroup R`.
* {forward_lean}`TauCeti.cellularClassifyingSpaceCellEquiv R`: in dimensions at most $`2`, its cells
  are those of the presentation complex.
* {forward}`TauCeti.PresentationComplex.homotopyEquivCellularClassifyingSpace`: for an aspherical
  presentation complex, its inclusion into the cellular classifying space, as a homotopy
  equivalence.

## Main results

* {forward}`TauCeti.isEilenbergMacLaneSpaceOne_cellularClassifyingSpace`: the cellular classifying
  space of $`\langle S | R\rangle` is a $`K(\operatorname{PresentedGroup}(R), 1)`.
* {forward}`TauCeti.exists_mapOfEq_cellularClassifyingSpace`: every homomorphism from the
  fundamental group of the cellular classifying space to that of a space with vanishing higher
  homotopy groups is induced by a pointed map.
* {forward}`TauCeti.instCWComplexCellularClassifyingSpace`: the cellular classifying space is a CW
  complex, with a single $`0`-cell at its base point
  ({forward}`TauCeti.skeletonLT_one_cellularClassifyingSpace`).

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 1.B, the construction of a $`K(G, 1)` from the presentation complex of $`G` in the proof
  of Theorem 1B.8, Proposition 1B.9 for maps into a $`K(G, 1)`, and Example 4.16.
-/

public section

noncomputable section

namespace TauCeti

open scoped Topology Topology.Homotopy ContinuousMap

universe u

variable {S : Type u} (R : Set (FreeGroup S))

/-- The *cellular classifying space* of the presentation $`\langle S | R\rangle`: the presentation
complex {lean}`TauCeti.PresentationComplex R` with cells of dimension at least $`3` attached to kill
all of its higher homotopy groups at its vertex. It is a $`K(\operatorname{PresentedGroup}(R), 1)`
({forward}`TauCeti.isEilenbergMacLaneSpaceOne_cellularClassifyingSpace`).

It is an abbreviation, so the API of {name}`TauCeti.killHomotopyGroups` applies to it directly: it
is Hausdorff and path connected, contains the presentation complex as a closed subspace, and is a
relative CW complex over it. -/
abbrev cellularClassifyingSpace : TopCat.{u} :=
  killHomotopyGroups 2 (TopCat.of (PresentationComplex R)) (PresentationComplex.basepoint R)

/-- The base point of the cellular classifying space, the vertex of the presentation complex. -/
abbrev cellularClassifyingSpaceBasepoint : cellularClassifyingSpace R :=
  killHomotopyGroupsIncl 2 (TopCat.of (PresentationComplex R)) (PresentationComplex.basepoint R)
    (PresentationComplex.basepoint R)

/-- *The fundamental group of the cellular classifying space is the presented group.* The
inclusion of the presentation complex induces an isomorphism on fundamental groups, and the
fundamental group of the presentation complex is {lean}`PresentedGroup R`
({name}`TauCeti.PresentationComplex.fundamentalGroupMulEquiv`). -/
def cellularClassifyingSpaceFundamentalGroupMulEquiv :
    FundamentalGroup (cellularClassifyingSpace R) (cellularClassifyingSpaceBasepoint R) ≃*
      PresentedGroup R :=
  (killHomotopyGroupsFundamentalGroupMulEquiv 2 _ _ one_lt_two).symm.trans
    (PresentationComplex.fundamentalGroupMulEquiv R)

/-- The inverse of {lean}`cellularClassifyingSpaceFundamentalGroupMulEquiv R` is induced by the
inclusion of the presentation complex: it sends {lean}`g` to the image of
{lean}`PresentationComplex.fundamentalGroupHom R g`, so the generator $`s` goes to the loop around
the $`s`-th circle. -/
@[simp]
theorem cellularClassifyingSpaceFundamentalGroupMulEquiv_symm_apply (g : PresentedGroup R) :
    (cellularClassifyingSpaceFundamentalGroupMulEquiv R).symm g =
      FundamentalGroup.map
        (killHomotopyGroupsIncl 2 (TopCat.of (PresentationComplex R))
          (PresentationComplex.basepoint R)).hom _
        (PresentationComplex.fundamentalGroupHom R g) := by
  rw [cellularClassifyingSpaceFundamentalGroupMulEquiv, MulEquiv.symm_trans_apply,
    MulEquiv.symm_symm, PresentationComplex.fundamentalGroupMulEquiv_symm_apply,
    killHomotopyGroupsFundamentalGroupMulEquiv_apply, FundamentalGroup.mapOfEq_rfl]

/-- {lean}`cellularClassifyingSpaceFundamentalGroupMulEquiv R` sends the image of a loop of the
presentation complex under its inclusion to the class of that loop in the presented group. -/
@[simp]
theorem cellularClassifyingSpaceFundamentalGroupMulEquiv_map_killHomotopyGroupsIncl
    (x : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R)) :
    cellularClassifyingSpaceFundamentalGroupMulEquiv R
      (FundamentalGroup.map
        (killHomotopyGroupsIncl 2 (TopCat.of (PresentationComplex R))
          (PresentationComplex.basepoint R)).hom _ x) =
      PresentationComplex.fundamentalGroupMulEquiv R x := by
  rw [← MulEquiv.eq_symm_apply, cellularClassifyingSpaceFundamentalGroupMulEquiv_symm_apply,
    ← PresentationComplex.fundamentalGroupMulEquiv_symm_apply, MulEquiv.symm_apply_apply]

/-- *The cellular classifying space of $`\langle S | R\rangle` is a
$`K(\operatorname{PresentedGroup}(R), 1)`*: it is path connected, its higher homotopy groups vanish,
and its fundamental group is the presented group.
-/
theorem isEilenbergMacLaneSpaceOne_cellularClassifyingSpace :
    IsEilenbergMacLaneSpaceOne (PresentedGroup R) (cellularClassifyingSpace R)
      (cellularClassifyingSpaceBasepoint R) :=
  (isEilenbergMacLaneSpaceOne_killHomotopyGroups _ _).of_mulEquiv
    (PresentationComplex.fundamentalGroupMulEquiv R)

/-- The cellular classifying space is path connected. -/
instance instPathConnectedSpaceCellularClassifyingSpace :
    PathConnectedSpace (cellularClassifyingSpace R) :=
  (isEilenbergMacLaneSpaceOne_cellularClassifyingSpace R).isAspherical.pathConnectedSpace

/-- *Homomorphisms out of the fundamental group of a cellular classifying space are induced by
pointed maps.* If the homotopy groups of $`(Z, z)` vanish in dimensions at least two, every
homomorphism from the fundamental group of {lean}`cellularClassifyingSpace R` to $`\pi_1(Z, z)` is
induced by a continuous map taking the base point to {lean}`z`.

The result is stated directly for fundamental groups, without choosing an identification of
$`\pi_1(Z, z)` with another group. -/
theorem exists_mapOfEq_cellularClassifyingSpace {Z : Type u} [TopologicalSpace Z] {z : Z}
    (hZ : ∀ k, 2 ≤ k → Subsingleton (π_ k Z z))
    (fπ : FundamentalGroup (cellularClassifyingSpace R) (cellularClassifyingSpaceBasepoint R) →*
      FundamentalGroup Z z) :
    ∃ (f : C(cellularClassifyingSpace R, Z))
      (hf : f (cellularClassifyingSpaceBasepoint R) = z),
      FundamentalGroup.mapOfEq f hf = fπ := by
  let e := cellularClassifyingSpaceFundamentalGroupMulEquiv R
  obtain ⟨f₀, hf₀, hf₀π⟩ := PresentationComplex.exists_mapOfEq_comp_fundamentalGroupHom
    (fπ.comp e.symm.toMonoidHom)
  subst z
  obtain ⟨f, hf, hfπ⟩ := exists_mapOfEq_comp_killHomotopyGroupsFundamentalGroupMulEquiv
    (x := PresentationComplex.basepoint R) one_lt_two (TopCat.ofHom f₀) hZ
  refine ⟨f.hom, hf, MonoidHom.ext fun g ↦ ?_⟩
  obtain ⟨g, rfl⟩ := e.symm.surjective g
  rw [cellularClassifyingSpaceFundamentalGroupMulEquiv_symm_apply]
  have h₁ := DFunLike.congr_fun hfπ (PresentationComplex.fundamentalGroupHom R g)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h₁
  rw [killHomotopyGroupsFundamentalGroupMulEquiv_apply,
    FundamentalGroup.mapOfEq_rfl] at h₁
  exact h₁.trans <| by
    simpa [e, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FundamentalGroup.mapOfEq_rfl] using
      DFunLike.congr_fun hf₀π g

/-! ### The CW structure -/

section CWComplex

open Set Topology
open Topology.RelCWComplex (map skeletonLT)

/-- *The cellular classifying space is a CW complex.* Its cells are those of the presentation
complex, one $`0`-cell, one $`1`-cell for each generator and one $`2`-cell for each relator,
together with the cells of dimension at least $`3` attached to kill the higher homotopy groups
({name}`TauCeti.killHomotopyGroupsCWComplexCellEquiv`). -/
instance instCWComplexCellularClassifyingSpace :
    CWComplex (univ : Set (cellularClassifyingSpace R)) :=
  killHomotopyGroupsCWComplex 2 _ _ fun _ ↦ PresentationComplex.isEmpty_cell R

/-- *In dimensions at most $`2`, the cells of the cellular classifying space are those of the
presentation complex*: the tower only attaches cells of dimension at least $`3`. So the
cellular classifying space has one $`0`-cell, one $`1`-cell for each generator
({name}`TauCeti.PresentationComplex.cellOneEquiv`) and one $`2`-cell for each relator
({name}`TauCeti.PresentationComplex.cellTwoEquiv`). -/
def cellularClassifyingSpaceCellEquiv {n : ℕ} (hn : n ≤ 2) :
    RelCWComplex.cell (univ : Set (cellularClassifyingSpace R)) n ≃
      RelCWComplex.cell (univ : Set (PresentationComplex R)) n :=
  have := isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι 2
    (TopCat.of (PresentationComplex R)) (PresentationComplex.basepoint R) hn
  (killHomotopyGroupsCWComplexCellEquiv 2 _ _ _ n).trans (Equiv.sumEmpty _ _)

/-- The characteristic map of a cell of dimension at most $`2` of the presentation complex, as a
cell of the cellular classifying space, is its characteristic map in the presentation complex
followed by the inclusion. -/
@[simp]
theorem coe_map_cellularClassifyingSpaceCellEquiv_symm {n : ℕ} (hn : n ≤ 2)
    (i : RelCWComplex.cell (univ : Set (PresentationComplex R)) n) :
    ⇑(map (C := (univ : Set (cellularClassifyingSpace R))) n
        ((cellularClassifyingSpaceCellEquiv R hn).symm i)) =
      killHomotopyGroupsIncl 2 (TopCat.of (PresentationComplex R))
        (PresentationComplex.basepoint R) ∘ map n i :=
  coe_map_killHomotopyGroupsCWComplexCellEquiv_symm_inl ..

/-- The cellular classifying space has a single $`0`-cell, that of the presentation complex: the
tower attaches no cells of dimension $`0`. -/
instance : Unique (RelCWComplex.cell (univ : Set (cellularClassifyingSpace R)) 0) :=
  (cellularClassifyingSpaceCellEquiv R (Nat.zero_le 2)).unique

/-- The $`0`-cell of the cellular classifying space is its base point. -/
@[simp]
theorem map_zero_cellularClassifyingSpace
    (i : RelCWComplex.cell (univ : Set (cellularClassifyingSpace R)) 0) (y : Fin 0 → ℝ) :
    map (C := (univ : Set (cellularClassifyingSpace R))) 0 i y =
      cellularClassifyingSpaceBasepoint R := by
  rw [Subsingleton.elim i ((killHomotopyGroupsCWComplexCellEquiv 2 _ _ _ 0).symm (.inl default)),
    coe_map_killHomotopyGroupsCWComplexCellEquiv_symm_inl, Function.comp_apply,
    PresentationComplex.map_zero]

/-- The $`0`-skeleton of the cellular classifying space is its base point. -/
theorem skeletonLT_one_cellularClassifyingSpace :
    (skeletonLT (univ : Set (cellularClassifyingSpace R)) 1 : Set (cellularClassifyingSpace R)) =
      {cellularClassifyingSpaceBasepoint R} := by
  simp [skeletonLT_one_eq_insert]

variable {R}

/-- *An aspherical presentation complex is already a classifying space.* If the presentation complex
of $`\langle S | R\rangle` is aspherical, its inclusion into the cellular classifying space is a
homotopy equivalence
({forward}`TauCeti.PresentationComplex.homotopyEquivCellularClassifyingSpace_toFun`): the cells of
dimension at least $`3` attached to kill the higher homotopy groups change nothing up to homotopy.
-/
def PresentationComplex.homotopyEquivCellularClassifyingSpace
    (h : IsAspherical (PresentationComplex R) (PresentationComplex.basepoint R)) :
    PresentationComplex R ≃ₕ cellularClassifyingSpace R :=
  have : PathConnectedSpace (PresentationComplex R) := h.pathConnectedSpace
  (isWeakHomotopyEquivalence_killHomotopyGroupsIncl 2 (TopCat.of (PresentationComplex R)) _
    fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact h.subsingleton_homotopyGroup m).homotopyEquiv

/-- The homotopy equivalence
{name}`TauCeti.PresentationComplex.homotopyEquivCellularClassifyingSpace` is the inclusion of the
presentation complex. -/
@[simp]
theorem PresentationComplex.homotopyEquivCellularClassifyingSpace_toFun
    (h : IsAspherical (PresentationComplex R) (PresentationComplex.basepoint R)) :
    (homotopyEquivCellularClassifyingSpace h).toFun =
      (killHomotopyGroupsIncl 2 (TopCat.of (PresentationComplex R))
        (PresentationComplex.basepoint R)).hom :=
  ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv_toFun _

end CWComplex

end TauCeti
