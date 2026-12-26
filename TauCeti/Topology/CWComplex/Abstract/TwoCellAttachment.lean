/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.AlgebraicTopology.FundamentalGroup.TwoCellAttachment
public import TauCeti.Topology.CWComplex.Abstract.AttachCells
public import TauCeti.Topology.CWComplex.Abstract.CellAttachment
public import TauCeti.Topology.CWComplex.Abstract.Trans

import TauCeti.Topology.UnitInterval.OpenSquare
import scripts.DocRoles

set_option doc.verso true

/-!
# Attaching 2-cells along loops is attaching disks

$`\operatorname{TwoCellAttachment}(\gamma)` attaches a square $`I \times I` to a space $`X` along
each loop $`\gamma i` at a point $`x`: the edge $`\{0\} \times I` is glued to $`X` along $`\gamma i`
and the other three edges are collapsed to $`x`. The square with its boundary is homeomorphic to the
disk $`\mathbb{D} 2` with its boundary circle ({name}`TauCeti.diskHomeomorphCube`), so this is an
attachment of 2-disks in the sense of {name}`TauCeti.cellAttachment`, the pushout in {name}`TopCat`
of the boundary inclusions of the disks.

The attaching map $`\operatorname{attachingMap}(\gamma, i)` of the $`i`-th disk sends a point of the
boundary circle to the point of $`X` to which the corresponding boundary point of the square is
glued. The isomorphism $`\operatorname{isoCellAttachment}(\gamma)` from the disk attachment to
$`\operatorname{TwoCellAttachment}(\gamma)` is the identity on $`X` and is the characteristic map of
the $`i`-th square on the $`i`-th disk. Its inverse comes from the universal property of
{name}`TauCeti.TwoCellAttachment`: each disk is a nullhomotopy of the image of the loop $`\gamma i`.

The comparison transfers the point-set results proved for disk attachments. In particular, attaching
2-cells along loops in a Hausdorff space gives a Hausdorff space. This is what lets the presentation
complex of a group presentation, built from squares, start the tower of
{name (scope := "TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups")}`TauCeti.killHomotopyGroups`.

Read through Mathlib's categorical {name}`HomotopicalAlgebra.AttachCells`
({forward}`TauCeti.TwoCellAttachment.attachCells`), the comparison also transfers CW structures: if
$`X` is a Hausdorff CW complex without cells of dimension at least $`2`, such as a wedge of circles,
then $`\operatorname{TwoCellAttachment}(\gamma)` is a CW complex
({forward}`TauCeti.TwoCellAttachment.cwComplex`) whose cells are those of $`X` and the attached
squares.

## Main definitions

* {forward}`TauCeti.TwoCellAttachment.diskCell`: the characteristic map of the $`i`-th cell, on the
  disk.
* {forward}`TauCeti.TwoCellAttachment.attachingMap`: the attaching map of the $`i`-th cell, on the
  boundary circle of the disk.
* {forward}`TauCeti.TwoCellAttachment.isoCellAttachment`: the isomorphism
  $`\operatorname{cellAttachment}(\operatorname{attachingMap}(\gamma)) \cong \operatorname{TwoCellAttachment}(\gamma)`.
* {forward}`TauCeti.TwoCellAttachment.attachCells`: $`\operatorname{TwoCellAttachment}(\gamma)` is
  obtained from $`X` by attaching 2-disks, in the sense of {name}`HomotopicalAlgebra.AttachCells`.
* {forward}`TauCeti.TwoCellAttachment.cwComplex`: the CW structure on
  $`\operatorname{TwoCellAttachment}(\gamma)` over a CW complex of dimension at most $`1`, with its
  cells described by {forward}`TauCeti.TwoCellAttachment.cwComplexCellEquiv` and
  {forward}`TauCeti.TwoCellAttachment.cwComplexCellTwoEquiv`.

## Main results

* {forward}`TauCeti.TwoCellAttachment.incl_attachingMap_apply`: the characterization of the
  attaching map.
* {forward}`TauCeti.TwoCellAttachment.cellAttachmentIncl_isoCellAttachment_hom`,
  {forward}`TauCeti.TwoCellAttachment.cellAttachmentCell_isoCellAttachment_hom`: the isomorphism is
  the inclusion on $`X` and the characteristic map of the square on each disk.
* {forward}`TauCeti.TwoCellAttachment.instT2Space`: attaching 2-cells along loops in a Hausdorff
  space gives a Hausdorff space.

## Implementation notes

{name}`TauCeti.cellAttachment` takes a space in {forward_lean}`TopCat.{u}` and cells indexed by a
type in the same universe $`u`, so the comparison is stated for loops indexed by a type in the
universe of $`X`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0 for attaching cells, and Section 1.2, the construction of the space $`X_G` before
  Corollary 1.28.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory Limits Set Topology unitInterval

universe u

namespace TwoCellAttachment

variable {X : Type u} [TopologicalSpace X] {x : X} {ι : Type u} (γ : ι → Path x x)

/-- The characteristic map of the {lean}`i`-th cell, on the disk $`\mathbb{D} 2`: the characteristic
map {lean}`TauCeti.TwoCellAttachment.cell γ i` of the square, through the homeomorphism
{name}`TauCeti.diskHomeomorphCube` of the disk with the square
$`I^{\operatorname{Fin} 2} = I \times I`. -/
def diskCell (i : ι) : TopCat.disk.{u} 2 ⟶ TopCat.of (TwoCellAttachment γ) :=
  TopCat.ofHom ⟨fun z ↦ cell γ i (Homeomorph.piFinTwo _ (diskHomeomorphCube 2 z)),
    (cell γ i).continuous.comp ((Homeomorph.piFinTwo _).continuous.comp
      (diskHomeomorphCube 2).continuous)⟩

/-- The characteristic map of the {lean}`i`-th cell on the disk, at a point of the disk. -/
@[simp]
lemma diskCell_apply (i : ι) (z : TopCat.disk.{u} 2) :
    diskCell γ i z = cell γ i (diskHomeomorphCube 2 z 0, diskHomeomorphCube 2 z 1) :=
  (rfl)

/-- The attaching map of the {lean}`i`-th cell, on the boundary circle of the disk $`\mathbb{D} 2`:
a point of the circle goes to the point of {lean}`X` to which the corresponding boundary point of
the square $`I \times I` is glued, through the homeomorphism {name}`TauCeti.diskHomeomorphCube` of
the disk with the square. It is characterized by
{forward}`TauCeti.TwoCellAttachment.incl_attachingMap_apply`. -/
def attachingMap (i : ι) : TopCat.diskBoundary.{u} 2 ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun s ↦ isClosedEmbedding_incl.isEmbedding.toHomeomorph.symm
      ⟨cell γ i (Homeomorph.piFinTwo _ (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 s))),
        cell_mem_range_incl ((piFinTwo_diskHomeomorphCube_notMem_iff _).2 ⟨s, rfl⟩)⟩,
    isClosedEmbedding_incl.isEmbedding.toHomeomorph.symm.continuous.comp
      (Continuous.subtype_mk (by fun_prop) _)⟩

/-- The attaching map of the {lean}`i`-th cell sends a point of the boundary circle to the point of
{lean}`X` to which the corresponding point of the square is glued. -/
theorem incl_attachingMap_apply (i : ι) (s : TopCat.diskBoundary.{u} 2) :
    incl γ (attachingMap γ i s) = diskCell γ i (TopCat.diskBoundaryInclusion 2 s) :=
  congrArg Subtype.val (isClosedEmbedding_incl.isEmbedding.toHomeomorph.apply_symm_apply _)

/-- A point of the boundary of the square, glued to the point {lean}`y` of {lean}`X`, lies in the
{lean}`i`-th disk of the disk attachment over the image of {lean}`y`. -/
private lemma cellAttachmentCell_eq_of_cell_eq_incl {i : ι} {q : I × I}
    (hq : q ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1) {y : X} (hy : cell γ i q = incl γ y) :
    cellAttachmentCell (attachingMap γ) i
        ((diskHomeomorphCube 2).symm ((Homeomorph.piFinTwo _).symm q)) =
      cellAttachmentIncl (attachingMap γ) y := by
  have hq' : Homeomorph.piFinTwo _
      (diskHomeomorphCube 2 ((diskHomeomorphCube 2).symm ((Homeomorph.piFinTwo _).symm q))) =
        q := by
    simp
  obtain ⟨s, hs⟩ := (piFinTwo_diskHomeomorphCube_notMem_iff _).1 (hq' ▸ hq)
  have hsy : attachingMap γ i s = y := by
    refine incl_injective (γ := γ) ?_
    rw [incl_attachingMap_apply, hs, ← hy, diskCell_apply]
    simp
  rw [← hs, ← hsy, ← ConcreteCategory.comp_apply, ← cellAttachment_boundary,
    ConcreteCategory.comp_apply]

/-- The {lean}`i`-th disk of the disk attachment, read on the square, is a nullhomotopy of the image
of the loop {lean}`γ i`. -/
private def cellAttachmentHomotopy (i : ι) :
    Path.Homotopy ((γ i).map (cellAttachmentIncl (attachingMap γ)).hom.continuous)
      (Path.refl (cellAttachmentIncl (attachingMap γ) x)) where
  toContinuousMap := (cellAttachmentCell (attachingMap γ) i).hom.comp
    ⟨fun q ↦ (diskHomeomorphCube 2).symm ((Homeomorph.piFinTwo _).symm q), by fun_prop⟩
  map_zero_left t := by
    simpa using cellAttachmentCell_eq_of_cell_eq_incl γ (q := (0, t)) (by simp)
      (cell_apply_zero i t)
  map_one_left t := by
    simpa using cellAttachmentCell_eq_of_cell_eq_incl γ (q := (1, t)) (by simp)
      (cell_apply_one i t)
  prop' s t ht := by
    rcases ht with rfl | rfl
    · simpa using cellAttachmentCell_eq_of_cell_eq_incl γ (q := (s, 0)) (by simp)
        (cell_source i s)
    · simpa using cellAttachmentCell_eq_of_cell_eq_incl γ (q := (s, 1)) (by simp)
        (cell_target i s)

private lemma cellAttachmentHomotopy_apply (i : ι) (q : I × I) :
    cellAttachmentHomotopy γ i q = cellAttachmentCell (attachingMap γ) i
      ((diskHomeomorphCube 2).symm ((Homeomorph.piFinTwo _).symm q)) :=
  (rfl)

/-- The map from the disk attachment to {lean}`TwoCellAttachment γ`: the inclusion on {lean}`X` and
$`\operatorname{diskCell}(\gamma, i)` on the $`i`-th disk. -/
private def toTwoCellAttachment :
    cellAttachment (attachingMap γ) ⟶ TopCat.of (TwoCellAttachment γ) :=
  cellAttachmentLift (attachingMap γ) (TopCat.ofHom (incl γ)) (diskCell γ) fun i ↦ by
    ext s
    exact incl_attachingMap_apply γ i s

private lemma cellAttachmentIncl_toTwoCellAttachment :
    cellAttachmentIncl (attachingMap γ) ≫ toTwoCellAttachment γ = TopCat.ofHom (incl γ) := by
  rw [toTwoCellAttachment, cellAttachmentIncl_lift]

private lemma cellAttachmentCell_toTwoCellAttachment (i : ι) :
    cellAttachmentCell (attachingMap γ) i ≫ toTwoCellAttachment γ = diskCell γ i := by
  rw [toTwoCellAttachment, cellAttachmentCell_lift]

/-- *Attaching 2-cells along loops is attaching disks.* The isomorphism from the space obtained by
attaching a disk $`\mathbb{D} 2` along each $`\operatorname{attachingMap}(\gamma, i)` to
{lean}`TwoCellAttachment γ`: it is the inclusion on {lean}`X`, and the characteristic map of the
$`i`-th square on the $`i`-th disk, through the homeomorphism {name}`TauCeti.diskHomeomorphCube` of
the disk with the square. -/
def isoCellAttachment : cellAttachment (attachingMap γ) ≅ TopCat.of (TwoCellAttachment γ) where
  hom := toTwoCellAttachment γ
  inv := TopCat.ofHom (lift (cellAttachmentIncl (attachingMap γ)).hom (cellAttachmentHomotopy γ))
  hom_inv_id := by
    refine (cellAttachmentAttachCells _).hom_ext ?_ fun (i : ι) ↦ ?_
    · rw [reassoc_of% cellAttachmentIncl_toTwoCellAttachment γ]
      ext y
      simp
    · have hi := cellAttachmentAttachCells_cell (attachingMap γ) i
      rw [hi, reassoc_of% cellAttachmentCell_toTwoCellAttachment γ i]
      ext z
      rw [ConcreteCategory.comp_apply, diskCell_apply]
      simp only [TopCat.hom_ofHom, lift_cell]
      have hz : (diskHomeomorphCube 2 z 0, diskHomeomorphCube 2 z 1) =
          Homeomorph.piFinTwo (fun _ ↦ I) (diskHomeomorphCube 2 z) := rfl
      rw [cellAttachmentHomotopy_apply, hz, Homeomorph.symm_apply_apply,
        Homeomorph.symm_apply_apply, Category.comp_id]
  inv_hom_id := by
    refine TopCat.hom_ext (hom_ext ?_ fun i ↦ ?_)
    · ext y
      have h := ConcreteCategory.congr_hom (cellAttachmentIncl_toTwoCellAttachment γ) y
      simp only [TopCat.hom_comp, ContinuousMap.comp_apply, TopCat.hom_id, ContinuousMap.id_apply,
        TopCat.hom_ofHom, lift_incl] at h ⊢
      exact h
    · ext q
      simp only [TopCat.hom_comp, ContinuousMap.comp_apply, TopCat.hom_id, ContinuousMap.id_apply,
        TopCat.hom_ofHom, lift_cell]
      rw [cellAttachmentHomotopy_apply]
      refine (ConcreteCategory.congr_hom (cellAttachmentCell_toTwoCellAttachment γ i) _).trans ?_
      rw [diskCell_apply]
      simp

/-- The isomorphism {lean}`isoCellAttachment γ` is the inclusion on {lean}`X`. -/
@[reassoc (attr := simp)]
theorem cellAttachmentIncl_isoCellAttachment_hom :
    cellAttachmentIncl (attachingMap γ) ≫ (isoCellAttachment γ).hom = TopCat.ofHom (incl γ) :=
  cellAttachmentIncl_toTwoCellAttachment γ

/-- The isomorphism {lean}`isoCellAttachment γ` is the characteristic map of the {lean}`i`-th square
on the {lean}`i`-th disk. -/
@[reassoc (attr := simp)]
theorem cellAttachmentCell_isoCellAttachment_hom (i : ι) :
    cellAttachmentCell (attachingMap γ) i ≫ (isoCellAttachment γ).hom =
      diskCell γ i :=
  cellAttachmentCell_toTwoCellAttachment γ i

/-- *Attaching 2-cells along loops in a Hausdorff space gives a Hausdorff space*, since it is an
attachment of disks ({name}`TauCeti.instT2SpaceCellAttachment`). -/
instance instT2Space [T2Space X] : T2Space (TwoCellAttachment γ) :=
  (TopCat.homeoOfIso (isoCellAttachment γ)).t2Space

/-! ### The CW structure -/

/-- {lean}`TwoCellAttachment γ` is obtained from {lean}`X` by attaching 2-disks, in the sense of
Mathlib's categorical {name}`HomotopicalAlgebra.AttachCells` structure, along the inclusion of
{lean}`X`. The cells are the characteristic maps $`\operatorname{diskCell}(\gamma, i)`
({forward}`TauCeti.TwoCellAttachment.attachCells_cell`), indexed by {lean}`ι` through
{forward}`TauCeti.TwoCellAttachment.attachCellsEquiv`. -/
def attachCells :
    HomotopicalAlgebra.AttachCells.{u} (TopCat.RelativeCWComplex.basicCell 2)
      (TopCat.ofHom (incl γ)) :=
  (cellAttachmentAttachCells (attachingMap γ)).ofArrowIso
    (Arrow.isoMk (Iso.refl _) (isoCellAttachment γ) (by simp))

/-- The cells of {lean}`TauCeti.TwoCellAttachment.attachCells γ` are indexed by {lean}`ι`. -/
def attachCellsEquiv : (attachCells γ).ι ≃ ι :=
  Equiv.refl _

/-- The cells of {lean}`TauCeti.TwoCellAttachment.attachCells γ` are the characteristic maps of the
squares, read on the disk. -/
@[simp]
lemma attachCells_cell (i : ι) :
    (attachCells γ).cell ((attachCellsEquiv γ).symm i) = diskCell γ i :=
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (isoCellAttachment γ).hom) (cellAttachmentAttachCells_cell _ i)).trans
      (cellAttachmentCell_isoCellAttachment_hom γ i)

section CWComplex

open Topology.RelCWComplex (map)

variable [T2Space X] [Topology.CWComplex (univ : Set X)]
  (hX : ∀ m, 2 ≤ m → IsEmpty (RelCWComplex.cell (univ : Set X) m))

/-- *Attaching 2-cells to a CW complex of dimension at most one gives a CW complex.* If {lean}`X` is
a Hausdorff CW complex with no cells of dimension at least $`2`, then {lean}`TwoCellAttachment γ` is
a CW complex. Its cells of dimension other than $`2` are the cells of {lean}`X`, included by
{lean}`incl γ` ({forward}`TauCeti.TwoCellAttachment.cwComplexCellEquiv`), and its $`2`-cells are the
attached squares, indexed by {lean}`ι` ({forward}`TauCeti.TwoCellAttachment.cwComplexCellTwoEquiv`).
-/
@[instance_reducible]
def cwComplex : Topology.CWComplex (univ : Set (TwoCellAttachment γ)) :=
  (attachCells γ).toRelativeCWComplex.cwComplexTrans hX fun _ hm ↦
    (attachCells γ).isEmpty_toRelativeCWComplex_attachCells_ι hm.ne _

/-- The {lean}`m`-cells of {name}`TauCeti.TwoCellAttachment.cwComplex` are the {lean}`m`-cells of
{lean}`X` and the cells of {lean}`TauCeti.TwoCellAttachment.attachCells γ` attached in dimension
{lean}`m`. -/
private abbrev cwComplexCellEquiv' (m : ℕ) :
    @RelCWComplex.cell _ _ (univ : Set (TwoCellAttachment γ)) ∅
      (cwComplex γ hX).instRelCWComplex m ≃
      RelCWComplex.cell (univ : Set X) m ⊕
        ((attachCells γ).toRelativeCWComplex.attachCells m (not_isMax m)).ι :=
  TopCat.RelativeCWComplex.cwComplexTransCellEquiv _ _ _ m

/-- The cells of {name}`TauCeti.TwoCellAttachment.cwComplex` of dimension $`m \ne 2` are the cells
of {lean}`X`. -/
def cwComplexCellEquiv {m : ℕ} (hm : m ≠ 2) :
    @RelCWComplex.cell _ _ (univ : Set (TwoCellAttachment γ)) ∅
      (cwComplex γ hX).instRelCWComplex m ≃
      RelCWComplex.cell (univ : Set X) m :=
  haveI := (attachCells γ).isEmpty_toRelativeCWComplex_attachCells_ι hm (not_isMax m)
  (cwComplexCellEquiv' γ hX m).trans (Equiv.sumEmpty _ _)

/-- The $`2`-cells of {name}`TauCeti.TwoCellAttachment.cwComplex` are indexed by {lean}`ι`. -/
def cwComplexCellTwoEquiv :
    @RelCWComplex.cell _ _ (univ : Set (TwoCellAttachment γ)) ∅
      (cwComplex γ hX).instRelCWComplex 2 ≃ ι :=
  haveI := hX 2 le_rfl
  ((cwComplexCellEquiv' γ hX 2).trans (Equiv.emptySum _ _)).trans
    ((attachCells γ).toRelativeCWComplexAttachCellsEquiv.trans (attachCellsEquiv γ))

/-- The characteristic map of a cell of {lean}`X` of dimension $`m \ne 2`, as a cell of
{name}`TauCeti.TwoCellAttachment.cwComplex`, is its characteristic map in {lean}`X` followed by
{lean}`incl γ`. -/
@[simp]
lemma coe_map_cwComplexCellEquiv_symm {m : ℕ} (hm : m ≠ 2)
    (i : RelCWComplex.cell (univ : Set X) m) :
    ⇑(@map _ _ (univ : Set (TwoCellAttachment γ)) ∅ (cwComplex γ hX).instRelCWComplex m
        ((cwComplexCellEquiv γ hX hm).symm i)) = incl γ ∘ map m i :=
  TopCat.RelativeCWComplex.coe_map_cwComplexTransCellEquiv_symm_inl (X := TopCat.of X) _ _ _ m i

/-- The characteristic map of the $`2`-cell indexed by {lean}`i` is the characteristic map
{lean}`TauCeti.TwoCellAttachment.diskCell γ i` of the {lean}`i`-th square, read on the closed unit
ball of the sup norm through the radial homeomorphism {name}`TauCeti.diskHomeomorphClosedBall`. -/
@[simp]
lemma map_cwComplexCellTwoEquiv_symm (i : ι) (y : Metric.closedBall (0 : Fin 2 → ℝ) 1) :
    @map _ _ (univ : Set (TwoCellAttachment γ)) ∅ (cwComplex γ hX).instRelCWComplex 2
        ((cwComplexCellTwoEquiv γ hX).symm i) y =
      diskCell γ i ((diskHomeomorphClosedBall 2).symm y) := by
  have := hX 2 le_rfl
  refine (TopCat.RelativeCWComplex.map_cwComplexTransCellEquiv_symm_inr _ _ _ 2
    ((attachCells γ).toRelativeCWComplexAttachCellsEquiv.symm ((attachCellsEquiv γ).symm i))
    y).trans ?_
  rw [HomotopicalAlgebra.AttachCells.toRelativeCWComplex_cells_ι, Equiv.apply_symm_apply,
    attachCells_cell]

end CWComplex

end TwoCellAttachment

end TauCeti
