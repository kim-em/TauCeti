/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.KnotTheory.Grid.Diagram.Basic
public import TauCeti.KnotTheory.Grid.Rotation

import TauCeti.Data.Fin.SuccAbove
import scripts.DocRoles

set_option doc.verso true

/-!
# Elementary grid stabilization moves

A grid stabilization inserts one row and one column near a marking. In the resulting local
$`2 \times 2` block, the chosen marking is split across two opposite corners and one marking of the
other type occupies a third corner. Deleting the new row and column recovers the original
diagram.

This file first gives the two permutation operations underlying this construction.
{forward (full := TauCeti.GridState.insertPoint)}`GridState.insertPoint` inserts one point at the
intersection of the new row and column, while
{forward (full := TauCeti.GridState.splitPoint)}`GridState.splitPoint` replaces a chosen old point
by the other two corners of that local block. It then constructs stabilizations that split either an
$`O`- or an $`X`-marking.

The predicates
{forward (full := TauCeti.GridDiagram.IsOStabilization)}`GridDiagram.IsOStabilization` and
{forward (full := TauCeti.GridDiagram.IsXStabilization)}`GridDiagram.IsXStabilization` require the
new row and column to be cyclically adjacent to the row and column of the split marking. Allowing
either cyclic orientation in each coordinate gives the four corner types for each marking, hence the
eight standard stabilization types.
{forward (full := TauCeti.GridDiagram.IsStabilization)}`GridDiagram.IsStabilization` combines the
two marking types, and
{forward (full := TauCeti.GridDiagram.IsDestabilization)}`GridDiagram.IsDestabilization` reverses
the relation.

## Main definitions

* {forward}`TauCeti.GridState.insertPoint`: insert a point into a permutation graph.
* {forward}`TauCeti.GridState.splitPoint`: split one old point across the other corners of an
  inserted row and column.
* {forward}`TauCeti.GridDiagram.stabilizeO`, {forward}`TauCeti.GridDiagram.stabilizeX`: the two
  marking-level stabilization constructions.
* {forward}`TauCeti.GridDiagram.IsStabilization`, {forward}`TauCeti.GridDiagram.IsDestabilization`:
  elementary stabilization and destabilization relations.

## Main results

* {forward}`TauCeti.GridDiagram.stabilizeO_castSucc_eq_stabilizeX_succ` and
  {forward}`TauCeti.GridDiagram.stabilizeO_succ_eq_stabilizeX_castSucc`: with the new column next to
  the split column, an $`O`-stabilization is the $`X`-stabilization of the same column with the new
  column on the other side.
* {forward}`TauCeti.GridDiagram.stabilizeX_castSucc_swapColumns` and
  {forward}`TauCeti.GridDiagram.stabilizeX_swapRows`: swapping the new column or row of an
  $`X`-stabilization with an adjacent old one moves it to the other side.
* {forward}`TauCeti.GridDiagram.rotate_stabilizeX_succ`: reversing both coordinates exchanges the
  two corner types of $`X`-stabilization, whose new $`O`-marking is the north-east or the south-west
  corner of the new block.
* {forward}`TauCeti.GridDiagram.stabilizeX_last_relabelRows`,
  {forward}`TauCeti.GridDiagram.stabilizeX_last_relabelColumns` and
  {forward}`TauCeti.GridDiagram.stabilizeO_last_relabelColumns`: a cyclic permutation moves a new
  last row or column to the front.

## References

Stabilization is one of the grid moves modulo which a grid diagram presents a link. The local
three-marking construction and its eight types follow Ozsváth--Stipsicz--Szabó, *Grid Homology for
Knots and Links*, Chapter 3.
-/

public section

namespace TauCeti

namespace GridState

variable {n : ℕ}

/-- Insert a new point {lean}`(newColumn, newRow)` into a grid state.

Every old point {lean}`fun c => (c, x c)` is sent to
{lean}`fun c => (newColumn.succAbove c, newRow.succAbove (x c))`. -/
def insertPoint (x : GridState n) (newColumn newRow : Fin (n + 1)) : GridState (n + 1) where
  toPerm :=
    (finSuccEquiv' newColumn).trans
      ((Equiv.optionCongr x.toPerm).trans (finSuccEquiv' newRow).symm)

/-- The inserted column contains the inserted row. -/
@[simp]
theorem insertPoint_apply_newColumn (x : GridState n) (newColumn newRow : Fin (n + 1)) :
    x.insertPoint newColumn newRow newColumn = newRow := by
  simp [insertPoint]

/-- An old column contains the embedded image of its old row after inserting a point. -/
@[simp]
theorem insertPoint_apply_succAbove (x : GridState n) (newColumn newRow : Fin (n + 1)) (c : Fin n) :
    x.insertPoint newColumn newRow (newColumn.succAbove c) =
      newRow.succAbove (x c) := by
  simp [insertPoint]

/-- Inserting the same point into two grid states gives equal states only if the states were
equal. -/
theorem insertPoint_injective (newColumn newRow : Fin (n + 1)) :
    Function.Injective fun x : GridState n => x.insertPoint newColumn newRow := by
  intro x y h
  refine GridState.ext fun c => newRow.succAbove_right_injective ?_
  simpa using congrArg (fun z : GridState (n + 1) => z (newColumn.succAbove c)) h

/-- Every grid state containing the point {lean}`(newColumn, newRow)` is obtained by inserting that
point into a grid state of the smaller grid. -/
theorem exists_insertPoint_eq {newColumn newRow : Fin (n + 1)} {y : GridState (n + 1)}
    (h : y newColumn = newRow) : ∃ x : GridState n, x.insertPoint newColumn newRow = y := by
  let e : Equiv.Perm (Option (Fin n)) :=
    (finSuccEquiv' newColumn).symm.trans (y.toPerm.trans (finSuccEquiv' newRow))
  have hnone : e none = none := by
    simp only [e, Equiv.trans_apply, finSuccEquiv'_symm_none, finSuccEquiv'_eq_none]
    exact h.symm
  refine ⟨⟨Equiv.removeNone e⟩, GridState.ext fun c => ?_⟩
  induction c using Fin.succAboveCases newColumn with
  | x => simp [h]
  | p c =>
    have hsome : some (Equiv.removeNone e c) = e (some c) :=
      Equiv.removeNone_some e (Option.ne_none_iff_exists'.mp fun hc =>
        Option.some_ne_none c (e.injective (hc.trans hnone.symm)))
    simpa [e] using congrArg (finSuccEquiv' newRow).symm hsome

/-- Split the point in column {lean}`splitColumn` across an inserted row and column.

The old point at {lean}`(splitColumn, x splitColumn)` is replaced by the two points
{lean}`(newColumn, newRow.succAbove (x splitColumn))` and
{lean}`(newColumn.succAbove splitColumn, newRow)`. All other old points are embedded as in
{name}`GridState.insertPoint`. -/
def splitPoint (x : GridState n) (newColumn newRow : Fin (n + 1))
    (splitColumn : Fin n) : GridState (n + 1) :=
  (x.insertPoint newColumn newRow).swapColumns newColumn
    (newColumn.succAbove splitColumn)

/-- The new column of a split point contains the embedded old row of the split point. -/
@[simp]
theorem splitPoint_apply_newColumn (x : GridState n) (newColumn newRow : Fin (n + 1))
    (splitColumn : Fin n) :
    x.splitPoint newColumn newRow splitColumn newColumn =
      newRow.succAbove (x splitColumn) := by
  simp [splitPoint]

/-- The embedded old column of a split point contains the new row. -/
@[simp]
theorem splitPoint_apply_splitColumn (x : GridState n) (newColumn newRow : Fin (n + 1))
    (splitColumn : Fin n) :
    x.splitPoint newColumn newRow splitColumn (newColumn.succAbove splitColumn) =
      newRow := by
  simp [splitPoint]

/-- When the new column is inserted immediately before the split column, the split column moves
to its successor and contains the new row. -/
@[simp]
theorem splitPoint_castSucc_apply_succ (x : GridState n) (newRow : Fin (n + 1))
    (splitColumn : Fin n) :
    x.splitPoint splitColumn.castSucc newRow splitColumn splitColumn.succ = newRow := by
  simpa using x.splitPoint_apply_splitColumn splitColumn.castSucc newRow splitColumn

/-- Away from the split column, {name}`splitPoint` embeds old points in the inserted grid. -/
@[simp]
theorem splitPoint_apply_succAbove (x : GridState n) (newColumn newRow : Fin (n + 1))
    (splitColumn c : Fin n) :
    x.splitPoint newColumn newRow splitColumn (newColumn.succAbove c) =
      if c = splitColumn then newRow else newRow.succAbove (x c) := by
  by_cases h : c = splitColumn
  · subst c
    simp
  · rw [splitPoint, swapColumns_apply,
      Equiv.swap_apply_of_ne_of_ne (newColumn.succAbove_ne c)
        (fun hc ↦ h (Fin.succAbove_right_injective hc))]
    simpa using h

/-- After inserting a point, the new row is occupied only in the new column. -/
@[simp]
theorem insertPoint_apply_eq_iff (x : GridState n) (newColumn newRow c : Fin (n + 1)) :
    x.insertPoint newColumn newRow c = newRow ↔ c = newColumn := by
  refine ⟨fun h ↦ (x.insertPoint newColumn newRow).toPerm.injective ?_, ?_⟩
  · exact h.trans (by simp)
  · rintro rfl
    simp

/-- After splitting a point, the new row is occupied only in the embedded split column. -/
@[simp]
theorem splitPoint_apply_eq_iff (x : GridState n) (newColumn newRow : Fin (n + 1))
    (splitColumn : Fin n) (c : Fin (n + 1)) :
    x.splitPoint newColumn newRow splitColumn c = newRow ↔ c = newColumn.succAbove splitColumn := by
  refine ⟨fun h ↦ (x.splitPoint newColumn newRow splitColumn).toPerm.injective ?_, ?_⟩
  · exact h.trans (by simp)
  · rintro rfl
    simp

/-- Column {lean}`c` of {lean}`x` with a point split across an inserted row and column differs from
column {lean}`c` of {lean}`y` with a point inserted at their intersection, as soon as {lean}`x` and
{lean}`y` differ in the old column embedded as {lean}`c` (if any), apart from the split column. -/
theorem splitPoint_apply_ne_insertPoint_apply {x y : GridState n} {newColumn newRow : Fin (n + 1)}
    {splitColumn : Fin n} {c : Fin (n + 1)}
    (h : ∀ i ≠ splitColumn, newColumn.succAbove i = c → x i ≠ y i) :
    x.splitPoint newColumn newRow splitColumn c ≠ y.insertPoint newColumn newRow c := by
  induction c using Fin.succAboveCases newColumn with
  | x =>
    simpa only [splitPoint_apply_newColumn, insertPoint_apply_newColumn] using
      newRow.succAbove_ne (x splitColumn)
  | p i =>
    by_cases hi : i = splitColumn
    · subst i
      simpa only [splitPoint_apply_splitColumn, insertPoint_apply_succAbove] using
        (newRow.succAbove_ne (y splitColumn)).symm
    · simp only [splitPoint_apply_succAbove, insertPoint_apply_succAbove, ite_eq_right hi]
      exact fun h' ↦ h i hi rfl (Fin.succAbove_right_injective h')

/-- Splitting the point of column {lean}`s` across a column inserted just before it is inserting the
point {lean}`(s.succ, newRow)`: the old point of column {lean}`s` moves to the new column
{lean}`s.castSucc`, and every other column is embedded alike by {lean}`s.castSucc.succAbove` and
{lean}`s.succ.succAbove`. -/
theorem splitPoint_castSucc_eq_insertPoint (x : GridState n) (s : Fin n)
    (newRow : Fin (n + 1)) :
    x.splitPoint s.castSucc newRow s = x.insertPoint s.succ newRow := by
  refine GridState.ext fun c => ?_
  induction c using Fin.succAboveCases s.castSucc with
  | x => rw [splitPoint_apply_newColumn, ← Fin.succAbove_succ_self, insertPoint_apply_succAbove]
  | p c =>
    rw [splitPoint_apply_succAbove]
    split_ifs with hc
    · rw [hc, Fin.succAbove_castSucc_self, insertPoint_apply_newColumn]
    · rcases lt_or_gt_of_ne hc with h | h
      · rw [Fin.succAbove_castSucc_of_lt _ _ h, ← Fin.succAbove_succ_of_le _ _ h.le,
          insertPoint_apply_succAbove]
      · rw [Fin.succAbove_castSucc_of_le _ _ h.le, ← Fin.succAbove_succ_of_lt _ _ h,
          insertPoint_apply_succAbove]

/-- Splitting the point of column {lean}`s` across a column inserted just after it is inserting the
point {lean}`(s.castSucc, newRow)`: the old point of column {lean}`s` moves to the new column
{lean}`s.succ`. -/
theorem splitPoint_succ_eq_insertPoint (x : GridState n) (s : Fin n) (newRow : Fin (n + 1)) :
    x.splitPoint s.succ newRow s = x.insertPoint s.castSucc newRow := by
  rw [splitPoint, Fin.succAbove_succ_self, swapColumns_comm,
    ← x.splitPoint_castSucc_eq_insertPoint, splitPoint, Fin.succAbove_castSucc_self,
    swapColumns_swapColumns]

/-- Swapping an inserted column {lean}`s.castSucc` with the old column {lean}`s` just after it moves
the inserted column to {lean}`s.succ`. -/
theorem insertPoint_castSucc_swapColumns (x : GridState n) (s : Fin n) (newRow : Fin (n + 1)) :
    (x.insertPoint s.castSucc newRow).swapColumns s.castSucc s.succ =
      x.insertPoint s.succ newRow := by
  simpa only [splitPoint, Fin.succAbove_castSucc_self] using
    x.splitPoint_castSucc_eq_insertPoint s newRow

/-- Swapping an inserted column {lean}`s.succ` with the old column {lean}`s` just before it moves
the inserted column to {lean}`s.castSucc`. -/
theorem insertPoint_succ_swapColumns (x : GridState n) (s : Fin n) (newRow : Fin (n + 1)) :
    (x.insertPoint s.succ newRow).swapColumns s.castSucc s.succ =
      x.insertPoint s.castSucc newRow := by
  simpa only [splitPoint, Fin.succAbove_succ_self, swapColumns_comm] using
    x.splitPoint_succ_eq_insertPoint s newRow

/-- Reflecting in the diagonal exchanges the roles of the inserted row and column. -/
theorem transpose_insertPoint (x : GridState n) (newColumn newRow : Fin (n + 1)) :
    (x.insertPoint newColumn newRow).transpose = x.transpose.insertPoint newRow newColumn :=
  GridState.ext fun r ↦ by simp [insertPoint, transpose, Equiv.optionCongr_symm]

/-- Diagonal reflection splits the transposed point across the exchanged row and column. -/
theorem transpose_splitPoint (x : GridState n) (newColumn newRow : Fin (n + 1))
    (splitColumn : Fin n) :
    (x.splitPoint newColumn newRow splitColumn).transpose =
      x.transpose.splitPoint newRow newColumn (x splitColumn) := by
  refine GridState.ext fun r ↦ ?_
  apply (x.splitPoint newColumn newRow splitColumn).toPerm.injective
  rw [apply_transpose_apply]
  induction r using Fin.succAboveCases newRow with
  | x => simp
  | p r =>
    by_cases hr : r = x splitColumn
    · subst r
      simp
    · have hc : x.toPerm.symm r ≠ splitColumn := fun h ↦ hr ((Equiv.symm_apply_eq x.toPerm).mp h)
      simp [hr, hc]

/-- Reversing both coordinates of a grid state with an inserted point reverses the coordinates of
the inserted point. -/
theorem rotate_insertPoint (x : GridState n) (newColumn newRow : Fin (n + 1)) :
    (x.insertPoint newColumn newRow).rotate = x.rotate.insertPoint newColumn.rev newRow.rev := by
  refine GridState.ext fun c ↦ ?_
  induction c using Fin.succAboveCases newColumn.rev with
  | x => rw [rotate_apply, Fin.rev_rev, insertPoint_apply_newColumn, insertPoint_apply_newColumn]
  | p i =>
    rw [rotate_apply, Fin.rev_succAbove, Fin.rev_rev, insertPoint_apply_succAbove,
      Fin.rev_succAbove, insertPoint_apply_succAbove, rotate_apply]

/-- Reversing both coordinates of a grid state with a split point reverses the inserted row and
column and the split column. -/
theorem rotate_splitPoint (x : GridState n) (newColumn newRow : Fin (n + 1))
    (splitColumn : Fin n) :
    (x.splitPoint newColumn newRow splitColumn).rotate =
      x.rotate.splitPoint newColumn.rev newRow.rev splitColumn.rev := by
  rw [splitPoint, splitPoint, swapColumns_rotate, rotate_insertPoint, Fin.rev_succAbove]

/-- Swapping an inserted row {lean}`k.castSucc` with the old row {lean}`k` just above it moves the
inserted row to {lean}`k.succ`. -/
theorem insertPoint_swapRows (x : GridState n) (newColumn : Fin (n + 1)) (k : Fin n) :
    (x.insertPoint newColumn k.castSucc).swapRows k.castSucc k.succ =
      x.insertPoint newColumn k.succ := by
  refine GridState.ext fun c ↦ ?_
  induction c using Fin.succAboveCases newColumn with
  | x => simp
  | p c => simp [Fin.swap_castSucc_succ_succAbove]

/-- Swapping an inserted row {lean}`k.castSucc` with the old row {lean}`k` just above it moves the
inserted row of a split point to {lean}`k.succ`. -/
theorem splitPoint_swapRows (x : GridState n) (newColumn : Fin (n + 1)) (k s : Fin n) :
    (x.splitPoint newColumn k.castSucc s).swapRows k.castSucc k.succ =
      x.splitPoint newColumn k.succ s := by
  refine GridState.ext fun c ↦ ?_
  induction c using Fin.succAboveCases newColumn with
  | x => simp [Fin.swap_castSucc_succ_succAbove]
  | p c =>
    simp only [swapRows_apply, splitPoint_apply_succAbove]
    split_ifs <;> simp [Fin.swap_castSucc_succ_succAbove]

/-- Cyclically permuting the rows moves an inserted top row to the bottom. -/
theorem insertPoint_last_relabelRows (x : GridState n) (newColumn : Fin (n + 1)) :
    (x.insertPoint newColumn (Fin.last n)).relabelRows (finRotate (n + 1)) =
      x.insertPoint newColumn 0 := by
  refine GridState.ext fun c ↦ ?_
  induction c using Fin.succAboveCases newColumn with
  | x => simp
  | p c => simp [finRotate_apply, Fin.coeSucc_eq_succ]

/-- Cyclically permuting the rows moves the inserted top row of a split point to the bottom. -/
theorem splitPoint_last_relabelRows (x : GridState n) (newColumn : Fin (n + 1)) (s : Fin n) :
    (x.splitPoint newColumn (Fin.last n) s).relabelRows (finRotate (n + 1)) =
      x.splitPoint newColumn 0 s := by
  refine GridState.ext fun c ↦ ?_
  induction c using Fin.succAboveCases newColumn with
  | x => simp [finRotate_apply, Fin.coeSucc_eq_succ]
  | p c =>
    simp only [relabelRows_apply, splitPoint_apply_succAbove]
    split_ifs <;> simp [finRotate_apply, Fin.coeSucc_eq_succ]

/-- Cyclically permuting the columns moves an inserted last column to the front. -/
theorem insertPoint_last_relabelColumns (x : GridState n) (newRow : Fin (n + 1)) :
    (x.insertPoint (Fin.last n) newRow).relabelColumns (finRotate (n + 1)) =
      x.insertPoint 0 newRow := by
  refine GridState.ext fun c ↦ ?_
  induction c using Fin.cases with
  | zero =>
    rw [relabelColumns_apply, (Equiv.symm_apply_eq _).mpr finRotate_last.symm,
      insertPoint_apply_newColumn, insertPoint_apply_newColumn]
  | succ c =>
    rw [relabelColumns_apply,
      (Equiv.symm_apply_eq _).mpr (by rw [finRotate_apply, Fin.coeSucc_eq_succ]),
      ← Fin.succAbove_last_apply, ← Fin.succAbove_zero_apply, insertPoint_apply_succAbove,
      insertPoint_apply_succAbove]

/-- Cyclically permuting the columns moves the inserted last column of a split point to the
front. -/
theorem splitPoint_last_relabelColumns (x : GridState n) (newRow : Fin (n + 1)) (s : Fin n) :
    (x.splitPoint (Fin.last n) newRow s).relabelColumns (finRotate (n + 1)) =
      x.splitPoint 0 newRow s := by
  refine GridState.ext fun c ↦ ?_
  induction c using Fin.cases with
  | zero =>
    rw [relabelColumns_apply, (Equiv.symm_apply_eq _).mpr finRotate_last.symm,
      splitPoint_apply_newColumn, splitPoint_apply_newColumn]
  | succ c =>
    rw [relabelColumns_apply,
      (Equiv.symm_apply_eq _).mpr (by rw [finRotate_apply, Fin.coeSucc_eq_succ]),
      ← Fin.succAbove_last_apply, ← Fin.succAbove_zero_apply, splitPoint_apply_succAbove,
      splitPoint_apply_succAbove]

end GridState

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- Stabilize a grid diagram by splitting the {name}`O`-marking in {lean}`splitColumn`.

The {name}`O` state uses the two off-diagonal corners of the inserted row and column, while the new
{name}`X`-marking occupies their intersection. The elementary-move predicate below separately
requires the inserted row and column to be adjacent to the split marking. -/
def stabilizeO (newColumn newRow : Fin (n + 1)) (splitColumn : Fin n) :
    GridDiagram (n + 1) where
  O := G.O.splitPoint newColumn newRow splitColumn
  X := G.X.insertPoint newColumn newRow
  disjoint _ := GridState.splitPoint_apply_ne_insertPoint_apply fun i _ _ ↦ G.disjoint i

/-- Stabilize a grid diagram by splitting the {name}`X`-marking in {lean}`splitColumn`.

The {name}`X` state uses the two off-diagonal corners of the inserted row and column, while the new
{name}`O`-marking occupies their intersection. The elementary-move predicate below separately
requires the inserted row and column to be adjacent to the split marking. -/
def stabilizeX (newColumn newRow : Fin (n + 1)) (splitColumn : Fin n) :
    GridDiagram (n + 1) where
  O := G.O.insertPoint newColumn newRow
  X := G.X.splitPoint newColumn newRow splitColumn
  disjoint _ := Ne.symm <| GridState.splitPoint_apply_ne_insertPoint_apply fun i _ _ ↦
    (G.disjoint i).symm

/-- The {name}`O` state of an {name}`O`-stabilization is obtained by splitting the chosen
{name}`O`-marking. -/
@[simp]
theorem stabilizeO_O (newColumn newRow : Fin (n + 1)) (splitColumn : Fin n) :
    (G.stabilizeO newColumn newRow splitColumn).O =
      G.O.splitPoint newColumn newRow splitColumn :=
  (rfl)

/-- The {name}`X` state of an {name}`O`-stabilization is obtained by inserting the new
{name}`X`-marking. -/
@[simp]
theorem stabilizeO_X (newColumn newRow : Fin (n + 1)) (splitColumn : Fin n) :
    (G.stabilizeO newColumn newRow splitColumn).X =
      G.X.insertPoint newColumn newRow :=
  (rfl)

/-- The {name}`O` state of an {name}`X`-stabilization is obtained by inserting the new
{name}`O`-marking. -/
@[simp]
theorem stabilizeX_O (newColumn newRow : Fin (n + 1)) (splitColumn : Fin n) :
    (G.stabilizeX newColumn newRow splitColumn).O =
      G.O.insertPoint newColumn newRow :=
  (rfl)

/-- The {name}`X` state of an {name}`X`-stabilization is obtained by splitting the chosen
{name}`X`-marking. -/
@[simp]
theorem stabilizeX_X (newColumn newRow : Fin (n + 1)) (splitColumn : Fin n) :
    (G.stabilizeX newColumn newRow splitColumn).X =
      G.X.splitPoint newColumn newRow splitColumn :=
  (rfl)

/-- In the stabilization splitting the {name}`X`-marking of column {lean}`s`, the row
{lean}`(G.X s).castSucc` carries its {name}`O`-marking only in the new column {lean}`s.castSucc`. -/
theorem stabilizeX_O_eq_castSucc_iff (s : Fin n) (c : Fin (n + 1)) :
    (G.O.insertPoint s.castSucc (G.X s).castSucc) c = (G.X s).castSucc ↔
      c = s.castSucc := by
  simp

/-- In the stabilization splitting the {name}`X`-marking of column {lean}`s`, the row
{lean}`(G.X s).castSucc` carries its {name}`X`-marking only in the column {lean}`s.succ`. -/
theorem stabilizeX_X_eq_castSucc_iff (s : Fin n) (c : Fin (n + 1)) :
    (G.X.splitPoint s.castSucc (G.X s).castSucc s) c = (G.X s).castSucc ↔
      c = s.succ := by
  simp

/-- In the stabilization splitting the {name}`X`-marking of column {lean}`s`, the {name}`X`-marking
of each column collapses under {name}`Fin.predAbove` onto the {name}`X`-marking of {lean}`G` in the
collapsed column: both {name}`X`-markings of the new block collapse onto the split marking. -/
theorem predAbove_X_stabilizeX (s : Fin n) (c : Fin (n + 1)) :
    (G.X s).predAbove ((G.stabilizeX s.castSucc (G.X s).castSucc s).X c) =
      G.X (s.predAbove c) := by
  induction c using Fin.succAboveCases s.castSucc with
  | x => simp
  | p i =>
    rw [stabilizeX_X, GridState.splitPoint_apply_succAbove, Fin.predAbove_succAbove]
    split_ifs with h
    · simp [h]
    · exact Fin.predAbove_succAbove _ _

/-- Reversing both coordinates of an {name}`O`-stabilization reverses the inserted row and column
and the split column. -/
theorem rotate_stabilizeO (newColumn newRow : Fin (n + 1)) (splitColumn : Fin n) :
    (G.stabilizeO newColumn newRow splitColumn).rotate =
      G.rotate.stabilizeO newColumn.rev newRow.rev splitColumn.rev := by
  ext c <;> simp [GridState.rotate_insertPoint, GridState.rotate_splitPoint]

/-- Reversing both coordinates of an {name}`X`-stabilization reverses the inserted row and column
and the split column. -/
theorem rotate_stabilizeX (newColumn newRow : Fin (n + 1)) (splitColumn : Fin n) :
    (G.stabilizeX newColumn newRow splitColumn).rotate =
      G.rotate.stabilizeX newColumn.rev newRow.rev splitColumn.rev := by
  ext c <;> simp [GridState.rotate_insertPoint, GridState.rotate_splitPoint]

/-- The half-turn exchanges the two corner types of {name}`X`-stabilization: the stabilization of
{lean}`G` whose new {name}`O`-marking is the north-east corner of the new block is carried to the
stabilization of {lean}`G.rotate` whose new {name}`O`-marking is the south-west corner. -/
theorem rotate_stabilizeX_succ (s : Fin n) :
    (G.stabilizeX s.succ (G.X s).succ s).rotate =
      G.rotate.stabilizeX s.rev.castSucc (G.rotate.X s.rev).castSucc s.rev := by
  rw [rotate_stabilizeX, Fin.rev_succ, Fin.rev_succ, rotate_X, GridState.rotate_apply, Fin.rev_rev]

/-- Exchanging the marking types turns an {name}`O`-stabilization into an {name}`X`-stabilization.
-/
@[simp]
theorem stabilizeO_swapMarkings (newColumn newRow : Fin (n + 1)) (splitColumn : Fin n) :
    (G.stabilizeO newColumn newRow splitColumn).swapMarkings =
      G.swapMarkings.stabilizeX newColumn newRow splitColumn := by
  ext c <;> simp

/-- Exchanging the marking types turns an {name}`X`-stabilization into an {name}`O`-stabilization.
-/
@[simp]
theorem stabilizeX_swapMarkings (newColumn newRow : Fin (n + 1)) (splitColumn : Fin n) :
    (G.stabilizeX newColumn newRow splitColumn).swapMarkings =
      G.swapMarkings.stabilizeO newColumn newRow splitColumn := by
  ext c <;> simp

/-- With the new column inserted just before the split column, the {name}`X` state of an
{name}`X`-stabilization inserts its point in the column {lean}`s.succ` of the split marking. -/
theorem stabilizeX_castSucc_X (s : Fin n) (newRow : Fin (n + 1)) :
    (G.stabilizeX s.castSucc newRow s).X = G.X.insertPoint s.succ newRow := by
  rw [stabilizeX_X, GridState.splitPoint_castSucc_eq_insertPoint]

/-- With the new column inserted just after the split column, the {name}`X` state of an
{name}`X`-stabilization inserts its point in the column {lean}`s.castSucc` of the split marking. -/
theorem stabilizeX_succ_X (s : Fin n) (newRow : Fin (n + 1)) :
    (G.stabilizeX s.succ newRow s).X = G.X.insertPoint s.castSucc newRow := by
  rw [stabilizeX_X, GridState.splitPoint_succ_eq_insertPoint]

/-- In the stabilization splitting the {name}`X`-marking of column {lean}`s` with a new column just
before it, the {name}`X`-marking state has its point {lean}`(G.X s).succ` in the new column
{lean}`s.castSucc`. -/
theorem stabilizeX_X_castSucc (s : Fin n) :
    (G.stabilizeX s.castSucc (G.X s).castSucc s).X s.castSucc = (G.X s).succ := by
  have h := G.X.insertPoint_apply_succAbove s.succ (G.X s).castSucc s
  rwa [Fin.succAbove_succ_self, Fin.succAbove_castSucc_self,
    ← GridState.splitPoint_castSucc_eq_insertPoint, ← stabilizeX_X] at h

/-- In the stabilization splitting the {name}`X`-marking of column {lean}`s` with a new column just
before it, exchanging the two points of the {name}`X`-marking state in the new block gives the
{name}`X`-marking state of {lean}`G` with the center {lean}`(s.succ, (G.X s).succ)` of the block
inserted. -/
theorem stabilizeX_X_swapColumns (s : Fin n) :
    (G.stabilizeX s.castSucc (G.X s).castSucc s).X.swapColumns s.succ s.castSucc =
      G.X.insertPoint s.succ (G.X s).succ := by
  rw [GridState.swapColumns_eq_swapRows, stabilizeX_X_castSucc, stabilizeX_X,
    GridState.splitPoint_castSucc_eq_insertPoint, GridState.insertPoint_apply_newColumn,
    GridState.insertPoint_swapRows]

/-- In the stabilization splitting the {name}`X`-marking of column {lean}`s` with a new column just
before it, the {name}`X`-marking state does not contain the center {lean}`(s.succ, (G.X s).succ)` of
the new block. -/
theorem stabilizeX_X_succ_ne (s : Fin n) :
    (G.stabilizeX s.castSucc (G.X s).castSucc s).X s.succ ≠ (G.X s).succ := by
  rw [stabilizeX_X, GridState.splitPoint_castSucc_apply_succ]
  exact Fin.castSucc_lt_succ.ne

/-- Splitting the {name}`O`-marking of column {lean}`s` with a new column just before it gives the
same diagram as splitting its {name}`X`-marking with a new column just after it: both put an
{name}`O` at {lean}`(s.succ, newRow)` and an {name}`X` at {lean}`(s.castSucc, newRow)`. -/
theorem stabilizeO_castSucc_eq_stabilizeX_succ (s : Fin n) (newRow : Fin (n + 1)) :
    G.stabilizeO s.castSucc newRow s = G.stabilizeX s.succ newRow s := by
  ext1
  · rw [stabilizeO_O, stabilizeX_O, GridState.splitPoint_castSucc_eq_insertPoint]
  · rw [stabilizeO_X, stabilizeX_succ_X]

/-- Splitting the {name}`O`-marking of column {lean}`s` with a new column just after it gives the
same diagram as splitting its {name}`X`-marking with a new column just before it. -/
theorem stabilizeO_succ_eq_stabilizeX_castSucc (s : Fin n) (newRow : Fin (n + 1)) :
    G.stabilizeO s.succ newRow s = G.stabilizeX s.castSucc newRow s := by
  ext1
  · rw [stabilizeO_O, stabilizeX_O, GridState.splitPoint_succ_eq_insertPoint]
  · rw [stabilizeO_X, stabilizeX_castSucc_X]

/-- Swapping the two columns of the new block exchanges the {name}`X`-stabilizations with the new
column on either side of the split column. -/
theorem stabilizeX_castSucc_swapColumns (s : Fin n) (newRow : Fin (n + 1)) :
    (G.stabilizeX s.castSucc newRow s).swapColumns s.castSucc s.succ =
      G.stabilizeX s.succ newRow s := by
  ext1
  · rw [swapColumns_O, stabilizeX_O, stabilizeX_O,
      GridState.insertPoint_castSucc_swapColumns]
  · rw [swapColumns_X, stabilizeX_castSucc_X, stabilizeX_succ_X,
      GridState.insertPoint_succ_swapColumns]

/-- Swapping the new row {lean}`k.castSucc` of an {name}`X`-stabilization with the old row {lean}`k`
just above it moves the new row to {lean}`k.succ`. -/
theorem stabilizeX_swapRows (newColumn : Fin (n + 1)) (k s : Fin n) :
    (G.stabilizeX newColumn k.castSucc s).swapRows k.castSucc k.succ =
      G.stabilizeX newColumn k.succ s := by
  ext1
  · rw [swapRows_O, stabilizeX_O, stabilizeX_O, GridState.insertPoint_swapRows]
  · rw [swapRows_X, stabilizeX_X, stabilizeX_X, GridState.splitPoint_swapRows]

/-- Cyclically permuting the rows moves the new top row of an {name}`X`-stabilization to the
bottom. -/
theorem stabilizeX_last_relabelRows (newColumn : Fin (n + 1)) (s : Fin n) :
    (G.stabilizeX newColumn (Fin.last n) s).relabelRows (finRotate (n + 1)) =
      G.stabilizeX newColumn 0 s := by
  ext1
  · rw [relabelRows_O, stabilizeX_O, stabilizeX_O, GridState.insertPoint_last_relabelRows]
  · rw [relabelRows_X, stabilizeX_X, stabilizeX_X, GridState.splitPoint_last_relabelRows]

/-- Cyclically permuting the columns moves the new last column of an {name}`X`-stabilization to the
front. -/
theorem stabilizeX_last_relabelColumns (newRow : Fin (n + 1)) (s : Fin n) :
    (G.stabilizeX (Fin.last n) newRow s).relabelColumns (finRotate (n + 1)) =
      G.stabilizeX 0 newRow s := by
  ext1
  · rw [relabelColumns_O, stabilizeX_O, stabilizeX_O,
      GridState.insertPoint_last_relabelColumns]
  · rw [relabelColumns_X, stabilizeX_X, stabilizeX_X,
      GridState.splitPoint_last_relabelColumns]

/-- Cyclically permuting the columns moves the new last column of an {name}`O`-stabilization to the
front. -/
theorem stabilizeO_last_relabelColumns (newRow : Fin (n + 1)) (s : Fin n) :
    (G.stabilizeO (Fin.last n) newRow s).relabelColumns (finRotate (n + 1)) =
      G.stabilizeO 0 newRow s := by
  ext1
  · rw [relabelColumns_O, stabilizeO_O, stabilizeO_O,
      GridState.splitPoint_last_relabelColumns]
  · rw [relabelColumns_X, stabilizeO_X, stabilizeO_X,
      GridState.insertPoint_last_relabelColumns]

/-- Two grid diagrams differ by an elementary stabilization that splits an {name}`O`-marking.

The new column is cyclically adjacent to the embedded split column, and the new row is cyclically
adjacent to the embedded row of its {name}`O`-marking. The two disjunctions independently choose the
cyclic orientation, giving the four {name}`O`-stabilization corner types. -/
def IsOStabilization (G : GridDiagram n) (G' : GridDiagram (n + 1)) : Prop :=
  ∃ newColumn newRow splitColumn,
    (finRotate (n + 1) newColumn = newColumn.succAbove splitColumn ∨
      finRotate (n + 1) (newColumn.succAbove splitColumn) = newColumn) ∧
    (finRotate (n + 1) newRow = newRow.succAbove (G.O splitColumn) ∨
      finRotate (n + 1) (newRow.succAbove (G.O splitColumn)) = newRow) ∧
    G' = G.stabilizeO newColumn newRow splitColumn

/-- An elementary {name}`O`-stabilization is the {name}`O`-stabilization construction at a new row
and column cyclically adjacent to the split marking. -/
theorem isOStabilization_iff (G : GridDiagram n) (G' : GridDiagram (n + 1)) :
    IsOStabilization G G' ↔ ∃ newColumn newRow splitColumn,
      (finRotate (n + 1) newColumn = newColumn.succAbove splitColumn ∨
        finRotate (n + 1) (newColumn.succAbove splitColumn) = newColumn) ∧
      (finRotate (n + 1) newRow = newRow.succAbove (G.O splitColumn) ∨
        finRotate (n + 1) (newRow.succAbove (G.O splitColumn)) = newRow) ∧
      G' = G.stabilizeO newColumn newRow splitColumn :=
  Iff.rfl

/-- A local {name}`O`-stabilization construction is an elementary {name}`O`-stabilization. -/
theorem isOStabilization_stabilizeO (newColumn newRow : Fin (n + 1)) (splitColumn : Fin n)
    (hColumn : finRotate (n + 1) newColumn = newColumn.succAbove splitColumn ∨
      finRotate (n + 1) (newColumn.succAbove splitColumn) = newColumn)
    (hRow : finRotate (n + 1) newRow = newRow.succAbove (G.O splitColumn) ∨
      finRotate (n + 1) (newRow.succAbove (G.O splitColumn)) = newRow) :
    IsOStabilization G (G.stabilizeO newColumn newRow splitColumn) :=
  ⟨newColumn, newRow, splitColumn, hColumn, hRow, rfl⟩

/-- Inserting a column immediately before {lean}`splitColumn` and a row immediately before its
{name}`O`-marking gives an elementary {name}`O`-stabilization. -/
theorem isOStabilization_stabilizeO_castSucc (splitColumn : Fin n) :
    IsOStabilization G
      (G.stabilizeO splitColumn.castSucc (G.O splitColumn).castSucc splitColumn) := by
  apply G.isOStabilization_stabilizeO
  · left
    simp
  · left
    simp

/-- Two grid diagrams differ by an elementary stabilization that splits an {name}`X`-marking.

The new column is cyclically adjacent to the embedded split column, and the new row is cyclically
adjacent to the embedded row of its {name}`X`-marking. The two disjunctions independently choose the
cyclic orientation, giving the four {name}`X`-stabilization corner types. -/
def IsXStabilization (G : GridDiagram n) (G' : GridDiagram (n + 1)) : Prop :=
  ∃ newColumn newRow splitColumn,
    (finRotate (n + 1) newColumn = newColumn.succAbove splitColumn ∨
      finRotate (n + 1) (newColumn.succAbove splitColumn) = newColumn) ∧
    (finRotate (n + 1) newRow = newRow.succAbove (G.X splitColumn) ∨
      finRotate (n + 1) (newRow.succAbove (G.X splitColumn)) = newRow) ∧
    G' = G.stabilizeX newColumn newRow splitColumn

/-- An elementary {name}`X`-stabilization is the {name}`X`-stabilization construction at a new row
and column cyclically adjacent to the split marking. -/
theorem isXStabilization_iff (G : GridDiagram n) (G' : GridDiagram (n + 1)) :
    IsXStabilization G G' ↔ ∃ newColumn newRow splitColumn,
      (finRotate (n + 1) newColumn = newColumn.succAbove splitColumn ∨
        finRotate (n + 1) (newColumn.succAbove splitColumn) = newColumn) ∧
      (finRotate (n + 1) newRow = newRow.succAbove (G.X splitColumn) ∨
        finRotate (n + 1) (newRow.succAbove (G.X splitColumn)) = newRow) ∧
      G' = G.stabilizeX newColumn newRow splitColumn :=
  Iff.rfl

/-- A local {name}`X`-stabilization construction is an elementary {name}`X`-stabilization. -/
theorem isXStabilization_stabilizeX (newColumn newRow : Fin (n + 1)) (splitColumn : Fin n)
    (hColumn : finRotate (n + 1) newColumn = newColumn.succAbove splitColumn ∨
      finRotate (n + 1) (newColumn.succAbove splitColumn) = newColumn)
    (hRow : finRotate (n + 1) newRow = newRow.succAbove (G.X splitColumn) ∨
      finRotate (n + 1) (newRow.succAbove (G.X splitColumn)) = newRow) :
    IsXStabilization G (G.stabilizeX newColumn newRow splitColumn) :=
  ⟨newColumn, newRow, splitColumn, hColumn, hRow, rfl⟩

/-- Inserting a column immediately before {lean}`splitColumn` and a row immediately before its
{name}`X`-marking gives an elementary {name}`X`-stabilization. -/
theorem isXStabilization_stabilizeX_castSucc (splitColumn : Fin n) :
    IsXStabilization G
      (G.stabilizeX splitColumn.castSucc (G.X splitColumn).castSucc splitColumn) := by
  apply G.isXStabilization_stabilizeX
  · left
    simp
  · left
    simp

/-- Exchanging the marking types turns an {name}`O`-stabilization relation into an
{name}`X`-stabilization relation. -/
@[simp]
theorem isOStabilization_swapMarkings (G : GridDiagram n) (G' : GridDiagram (n + 1)) :
    IsOStabilization G.swapMarkings G'.swapMarkings ↔ IsXStabilization G G' := by
  constructor
  · rintro ⟨newColumn, newRow, splitColumn, hColumn, hRow, hG'⟩
    refine ⟨newColumn, newRow, splitColumn, hColumn, ?_, ?_⟩
    · simpa using hRow
    · simpa using congrArg GridDiagram.swapMarkings hG'
  · rintro ⟨newColumn, newRow, splitColumn, hColumn, hRow, hG'⟩
    refine ⟨newColumn, newRow, splitColumn, hColumn, ?_, ?_⟩
    · simpa using hRow
    · simpa using congrArg GridDiagram.swapMarkings hG'

/-- Exchanging the marking types turns an {name}`X`-stabilization relation into an
{name}`O`-stabilization relation. -/
@[simp]
theorem isXStabilization_swapMarkings (G : GridDiagram n) (G' : GridDiagram (n + 1)) :
    IsXStabilization G.swapMarkings G'.swapMarkings ↔ IsOStabilization G G' := by
  simpa only [swapMarkings_swapMarkings] using
    (isOStabilization_swapMarkings G.swapMarkings G'.swapMarkings).symm

/-- One elementary grid stabilization, splitting either an {name}`O`- or an {name}`X`-marking. -/
def IsStabilization (G : GridDiagram n) (G' : GridDiagram (n + 1)) : Prop :=
  IsOStabilization G G' ∨ IsXStabilization G G'

/-- An elementary stabilization splits either an {name}`O`-marking or an {name}`X`-marking. -/
theorem isStabilization_iff (G : GridDiagram n) (G' : GridDiagram (n + 1)) :
    IsStabilization G G' ↔ IsOStabilization G G' ∨ IsXStabilization G G' :=
  Iff.rfl

/-- Exchanging the marking types preserves the elementary stabilization relation. -/
@[simp]
theorem isStabilization_swapMarkings (G : GridDiagram n) (G' : GridDiagram (n + 1)) :
    IsStabilization G.swapMarkings G'.swapMarkings ↔ IsStabilization G G' := by
  simp only [IsStabilization, isOStabilization_swapMarkings,
    isXStabilization_swapMarkings, or_comm]

/-- One elementary grid destabilization, oriented from the larger diagram to the smaller one. -/
def IsDestabilization (G' : GridDiagram (n + 1)) (G : GridDiagram n) : Prop :=
  IsStabilization G G'

/-- A destabilization from the larger diagram to the smaller one is the reverse orientation of
the corresponding stabilization. -/
theorem isDestabilization_iff_isStabilization (G' : GridDiagram (n + 1)) (G : GridDiagram n) :
    IsDestabilization G' G ↔ IsStabilization G G' :=
  Iff.rfl

/-- Exchanging the marking types preserves the elementary destabilization relation. -/
@[simp]
theorem isDestabilization_swapMarkings (G' : GridDiagram (n + 1)) (G : GridDiagram n) :
    IsDestabilization G'.swapMarkings G.swapMarkings ↔ IsDestabilization G' G := by
  simpa only [IsDestabilization] using isStabilization_swapMarkings G G'

end GridDiagram

end TauCeti
