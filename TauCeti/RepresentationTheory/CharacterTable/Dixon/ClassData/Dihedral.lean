/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Class data for the dihedral groups

{name}`TauCeti.ClassData` needs a concrete enumeration of the group to start from, since
{name}`Finset.toList` is noncomputable; {name}`TauCeti.dihedralElements` is that enumeration for
{forward_lean}`DihedralGroup n`. This file feeds it to {name}`TauCeti.ClassData.ofList` and works
the dihedral groups of orders $`6` and $`8` as closed instances of the executable class-data API:
their numbers of classes, class sizes, and full arrays of structure constants are all evaluated by
the kernel with {name}`decide`. Stating these tests as {name}`decide`-checked theorems rather than
as {kw (of := Lean.Parser.Command.eval)}`#eval`s is what makes CI check the values instead of
merely printing them.

## Main definitions

* {forward}`TauCeti.dihedralClassData`: the class data of {forward_lean}`DihedralGroup n`.

## Main results

* {forward}`TauCeti.numClasses_dihedralClassData_three`,
  {forward}`TauCeti.card_classFinset_dihedralClassData_three` and
  {forward}`TauCeti.structureConstantTable_dihedralClassData_three`: the class count, class sizes,
  and structure constants of the dihedral group of order $`6`, evaluated by the kernel.
* {forward}`TauCeti.numClasses_dihedralClassData_four`,
  {forward}`TauCeti.card_classFinset_dihedralClassData_four` and
  {forward}`TauCeti.structureConstantTable_dihedralClassData_four`: the class count, the class
  sizes, and the structure constants of the dihedral group of order $`8`, evaluated by the kernel.
-/

public section

namespace TauCeti

/-- Class data for the dihedral group of order $`2 \cdot n`, computed from the enumeration
{name}`TauCeti.dihedralElements`. The body is exposed so that a module downstream of this one can
still {name}`decide` statements about the class data of a concrete dihedral group. -/
@[expose] def dihedralClassData (n : ℕ) [NeZero n] : ClassData (DihedralGroup n) :=
  ClassData.ofList (dihedralElements n) fun g =>
    ⟨g, mem_dihedralElements g, IsConj.refl g⟩

/-- *The dihedral group of order six has three conjugacy classes.* -/
@[simp]
theorem numClasses_dihedralClassData_three : (dihedralClassData 3).numClasses = 3 := by
  decide

/-- *The numbered conjugacy classes have sizes $`1`, $`2`, and $`3`.* They are the identity,
the two nontrivial rotations, and the three reflections. -/
theorem card_classFinset_dihedralClassData_three :
    (dihedralClassData 3).classes.map Finset.card = [1, 2, 3] := by
  decide

/-- *The structure constants of the dihedral group of order six.* This is the complete integral
input to its Dixon--Schneider computation, evaluated by the kernel. -/
theorem structureConstantTable_dihedralClassData_three :
    (dihedralClassData 3).structureConstantTable =
      [[[1, 0, 0], [0, 1, 0], [0, 0, 1]],
       [[0, 1, 0], [2, 1, 0], [0, 0, 2]],
       [[0, 0, 1], [0, 0, 2], [3, 3, 0]]] := by
  decide

/-- *The dihedral group of order $`8` has five conjugacy classes*, computed by the kernel from
{name}`TauCeti.dihedralClassData`. -/
theorem numClasses_dihedralClassData_four : (dihedralClassData 4).numClasses = 5 := by decide

/-- *The five conjugacy classes of the dihedral group of order $`8` have sizes $`1, 1, 2, 2, 2`.*
The order is the one {name}`TauCeti.ClassData.ofList` produces from
{name}`TauCeti.dihedralElements`, with representatives $`1`, $`r^2`, $`sr^2`, $`r^3`, $`sr^3`: the
identity, the central rotation, one pair of reflections, the pair of rotations of order $`4`, and
the other pair of reflections. -/
theorem card_classFinset_dihedralClassData_four :
    (dihedralClassData 4).classes.map Finset.card = [1, 1, 2, 2, 2] := by
  decide

/-- *The structure constants of the dihedral group of order $`8`*, computed by the kernel; this
nested list is the entire input the Dixon--Schneider algorithm reads for that group. In the
numbering of {name}`TauCeti.card_classFinset_dihedralClassData_four`, each of the three classes of
size $`2` squares to $`2K_0 + 2K_1`, and multiplying the class $`K_3` of rotations of order $`4` by
either class of reflections exchanges the two. -/
theorem structureConstantTable_dihedralClassData_four :
    (dihedralClassData 4).structureConstantTable =
      [[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]],
       [[0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]],
       [[0, 0, 1, 0, 0], [0, 0, 1, 0, 0], [2, 2, 0, 0, 0], [0, 0, 0, 0, 2], [0, 0, 0, 2, 0]],
       [[0, 0, 0, 1, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 2], [2, 2, 0, 0, 0], [0, 0, 2, 0, 0]],
       [[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 2, 0], [0, 0, 2, 0, 0], [2, 2, 0, 0, 0]]] := by
  decide

end TauCeti
