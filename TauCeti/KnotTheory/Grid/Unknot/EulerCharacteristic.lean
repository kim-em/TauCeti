/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.Series.EulerCharacteristic
public import TauCeti.KnotTheory.Grid.Move.Unknot
import TauCeti.KnotTheory.Grid.Homology.SimplyBlocked.Invariance
import TauCeti.KnotTheory.Grid.SmallGrid.SimplyBlocked.Series
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler characteristics of the grid homologies of the unknot

On every grid diagram of the unknot, the Alexander-graded Euler characteristic of simply blocked
grid homology $`\widehat{GH}` is $`1`
({forward}`TauCeti.GridDiagram.IsKnot.gradedSimplyBlockedHomologyEulerChar_eq_one`): such a grid is
connected by grid moves to the standard $`2 \times 2` grid
({name}`TauCeti.GridDiagram.movesTo_twoByTwo_of_toGridLink_eq_unknot`), on which $`\widehat{GH}` is
one-dimensional in bidegree $`(0, 0)`, and the Euler characteristic of $`\widehat{GH}` is a
grid-move invariant. The graded Euler characteristic of fully blocked grid homology
$`\widetilde{GH}` of an unknot grid of size $`n` is therefore $`(1 - t^{-1})^{n - 1}`, with
$`t = T^2`
({forward}`TauCeti.GridDiagram.IsKnot.gradedHomologyEulerChar_eq_of_toGridLink_eq_unknot`):
$`1 - t^{-1}` on a $`2 \times 2` grid and $`(1 - t^{-1})^2` on a $`3 \times 3` one. So the Euler
characteristic of $`\widetilde{GH}` depends on the size of the grid, and only that of
$`\widehat{GH}` is an invariant of the knot.

## Main results

* {forward}`TauCeti.GridDiagram.IsKnot.gradedSimplyBlockedHomologyEulerChar_eq_one`:
  $`\chi(\widehat{GH}) = 1` on every unknot grid.
* {forward}`TauCeti.GridDiagram.IsKnot.gradedHomologyEulerChar_eq_of_toGridLink_eq_unknot`:
  $`\chi(\widetilde{GH}) = (1 - t^{-1})^{n - 1}` on every unknot grid of size $`n`.

## References

Ozsváth--Stipsicz--Szabó, _Grid Homology for Knots and Links_, Section 4.7 (the Euler
characteristics of $`\widehat{GH}` and of $`\widetilde{GH}`).
-/

public section

open LaurentPolynomial

namespace TauCeti.GridDiagram.IsKnot

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)

/-- *$`\chi(\widehat{GH}) = 1` for the unknot.* On every grid diagram of the unknot, over any field
of characteristic two and for any blocked column {lean}`i`, the Alexander-graded Euler
characteristic of simply blocked grid homology is $`1`. -/
theorem gradedSimplyBlockedHomologyEulerChar_eq_one (K : Type*) [Field K] [CharP K 2]
    (h : G.toGridLink = GridLink.unknot) (i : Fin n) :
    hG.gradedSimplyBlockedHomologyEulerChar K i = 1 := by
  rw [hG.gradedSimplyBlockedHomologyEulerChar_eq_of_movesTo i 0 K
    (movesTo_twoByTwo_of_toGridLink_eq_unknot h)]
  exact gradedSimplyBlockedHomologyEulerChar_twoByTwo K

/-- *$`\chi(\widetilde{GH}) = (1 - t^{-1})^{n - 1}` for the unknot.* On every grid diagram of the
unknot of size {lean}`n`, the graded Euler characteristic of fully blocked grid homology, in the
square root {name}`T` of the Alexander variable, is $`(1 - T^{-2})^{n - 1}`. -/
theorem gradedHomologyEulerChar_eq_of_toGridLink_eq_unknot (h : G.toGridLink = GridLink.unknot) :
    hG.toOddComponentGridDiagram.gradedHomologyEulerChar = (1 - T (-2)) ^ (n - 1) := by
  rw [hG.gradedHomologyEulerChar_eq ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩,
    hG.gradedSimplyBlockedHomologyEulerChar_eq_one (ZMod 2) h, map_one, mul_one]

end TauCeti.GridDiagram.IsKnot
