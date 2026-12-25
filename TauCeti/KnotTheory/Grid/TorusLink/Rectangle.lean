/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.TorusLink.Basic
public import TauCeti.KnotTheory.Grid.Unblocked
import scripts.DocRoles

set_option doc.verso true

/-!
# Rectangles into the $`X`-marking state of a torus link grid

In the standard torus link grid {forward_lean (ns := TauCeti.GridDiagram)}`torusLink p q` the
$`X`-markings occupy the diagonal shifted up by $`q + 1` rows, so the $`X`-marking permutation is a
power of the cyclic shift {name}`finRotate`
({name (full := TauCeti.GridDiagram.torusLink_X_toPerm)}`torusLink_X_toPerm`). This file specialises
the cyclic-shift results of {module}`TauCeti.KnotTheory.Grid.Unblocked` to the torus grids: the
unblocked differential counts every rectangle into the $`X`-marking state
{name}`TauCeti.GridDiagram.X` of $`G`, the grid state whose points are the lower-left corners of the
$`X`-marked squares
({forward (full := TauCeti.GridDiagram.unblockedRectangles_torusLink_X)}`unblockedRectangles_torusLink_X`),
and each grid state has none or two of them
({forward (full := TauCeti.GridDiagram.even_card_unblockedRectangles_torusLink_X)}`even_card_unblockedRectangles_torusLink_X`).
This parity is the hypothesis under which the class of {name}`TauCeti.GridDiagram.X` in unblocked grid homology is not
torsion.

## Main results

* {forward}`TauCeti.GridDiagram.unblockedRectangles_torusLink_X`: every rectangle into the
  $`X`-marking state of a torus link grid is empty and avoids the $`X`-markings.
* {forward}`TauCeti.GridDiagram.even_card_unblockedRectangles_torusLink_X`: each grid state has an
  even number of counted rectangles into the $`X`-marking state.

## References

The diagram follows Ozsváth--Stipsicz--Szabó, _Grid Homology for Knots and Links_, Chapter 3; the
$`X`-marking state is the canonical generator of Chapter 6 there.
-/

public section

namespace TauCeti

namespace GridDiagram

variable {p q : ℕ} (y : GridState (p + 1 + (q + 1)))

/-- The unblocked differential of a torus link grid counts every rectangle into the
{name}`X`-marking state. -/
@[simp]
theorem unblockedRectangles_torusLink_X :
    (torusLink p q).unblockedRectangles y (torusLink p q).X = Finset.univ :=
  (torusLink p q).unblockedRectangles_X_of_X_toPerm_eq_finRotate_pow y (torusLink_X_toPerm p q)

/-- Every grid state of a torus link grid has an even number, zero or two, of rectangles into the
{name}`X`-marking state counted by the unblocked differential. -/
theorem even_card_unblockedRectangles_torusLink_X :
    Even ((torusLink p q).unblockedRectangles y (torusLink p q).X).card :=
  (torusLink p q).even_card_unblockedRectangles_X_of_X_toPerm_eq_finRotate_pow y
    (torusLink_X_toPerm p q)

end GridDiagram

end TauCeti
