/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.Tau
public import TauCeti.KnotTheory.Grid.TorusLink.Homology
import scripts.DocRoles

set_option doc.verso true

/-!
# The invariant $`\tau` of the torus knot grids

On the standard grid {forward_lean (ns := TauCeti.GridDiagram)}`torusLink p q` of the
$`(p + 1, q + 1)` torus link, the $`X`-marking state is a cycle of maximal Alexander grading
$`p q / 2` that generates a tower of the unblocked grid homology $`\mathit{GH}^-`
({module}`TauCeti.KnotTheory.Grid.TorusLink.Homology`). When $`p + 1` and $`q + 1` are coprime the
grid is a knot grid, and the invariant $`\tau` of the diagram is minus that grading
({forward (full := TauCeti.GridDiagram.two_mul_tau_torusLink)}`GridDiagram.two_mul_tau_torusLink`,
{forward (full := TauCeti.GridDiagram.tau_torusLink)}`GridDiagram.tau_torusLink`): $`2 \tau = -p q`,
so $`\tau = -(p q / 2)`. The sign records that the tower of this grid sits in the _top_ Alexander
degree; the book's value $`\tau(T_{p,q}) = (p - 1)(q - 1) / 2` is for the positive torus knot, and
$`\tau` changes sign under taking the mirror image; the knot this grid presents is the mirror image
of that one.

By {tactic}`simp` using
{forward (full := TauCeti.GridDiagram.tau_torusLink)}`GridDiagram.tau_torusLink`, the $`5 \times 5`
trefoil grid ($`p = 1`, $`q = 2`) has $`\tau = -1` and the $`7 \times 7` grid of the $`(3, 4)` torus
knot ($`p = 2`, $`q = 3`) has $`\tau = -3`. The unknot grids are the torus link grids with $`q = 0`,
so every unknot grid has $`\tau = 0`
({forward (full := TauCeti.GridDiagram.tau_unknot)}`GridDiagram.tau_unknot`).

These are statements about the diagrams: reading them as values of the concordance invariant of the
presented knots requires the invariance of $`\mathit{GH}^-` under grid moves, which is not
established here.

## Main results

* {forward}`TauCeti.GridDiagram.two_mul_tau_torusLink` and
  {forward}`TauCeti.GridDiagram.tau_torusLink`: $`2 \tau(\operatorname{torusLink}(p, q)) = -p(q)`
  and $`\tau(\operatorname{torusLink}(p, q)) = -(p(q) / 2)` on a torus knot grid.
* {forward}`TauCeti.GridDiagram.tau_unknot`: $`\tau = 0` on every unknot grid.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, _Grid Homology for Knots and Links_, AMS Mathematical
  Surveys and Monographs 208, 2015, Chapter 6, where $`\tau` of the torus knots is computed from the
  class of this grid state.
-/

public section

namespace TauCeti

namespace GridDiagram

variable {p q : ℕ} (hG : (torusLink p q).IsKnot) (K : Type*) [Field K] [CharP K 2]

/-- *$`\tau` of a torus knot grid*: on the standard grid of the $`(p + 1, q + 1)` torus knot,
$`2 \tau = -p q`. -/
theorem two_mul_tau_torusLink :
    2 * hG.tau K = -(p * q : ℤ) := by
  rw [IsKnot.tau_def, mul_neg,
    two_mul_supNonTorsionDegree_torusLink ((isKnot_torusLink_iff p q).mp hG) K]

/-- *$`\tau` of a torus knot grid*: on the standard grid of the $`(p + 1, q + 1)` torus knot,
$`\tau = -(p q / 2)`. -/
@[simp]
theorem tau_torusLink :
    hG.tau K = -((p * q / 2 : ℕ) : ℤ) := by
  have h₂ := two_mul_tau_torusLink hG K
  omega

/-- *$`\tau` of an unknot grid is zero*: the unknot grids are the torus link grids with $`q = 0`. -/
@[simp]
theorem tau_unknot (hU : (unknot p).IsKnot) : hU.tau K = 0 := by
  -- `unknot p` is `torusLink p 0`; the diagram is rewritten under the dependent binder `hU`.
  revert hU
  rw [← torusLink_zero_right]
  intro hU
  simp

end GridDiagram

end TauCeti
