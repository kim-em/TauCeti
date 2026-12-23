/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.TreeConditions
import TauCeti.NumericalAnalysis.CollocationMoment
import scripts.DocRoles

set_option doc.verso true

/-!
# The order bound for Runge–Kutta methods

An $`s`-stage Runge–Kutta method that satisfies the tree conditions through $`p` has $`p \le 2 s`.
The trees of height at most one give the quadrature conditions $`B(p)` for the weights $`b` and the
nodes $`A \mathbb{1}`, so the statement follows from the degree bound
{name}`TauCeti.quadrature_order_le` for quadrature rules: if an $`s`-point rule integrates every
polynomial of degree less than $`p` exactly over $`[0, 1]`, then $`p \le 2 s`. The nodes need not be
distinct and the weights need not be positive.

## Main results

* {forward}`TauCeti.ButcherTableau.SimplifyingB.le_two_mul`: the quadrature conditions $`B(p)` of an
  $`s`-stage tableau imply $`p \le 2 s`.
* {forward}`TauCeti.ButcherTableau.le_two_mul_of_treeConditions`: the tree conditions through $`p`
  of an $`s`-stage tableau imply $`p \le 2 s`.

## References

* J. C. Butcher, _B-Series: Algebraic Analysis of Numerical Methods_, Springer, 2021,
  Section 5.6, p. 202.
-/

public section

namespace TauCeti

namespace ButcherTableau

variable {s p : ℕ}

/-- *The degree bound for the quadrature rule of a tableau.* If the weights {name}`b` and the nodes
{name}`c` of an {lean}`s`-stage tableau satisfy the quadrature conditions $`B(p)`, then
$`p \le 2 s`. -/
theorem SimplifyingB.le_two_mul {T : ButcherTableau s} (hB : T.SimplifyingB p) : p ≤ 2 * s :=
  quadrature_order_le (simplifyingB_iff.1 hB)

/-- *The order bound.* If an {lean}`s`-stage tableau satisfies the tree conditions through
{lean}`p`, then $`p \le 2 s`. No relation between the nodes {name}`c` and the row sums of {name}`A`
is assumed. -/
theorem le_two_mul_of_treeConditions (T : ButcherTableau s) (hp : T.TreeConditions p) :
    p ≤ 2 * s := by
  -- The tree conditions do not depend on `c`, so the nodes may be replaced by the row sums of `A`.
  let T' : ButcherTableau s := { T with c := fun i ↦ ∑ j, T.A i j }
  have hp' : T'.TreeConditions p := (treeConditions_congr (T := T) (T' := T') rfl rfl).1 hp
  exact (hp'.simplifyingB fun _ ↦ rfl).le_two_mul

end ButcherTableau

end TauCeti
