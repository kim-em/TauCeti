/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Analysis.Complex.UnitDisc.Basic
public import TauCeti.Topology.CWComplex.Classical.ClosedBall
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler characteristic of a closed ball

A closed ball of nonnegative radius in a real normed space is contractible, so it has Euler
characteristic one. Its finite CW type is {name}`TauCeti.finiteCWType_closedBall`. In particular the
closed unit disc {name}`Complex.UnitClosedDisc` has Euler characteristic one.

## Main declarations

* {forward}`TauCeti.eulerChar_closedBall`: a closed ball of nonnegative radius has $`\chi = 1`.
* {forward}`Complex.UnitClosedDisc.eulerChar_eq_one`: the closed unit disc has $`\chi = 1`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, the Euler characteristic after Theorem 2.44.
-/

public section

open Metric

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed ball of nonnegative radius in a real normed space has Euler characteristic one. -/
@[simp]
theorem eulerChar_closedBall (x : E) {r : ℝ} (hr : 0 ≤ r) : eulerChar (closedBall x r) = 1 :=
  have := contractibleSpace_closedBall (x := x) hr
  eulerChar_of_contractibleSpace

end TauCeti

namespace Complex.UnitClosedDisc

open TauCeti
open scoped Complex.UnitDisc

/-- The Euler characteristic of the closed unit disc is $`1`, the disc being contractible. -/
@[simp]
theorem eulerChar_eq_one : eulerChar 𝕔𝔻 = 1 :=
  eulerChar_of_contractibleSpace

end Complex.UnitClosedDisc
