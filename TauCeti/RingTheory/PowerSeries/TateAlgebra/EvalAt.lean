/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.TateAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating restricted power series is norm-nonincreasing

Let $`R` be an ultrametric normed commutative ring, $`c > 0`, and $`A` a complete ultrametric normed
$`R`-algebra with $`\|1\| = 1`. Evaluation at a point $`b \in A` with $`\|b\| \le c` is a ring
homomorphism {name}`PowerSeries.IsRestricted.evalAtHom` from the ring
{name}`PowerSeries.IsRestricted.subring` at radius $`c` of series restricted at radius $`c` to $`A`.
This file shows that it does not increase the Gauss norm, so it is a bounded ring homomorphism; for
instance, setting $`X = 0` is a bounded map $`K\langle X\rangle \to K`.

## Main results

* {forward}`PowerSeries.IsRestricted.norm_evalAtHom_le`: evaluation at a point of the closed disc of
  radius $`c` does not increase the norm.
-/

public section

namespace TauCeti.PowerSeries

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] {c : ℝ} [Fact (0 < c)]

/-- In a complete ultrametric normed algebra with $`\|1\| = 1`, evaluation at a point of norm at
most {lean}`c` does not increase the norm of a series restricted at {lean}`c`. -/
theorem _root_.PowerSeries.IsRestricted.norm_evalAtHom_le {A : Type*} [NormedRing A]
    [NormOneClass A] [Algebra R A] [IsBoundedSMul R A] [IsUltrametricDist A] [CompleteSpace A]
    {b : A} (hb : ‖b‖ ≤ c) (f : PowerSeries.IsRestricted.subring (R := R) c) :
    ‖PowerSeries.IsRestricted.evalAtHom R hb f‖ ≤ ‖f‖ := by
  rw [PowerSeries.IsRestricted.evalAtHom_apply, norm_eq_gaussNorm]
  exact PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm f.property hb

end TauCeti.PowerSeries
