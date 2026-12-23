/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import scripts.DocRoles

set_option doc.verso true

/-!
# Degree bounds for division polynomials

{forward}`WeierstrassCurve.natDegree_ΨSq_lt` sharpens {name}`WeierstrassCurve.natDegree_ΨSq_le` for
a nonzero multiplier. It makes the
degree-{forward_lean (ns := WeierstrassCurve)}`(n : ℤ).natAbs ^ 2` coefficient of the denominator
{name}`WeierstrassCurve.ΨSq` at $`n` vanish, so subtracting a scalar multiple of the denominator
does not change the leading term of the numerator $`\Phi n`.
-/

namespace WeierstrassCurve

/-- The denominator {name}`WeierstrassCurve.ΨSq` at $`n` has natural degree strictly less than
{lean}`n.natAbs ^ 2` for $`n \ne 0`. -/
public theorem natDegree_ΨSq_lt {R : Type*} [CommRing R] (W : WeierstrassCurve R) {n : ℤ}
    (hn : n ≠ 0) : (W.ΨSq n).natDegree < n.natAbs ^ 2 :=
  (W.natDegree_ΨSq_le n).trans_lt (Nat.sub_lt (pow_pos (Int.natAbs_pos.mpr hn) _) Nat.zero_lt_one)

end WeierstrassCurve
