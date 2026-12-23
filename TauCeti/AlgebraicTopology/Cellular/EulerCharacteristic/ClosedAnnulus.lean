/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus
public import TauCeti.Topology.CWComplex.Classical.ClosedAnnulus
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler characteristic of a closed annulus

The closed annulus $`r_1 \le \|z\| \le r_2` in $`\mathbb{C}` with $`0 < r_1` is homeomorphic to
$`S^1 \times [r_1, r_2]` by polar coordinates ({name}`Complex.closedAnnulusHomeomorph`), so its
Euler characteristic is $`\chi(S^1) \cdot \chi([r_1, r_2]) = 0`. Its finite CW type is
{name}`TauCeti.finiteCWType_closedAnnulus`.

## Main declarations

* {forward}`TauCeti.eulerChar_closedAnnulus`: a closed annulus with $`0 < r_1` has $`\chi = 0`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, the Euler characteristic after Theorem 2.44.
-/

public section

open Complex

namespace TauCeti

variable {r₁ r₂ : ℝ}

/-- A closed annulus $`r_1 \le \|z\| \le r_2` with $`0 < r_1` has Euler characteristic zero, that of
$`S^1 \times [r_1, r_2]`. -/
@[simp]
theorem eulerChar_closedAnnulus (h₀ : 0 < r₁) : eulerChar (closedAnnulus r₁ r₂) = 0 := by
  rw [(closedAnnulusHomeomorph h₀).eulerChar_eq, eulerChar_prod, eulerChar_circle, zero_mul]

end TauCeti
