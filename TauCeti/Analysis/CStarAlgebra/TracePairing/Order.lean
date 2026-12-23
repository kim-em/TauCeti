/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.TracePairing.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Trace pairings and the order of $`K_0`

Let $`\tau` be a positive tracial functional on a C⋆-algebra $`A` and $`\tau_*` its pairing with the
projection $`K_0`-group ({name}`TauCeti.PositiveTracialFunctional.kZeroPairing`).

* $`\tau_*` is nonnegative on the positive cone $`K_0(A)^+`, the classes of matrix projections
  ({forward}`TauCeti.PositiveTracialFunctional.kZeroPairing_nonneg_of_mem_positiveCone`).
* For unital $`A`, the order unit $`[1_A]` pairs to $`\tau(1)`
  ({forward}`TauCeti.PositiveTracialFunctional.kZeroPairing_orderUnit`), and the scale, the classes
  of projections of $`A` itself, pairs into $`[0, \tau(1)]`
  ({forward}`TauCeti.PositiveTracialFunctional.kZeroPairing_le_of_mem_scale`). So a positive tracial
  functional with $`\tau(1) = 1`, a tracial state, induces a state of the ordered group
  $`(K_0(A), K_0(A)^+, [1_A])`: a homomorphism to $`\mathbb{R}`, nonnegative on the cone, with value
  $`1` at the order unit.

## References

* B. Blackadar, _K-Theory for Operator Algebras_, 2nd ed., Cambridge University Press (1998),
  §6.3 and §6.9.
-/

public section

namespace TauCeti

namespace PositiveTracialFunctional

section NonUnital

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : PositiveTracialFunctional A)

/-- *Positivity on the cone.* The trace pairing is nonnegative on the positive cone of
$`K_0(A)`. -/
theorem kZeroPairing_nonneg_of_mem_positiveCone {x : ProjectionKZero A}
    (hx : x ∈ ProjectionKZero.positiveCone A) : 0 ≤ τ.kZeroPairing x := by
  obtain ⟨k, p, hp, rfl⟩ := ProjectionKZero.mem_positiveCone_iff_exists_mk.1 hx
  exact τ.kZeroPairing_of_mk_nonneg hp

end NonUnital

section Unital

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : PositiveTracialFunctional A)

/-- The order unit $`[1_A]` pairs to $`\tau(1)`. -/
@[simp]
theorem kZeroPairing_orderUnit : τ.kZeroPairing (ProjectionKZero.orderUnit A) = (τ 1).re := by
  rw [ProjectionKZero.orderUnit_def, kZeroPairing_of_mk_one, Nat.cast_one, one_mul]

/-- The scale pairs below the order unit: $`\tau_*[p] \le \tau(1)` for a projection $`p` of
{lean}`A`. -/
theorem kZeroPairing_le_of_mem_scale {x : ProjectionKZero A}
    (hx : x ∈ ProjectionKZero.scale A) : τ.kZeroPairing x ≤ (τ 1).re := by
  have h := τ.kZeroPairing_nonneg_of_mem_positiveCone
    (ProjectionKZero.sub_mem_positiveCone_of_mem_scale hx)
  rwa [map_sub, kZeroPairing_orderUnit, sub_nonneg] at h

end Unital

end PositiveTracialFunctional

end TauCeti
