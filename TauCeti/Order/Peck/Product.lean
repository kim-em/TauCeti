/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade.Product
public import TauCeti.Order.Peck.Proctor
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of Proctor structures

For graded partial orders over a common commutative ring of coefficients,
{forward}`Module.End.IsProctorStructure.kroneckerSum` combines two Proctor structures when the first
order is finite. It takes the Kronecker sums of the raising operators and of the lowering operators.
The rank parameters add, and the resulting operators can be used again to form iterated finite
products.

Over a field of characteristic zero, {forward}`Module.End.IsProctorStructure.isPeck_prod` gives the
Peck property of the product of two finite graded orders carrying these structures. In this
setting the sum of the rank parameters bounds every grade of the product.

## References

* R. A. Proctor, _Representations of sl(2, ℂ) on posets and the Sperner property_, SIAM J.
  Algebraic Discrete Methods 3 (1982), 275–280, Theorem 1 (the criterion
  {name}`Module.End.IsProctorStructure.isPeck`).
-/

public section

namespace Module.End.IsProctorStructure

variable {K α β : Type*} [PartialOrder α] [PartialOrder β] [GradeOrder ℕ α] [GradeOrder ℕ β]
  [DecidableEq α] [DecidableEq β] {r s : ℕ}

/-- Two Proctor structures over a commutative ring give a Proctor structure with rank
parameter $`r + s` on the product when the first factor is finite. -/
theorem kroneckerSum [CommRing K] [Finite α]
    {U D : Module.End K (α → K)} {V E : Module.End K (β → K)}
    (h : U.IsProctorStructure D r) (g : V.IsProctorStructure E s) :
    (U.kroneckerSum V).IsProctorStructure (D.kroneckerSum E) (r + s) where
  isOrderRaising := h.isOrderRaising.kroneckerSum g.isOrderRaising
  isOrderLowering := h.isOrderLowering.kroneckerSum g.isOrderLowering
  mul_sub_mul := by
    rw [kroneckerSum_mul_sub_mul, h.mul_sub_mul, g.mul_sub_mul, TauCeti.gradeOp_prod]

/-- The product of finite graded orders carrying Proctor structures over the same field of
characteristic zero is Peck with rank bound $`r + s`. -/
theorem isPeck_prod [Field K] [CharZero K] [Fintype α] [Fintype β]
    {U D : Module.End K (α → K)} {V E : Module.End K (β → K)}
    (h : U.IsProctorStructure D r) (g : V.IsProctorStructure E s) :
    TauCeti.IsPeck (α × β) (r + s) :=
  (h.kroneckerSum g).isPeck

end Module.End.IsProctorStructure
