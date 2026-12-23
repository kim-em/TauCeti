/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.RingInverseOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# The inverse is operator monotone decreasing and operator convex

On Hermitian matrices with spectrum in $`(0, \infty)`, that is on positive definite matrices, the
functional calculus of $`t \mapsto t^{-1}` is the matrix inverse. Two classical facts about it
follow from Mathlib's order theory of the inverse in a C⋆-algebra:

* $`0 < A \le B` implies $`B^{-1} \le A^{-1}`, so $`t \mapsto -t^{-1}` is operator monotone on
  $`(0, \infty)`;
* $`((1 - t) A + t B)^{-1} \le (1 - t) A^{-1} + t B^{-1}` for positive definite $`A`, $`B` and
  $`t \in [0, 1]`, so $`t \mapsto t^{-1}` is operator convex on $`(0, \infty)`.

The function $`t \mapsto t^{-1}` itself is antitone on $`(0, \infty)`, so it is not operator
monotone there.

## Main results

* {forward}`TauCeti.isOperatorMonotoneOn_neg_inv_Ioi`: $`t \mapsto -t^{-1}` is operator monotone on
  $`(0, \infty)`.
* {forward}`TauCeti.isOperatorConvexOn_inv_Ioi`: $`t \mapsto t^{-1}` is operator convex on
  $`(0, \infty)`.
* {forward}`TauCeti.isOperatorMonotoneOn_neg_inv`: both together.

## References

* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer (1997),
  Proposition V.1.6, p. 114.
* B. Simon, _Loewner's Theorem on Monotone Matrix Functions_, Springer (2019), Proposition 2.2,
  p. 12.
-/

public section

open Matrix Set
open scoped MatrixOrder ComplexOrder

namespace TauCeti

/-- *The negative inverse is operator monotone* on $`(0, \infty)`: for Hermitian matrices $`A \le B`
with spectra in $`(0, \infty)`, $`-A^{-1} \le -B^{-1}` (Bhatia, Proposition V.1.6). -/
theorem isOperatorMonotoneOn_neg_inv_Ioi :
    IsOperatorMonotoneOn (fun x ↦ -x⁻¹) (Ioi 0) :=
    isOperatorMonotoneOn_iff.2 fun _ ↦ isMatrixMonotoneOn_iff.2 fun A B hA hB hAI hBI hAB ↦ by
  have hApos := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA.isSelfAdjoint).2 hAI
  have hBpos := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos B hB.isSelfAdjoint).2 hBI
  -- on strictly positive matrices the functional calculus of `t ↦ t⁻¹` is the inverse
  rw [cfc_neg, cfc_neg, cfc_ringInverse_id A hApos.isUnit hA.isSelfAdjoint,
    cfc_ringInverse_id B hBpos.isUnit hB.isSelfAdjoint, neg_le_neg_iff]
  open scoped Matrix.Norms.L2Operator in
  exact CStarAlgebra.ringInverse_le_ringInverse hAB hApos

/-- *The inverse is operator convex* on $`(0, \infty)`: for Hermitian matrices {lean}`A`, {lean}`B`
with spectra in $`(0, \infty)` and $`t \in [0, 1]`,
$`((1 - t) A + t B)^{-1} \le (1 - t) A^{-1} + t B^{-1}` (Bhatia, Proposition V.1.6). -/
theorem isOperatorConvexOn_inv_Ioi :
    IsOperatorConvexOn (fun x ↦ x⁻¹) (Ioi 0) :=
    isOperatorConvexOn_iff.2 fun n ↦ isMatrixConvexOn_iff.2 fun A B hA hB hAI hBI t ht ↦ by
  have hApos := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA.isSelfAdjoint).2 hAI
  have hBpos := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos B hB.isSelfAdjoint).2 hBI
  have hC : ((1 - t) • A + t • B).IsHermitian := (hA.smul (.all (1 - t))).add (hB.smul (.all t))
  open scoped Matrix.Norms.L2Operator in
  have hconv := CStarAlgebra.convexOn_ringInverse (A := Matrix (Fin n) (Fin n) ℂ)
  -- on strictly positive matrices the functional calculus of `t ↦ t⁻¹` is the inverse
  rw [cfc_ringInverse_id A hApos.isUnit hA.isSelfAdjoint,
    cfc_ringInverse_id B hBpos.isUnit hB.isSelfAdjoint,
    cfc_ringInverse_id _ (hconv.1 hApos hBpos (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)).isUnit
      hC.isSelfAdjoint]
  exact hconv.2 hApos hBpos (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- $`t \mapsto -t^{-1}` is operator monotone and $`t \mapsto t^{-1}` is operator convex on
$`(0, \infty)` (Bhatia, Proposition V.1.6; Simon, Proposition 2.2). -/
theorem isOperatorMonotoneOn_neg_inv :
    IsOperatorMonotoneOn (fun x ↦ -x⁻¹) (Ioi 0) ∧ IsOperatorConvexOn (fun x ↦ x⁻¹) (Ioi 0) :=
  ⟨isOperatorMonotoneOn_neg_inv_Ioi, isOperatorConvexOn_inv_Ioi⟩

end TauCeti
