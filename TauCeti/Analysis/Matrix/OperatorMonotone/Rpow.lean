/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# The powers $`t \mapsto t^r` with $`0 \le r \le 1` are operator monotone and operator concave

On Hermitian matrices with spectrum in $`[0, \infty)`, that is on positive semidefinite matrices,
the functional calculus of $`t \mapsto t^r` is the real power $`A^r`. Mathlib proves that
$`a \mapsto a^r` is monotone ({name}`CFC.monotone_rpow`) and concave ({name}`CFC.concaveOn_rpow`) on
the nonnegative elements of a unital C⋆-algebra for $`r \in [0, 1]`; on complex matrices these are
operator monotonicity and operator concavity of $`t \mapsto t^r` on $`[0, \infty)`.

## Main results

* {forward}`TauCeti.isOperatorMonotoneOn_rpow`: for $`r \in [0, 1]`, $`t \mapsto t^r` is operator
  monotone on $`[0, \infty)`.
* {forward}`TauCeti.isOperatorConcaveOn_rpow`: for $`r \in [0, 1]`, $`t \mapsto t^r` is operator
  concave on $`[0, \infty)`.

## References

* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem V.1.9, p. 115, and Theorem V.2.5, p. 120.
-/

public section

open Matrix Set
open scoped MatrixOrder ComplexOrder

namespace TauCeti

/-- *The powers $`t \mapsto t^r` with $`0 \le r \le 1` are operator monotone* on $`[0, \infty)`: for
positive semidefinite matrices $`A \le B`, $`A^r \le B^r`. -/
theorem isOperatorMonotoneOn_rpow {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsOperatorMonotoneOn (fun x : ℝ ↦ x ^ r) (Ici 0) :=
    isOperatorMonotoneOn_iff.2 fun n ↦ isMatrixMonotoneOn_iff.2 fun A B hA hB hAI hBI hAB ↦ by
  have hA0 : 0 ≤ A := (StarOrderedRing.nonneg_iff_spectrum_nonneg A hA.isSelfAdjoint).2 hAI
  have hB0 : 0 ≤ B := (StarOrderedRing.nonneg_iff_spectrum_nonneg B hB.isSelfAdjoint).2 hBI
  open scoped Matrix.Norms.L2Operator in
  -- on positive semidefinite matrices the functional calculus of `t ↦ t ^ r` is the real power
  rw [← CFC.rpow_eq_cfc_real hA0, ← CFC.rpow_eq_cfc_real hB0]
  exact CFC.rpow_le_rpow hr hAB

/-- *The powers $`t \mapsto t^r` with $`0 \le r \le 1` are operator concave* on $`[0, \infty)`: for
positive semidefinite matrices {lean}`A`, {lean}`B` and $`t \in [0, 1]`,
$`(1 - t) \cdot A^r + t \cdot B^r \le ((1 - t) \cdot A + t \cdot B)^r`. -/
theorem isOperatorConcaveOn_rpow {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsOperatorConcaveOn (fun x : ℝ ↦ x ^ r) (Ici 0) :=
    isOperatorConcaveOn_iff_forall_le_cfc.2 fun n A B hA hB hAI hBI t ht ↦ by
  have hA0 : 0 ≤ A := (StarOrderedRing.nonneg_iff_spectrum_nonneg A hA.isSelfAdjoint).2 hAI
  have hB0 : 0 ≤ B := (StarOrderedRing.nonneg_iff_spectrum_nonneg B hB.isSelfAdjoint).2 hBI
  open scoped Matrix.Norms.L2Operator in
  have hconc := CFC.concaveOn_rpow (A := Matrix (Fin n) (Fin n) ℂ) hr
  have hC0 : 0 ≤ (1 - t) • A + t • B :=
    hconc.1 hA0 hB0 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  -- on positive semidefinite matrices the functional calculus of `t ↦ t ^ r` is the real power
  rw [← CFC.rpow_eq_cfc_real hA0, ← CFC.rpow_eq_cfc_real hB0, ← CFC.rpow_eq_cfc_real hC0]
  exact hconc.2 hA0 hB0 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

end TauCeti
