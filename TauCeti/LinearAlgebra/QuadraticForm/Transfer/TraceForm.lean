/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Transfer.Basic
public import Mathlib.RingTheory.QuadraticAlgebra

set_option doc.verso true

/-!
# Trace transfer in a quadratic algebra

For {name}`QuadraticAlgebra` with parameters $`K`, $`d` and $`0`, the basis $`(1, \omega)`
diagonalizes the trace transfer of the unit line as $`\langle2, 2d\rangle`, including when the
algebra is split.

This gives a concrete presentation for calculating invariants of transferred quadratic forms.

## References

* W. Scharlau, _Quadratic and Hermitian Forms_ (1985), Chapter 2, §5.
-/

public section

namespace TauCeti

open QuadraticMap QuadraticForm

variable {K : Type*} [CommRing K]

/-- The coordinate map in the basis $`(1, \omega)` identifies the trace transfer of the unit
line with $`\langle2, 2d\rangle`. -/
noncomputable def traceTransferSqIsometryEquivWeightedSumSquares (d : K) :
    ((QuadraticMap.sq (R := QuadraticAlgebra K d 0)
      (A := QuadraticAlgebra K d 0)).traceTransfer K).IsometryEquiv
      (weightedSumSquares K ![(2 : K), 2 * d]) := by
  let b : Module.Basis (Fin 2) K (QuadraticAlgebra K d 0) := QuadraticAlgebra.basis d 0
  have hform :
      ((QuadraticMap.sq (R := QuadraticAlgebra K d 0)
        (A := QuadraticAlgebra K d 0)).traceTransfer K).basisRepr b =
        weightedSumSquares K ![(2 : K), 2 * d] := by
    ext v
    rw [QuadraticMap.basisRepr, QuadraticMap.comp_apply,
      QuadraticMap.traceTransfer_sq, LinearMap.BilinMap.toQuadraticMap_apply,
      Algebra.traceForm_apply]
    simp only [LinearEquiv.coe_toLinearMap]
    have hb : b.equivFun = QuadraticAlgebra.linearEquivTuple d 0 := by
      simp only [b, QuadraticAlgebra.basis, Module.Basis.equivFun_ofEquivFun]
    rw [hb, QuadraticAlgebra.linearEquivTuple_symm_apply]
    rw [Algebra.trace_quadraticAlgebra_apply]
    simp [QuadraticAlgebra.trace_def, weightedSumSquares_apply, Fin.sum_univ_two]
    ring
  let e := ((QuadraticMap.sq (R := QuadraticAlgebra K d 0)
    (A := QuadraticAlgebra K d 0)).traceTransfer K).isometryEquivBasisRepr b
  refine { e with map_app' := fun z => ?_ }
  rw [← hform]
  exact e.map_app z

/-- The isometry's underlying linear equivalence is the coordinate equivalence
for the basis $`(1, \omega)`. -/
private theorem traceTransferSqIsometryEquivWeightedSumSquares_toLinearEquiv (d : K) :
    (traceTransferSqIsometryEquivWeightedSumSquares d).toLinearEquiv =
      (QuadraticAlgebra.basis d 0).equivFun := by
  rfl

/-- The canonical isometry sends an element to its coordinates in $`(1, \omega)`. -/
@[simp]
theorem traceTransferSqIsometryEquivWeightedSumSquares_apply (d : K)
    (z : QuadraticAlgebra K d 0) :
    traceTransferSqIsometryEquivWeightedSumSquares d z =
      (QuadraticAlgebra.basis d 0).equivFun z := by
  simpa only [IsometryEquiv.coe_toLinearEquiv] using
    LinearEquiv.congr_fun (traceTransferSqIsometryEquivWeightedSumSquares_toLinearEquiv d) z

/-- The inverse canonical isometry reconstructs an element from its coordinates. -/
@[simp]
theorem traceTransferSqIsometryEquivWeightedSumSquares_symm_apply (d : K)
    (v : Fin 2 → K) :
    (traceTransferSqIsometryEquivWeightedSumSquares d).symm v =
      (QuadraticAlgebra.basis d 0).equivFun.symm v := by
  simpa only [IsometryEquiv.coe_symm_toLinearEquiv, IsometryEquiv.coe_toLinearEquiv] using
    LinearEquiv.congr_fun
      (congrArg LinearEquiv.symm
        (traceTransferSqIsometryEquivWeightedSumSquares_toLinearEquiv d)) v

/-- The trace transfer of the unit line of a quadratic algebra is equivalent to
$`\langle2, 2d\rangle`, including for a split algebra. -/
theorem equivalent_traceTransfer_sq_weightedSumSquares (d : K) :
    ((QuadraticMap.sq (R := QuadraticAlgebra K d 0)
      (A := QuadraticAlgebra K d 0)).traceTransfer K).Equivalent
      (weightedSumSquares K ![(2 : K), 2 * d]) :=
  ⟨traceTransferSqIsometryEquivWeightedSumSquares d⟩

end TauCeti
