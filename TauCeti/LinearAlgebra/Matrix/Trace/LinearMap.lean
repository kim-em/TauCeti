/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Algebra.Bilinear
import TauCeti.LinearAlgebra.Matrix.StdBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Traces of multiplication operators on square matrices

The square matrices {forward_lean}`Matrix n n R` over a commutative semiring form a free module with
the matrix units {name}`Matrix.single` applied to $`i`, $`j` and $`1` as a basis, so the trace of an
$`R`-linear endomorphism $`f` of {forward_lean}`Matrix n n R` is the sum of the diagonal
coefficients $`f(\operatorname{single}(i, j, 1))(i, j)`. This file evaluates that sum for the
operators built from left and right multiplication and transposition:

* $`Z \mapsto A \cdot Z \cdot B` has trace {tactic}`trace A * trace B`;
* in particular left and right multiplication by $`A` have trace
  $`\operatorname{card} n \cdot \operatorname{trace}(A)`;
* $`Z \mapsto A \cdot Z^T \cdot B` has trace $`\operatorname{trace}(A \cdot B^T)`.

These are the inputs for computing the Killing form of a matrix Lie algebra, whose adjoint
operators are combinations of left and right multiplications.

The same formula for the coordinate space $`n \to R`, with the coordinate vectors {name}`Pi.single`
applied to $`i` and $`1` as a basis, is recorded alongside: the trace of an endomorphism $`f` of
$`n \to R` is the sum of the coefficients $`f(\operatorname{single}(i, 1))(i)`.

## Main results

* {forward}`LinearMap.trace_eq_sum_apply_single_apply`: the trace of an endomorphism of the square
  matrices in terms of matrix units.
* {forward}`LinearMap.trace_eq_sum_apply_single`: the trace of an endomorphism of the coordinate
  space in terms of coordinate vectors.
* {forward}`Matrix.trace_mulLeft_comp_mulRight`: the trace of $`Z \mapsto A \cdot Z \cdot B` is
  {tactic}`trace A * trace B`.
* {forward}`Matrix.trace_mulLeft`, {forward}`Matrix.trace_mulRight`: the traces of left and right
  multiplication.
* {forward}`Matrix.trace_mulLeft_comp_mulRight_comp_transpose`: the trace of
  $`Z \mapsto A \cdot Z^T \cdot B` is $`\operatorname{trace}(A \cdot B^T)`.
-/

public section

open Matrix

variable {n R : Type*} [Fintype n] [CommSemiring R]

/-- The trace of an endomorphism {lean}`f` of the square matrices is the sum over all matrix units
{name}`Matrix.single` applied to $`i`, $`j` and $`1` of the $`(i, j)` entry of their image. -/
theorem LinearMap.trace_eq_sum_apply_single_apply [DecidableEq n]
    (f : Matrix n n R →ₗ[R] Matrix n n R) :
    LinearMap.trace R (Matrix n n R) f = ∑ i, ∑ j, f (Matrix.single i j 1) i j := by
  rw [LinearMap.trace_eq_matrix_trace R (stdBasis R n n), Matrix.trace, Fintype.sum_prod_type]
  simp only [diag_apply, LinearMap.toMatrix_apply, stdBasis_eq_single, stdBasis_repr_apply]

/-- The trace of an endomorphism {lean}`f` of the coordinate space $`n \to R` is the sum over all
coordinate vectors {name}`Pi.single` applied to $`i` and $`1` of the coordinate $`i` of their image.
-/
theorem LinearMap.trace_eq_sum_apply_single [DecidableEq n] (f : Module.End R (n → R)) :
    LinearMap.trace R (n → R) f = ∑ i, f (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R n), LinearMap.toMatrix_eq_toMatrix',
    Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ LinearMap.toMatrix'_apply f i i

namespace Matrix

/-- The trace of the operator $`Z \mapsto A \cdot Z \cdot B` on square matrices is
{lean}`trace A * trace B`. -/
@[simp]
theorem trace_mulLeft_comp_mulRight (A B : Matrix n n R) :
    LinearMap.trace R (Matrix n n R) (LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B) =
      A.trace * B.trace := by
  classical
  rw [LinearMap.trace_eq_sum_apply_single_apply]
  simp [Matrix.trace, Matrix.mul_apply, single, Finset.sum_mul_sum, ite_and]

/-- The trace of left multiplication by {lean}`A` on square matrices is
$`\operatorname{card} n \cdot \operatorname{trace}(A)`. -/
@[simp]
theorem trace_mulLeft (A : Matrix n n R) :
    LinearMap.trace R (Matrix n n R) (LinearMap.mulLeft R A) = Fintype.card n * A.trace := by
  classical
  simpa [mul_comm] using trace_mulLeft_comp_mulRight A 1

/-- The trace of right multiplication by {lean}`B` on square matrices is
$`\operatorname{card} n \cdot \operatorname{trace}(B)`. -/
@[simp]
theorem trace_mulRight (B : Matrix n n R) :
    LinearMap.trace R (Matrix n n R) (LinearMap.mulRight R B) = Fintype.card n * B.trace := by
  classical
  simpa using trace_mulLeft_comp_mulRight 1 B

/-- The trace of the operator $`Z \mapsto A \cdot Z^T \cdot B` on square matrices is
{lean}`trace (A * Bᵀ)`, the sum of the products $`A(i, j) \cdot B(i, j)` of corresponding entries.
-/
@[simp]
theorem trace_mulLeft_comp_mulRight_comp_transpose (A B : Matrix n n R) :
    LinearMap.trace R (Matrix n n R) (LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B ∘ₗ
      (transposeLinearEquiv n n R R).toLinearMap) = (A * Bᵀ).trace := by
  classical
  rw [LinearMap.trace_eq_sum_apply_single_apply]
  simp [Matrix.trace, Matrix.mul_apply, single, ite_and]

end Matrix
