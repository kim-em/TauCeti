/-
Copyright (c) 2026 Robert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Compressing skew-adjoint matrices along maps intertwining two forms

Let $`J` and $`K` be square matrices, read as bilinear forms, and let $`P` and $`Q` be rectangular
matrices with $`P^T \cdot J = K \cdot Q` and $`J \cdot P = Q^T \cdot K`. Then
$`X \mapsto Q \cdot X \cdot P` sends matrices skew-adjoint for $`J` to matrices skew-adjoint for
$`K`.

This is how a skew-adjoint operator is restricted to a summand of an orthogonal decomposition,
with $`P` the inclusion of the summand and $`Q` the projection onto it. Exchanging the two roles
extends an operator on the summand by zero. No symmetry or nondegeneracy of the forms is needed.

## Main results

* {forward}`TauCeti.mul_mul_mem_skewAdjointMatricesLieSubalgebra`: the compression
  $`Q \cdot X \cdot P` of a matrix skew-adjoint for $`J` is skew-adjoint for $`K`.
-/

public section

open Matrix

namespace TauCeti

variable {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- If {lean}`P` and {lean}`Q` intertwine the forms {lean}`J` and {lean}`K`, in the sense that
$`P^T \cdot J = K \cdot Q` and $`J \cdot P = Q^T \cdot K`, then the compression $`Q \cdot X \cdot P`
of a matrix {lean}`X` skew-adjoint for {lean}`J` is skew-adjoint for {lean}`K`. -/
theorem mul_mul_mem_skewAdjointMatricesLieSubalgebra {J : Matrix n n R} {K : Matrix m m R}
    {P : Matrix n m R} {Q : Matrix m n R} (hP : Pᵀ * J = K * Q) (hQ : J * P = Qᵀ * K)
    {X : Matrix n n R} (hX : X ∈ skewAdjointMatricesLieSubalgebra J) :
    Q * X * P ∈ skewAdjointMatricesLieSubalgebra K := by
  simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hX ⊢
  calc
    _ = Pᵀ * (Xᵀ * (Qᵀ * K)) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Pᵀ * (Xᵀ * J) * P := by rw [← hQ, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = Pᵀ * J * (-X * P) := by rw [hX, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = _ := by rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc Q, Matrix.mul_neg, Matrix.neg_mul]

end TauCeti
