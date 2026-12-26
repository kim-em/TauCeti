/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Representations of the general linear group as functions of matrices

A representation $`\rho` of $`\operatorname{GL}_n(R)` is defined only on invertible matrices.
Extending it by zero to all square matrices ({forward}`Representation.matrixFun`) turns its matrix
coefficients into functions on the space of matrices, so that one can ask whether they are
polynomial, continuous or holomorphic on the invertible matrices. This is how the weights of Siegel
modular forms are required to be holomorphic.

## Main definitions

* {forward}`Representation.matrixFun`: a representation of $`\operatorname{GL}_n(R)` extended by
  zero to all matrices.

## Main results

* {forward}`Representation.matrixFun_coe`: on an invertible matrix the matrix function is the
  representation.
* {forward}`Representation.matrixFun_prod`: the matrix function of a direct sum acts componentwise.
-/

public section

namespace Representation

variable {R n V W : Type*} [CommSemiring R] [Fintype n] [DecidableEq n] [AddCommMonoid V]
  [Module R V] [AddCommMonoid W] [Module R W]

open scoped Classical in
/-- The *matrix function* of a representation {lean}`ρ` of $`\operatorname{GL}_n(R)`: the
endomorphism $`\rho(A)` for an invertible matrix {lean}`A`, and $`0` for a singular one. Its
holomorphy on the invertible matrices is the holomorphy of the weight {lean}`ρ` of a Siegel modular
form. -/
noncomputable def matrixFun (ρ : Representation R (GL n R) V) (A : Matrix n n R) :
    Module.End R V :=
  if h : IsUnit A then ρ h.unit else 0

theorem matrixFun_of_isUnit (ρ : Representation R (GL n R) V) {A : Matrix n n R}
    (h : IsUnit A) : ρ.matrixFun A = ρ h.unit := by
  simp [matrixFun, h]

theorem matrixFun_of_not_isUnit (ρ : Representation R (GL n R) V) {A : Matrix n n R}
    (h : ¬IsUnit A) : ρ.matrixFun A = 0 := by
  simp [matrixFun, h]

/-- On an invertible matrix the matrix function is the representation. -/
@[simp]
theorem matrixFun_coe (ρ : Representation R (GL n R) V) (g : GL n R) :
    ρ.matrixFun g = ρ g := by
  rw [matrixFun_of_isUnit ρ g.isUnit, IsUnit.unit_of_val_units]

/-- The matrix function of a direct sum acts componentwise. -/
@[simp]
theorem matrixFun_prod (ρ : Representation R (GL n R) V) (σ : Representation R (GL n R) W)
    (A : Matrix n n R) : (ρ.prod σ).matrixFun A = (ρ.matrixFun A).prodMap (σ.matrixFun A) := by
  by_cases h : IsUnit A
  · rw [matrixFun_of_isUnit _ h, matrixFun_of_isUnit _ h, matrixFun_of_isUnit _ h]
    ext <;> simp
  · rw [matrixFun_of_not_isUnit _ h, matrixFun_of_not_isUnit _ h, matrixFun_of_not_isUnit _ h]
    ext <;> simp

end Representation
