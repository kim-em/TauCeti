/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.StdBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinates in the standard basis of matrices

The coordinate of a matrix $`M` at the index $`(i, j)` in the standard basis {name}`Matrix.stdBasis`
of {forward_lean}`Matrix m n R` is its entry {forward_lean}`(M : Matrix m n R) i j`
({forward}`Matrix.stdBasis_repr_apply`).
-/

public section

namespace Matrix

variable {R m n : Type*} [Fintype m] [Finite n] [Semiring R]

/-- The coordinate of a matrix at {lean}`p` in the standard basis is its entry at {lean}`p`. -/
@[simp]
theorem stdBasis_repr_apply (M : Matrix m n R) (p : m × n) :
    (stdBasis R m n).repr M p = M p.1 p.2 := by
  simp [stdBasis]

end Matrix
