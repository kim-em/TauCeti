/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinants of coordinatewise multiplication

Multiplication by $`f : \iota \to R` on the free module $`\iota \to R` acts diagonally in the
standard basis, so its determinant is the product $`\prod_i f(i)` of the coordinates of $`f`
({forward}`LinearMap.det_lmul_pi`). This is the finite-product analogue of Mathlib's
{name}`LinearMap.det_mulLeft` for multiplication on $`R`.

## Main results

* {forward}`LinearMap.det_lmul_pi`: $`\det(x \mapsto f \cdot x) = \prod_i f(i)` on $`\iota \to R`.
-/

public section

namespace LinearMap

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The determinant of multiplication by {lean}`f` on $`\iota \to R` is {lean}`∏ i, f i`. -/
theorem det_lmul_pi (f : ι → R) : LinearMap.det (Algebra.lmul R (ι → R) f) = ∏ i, f i := by
  classical
  have : Algebra.lmul R (ι → R) f = Matrix.toLin' (Matrix.diagonal f) := by
    ext v i
    simp [Matrix.mulVec_diagonal]
  rw [this, Matrix.toLin'_apply', Matrix.det_mulVecLin, Matrix.det_diagonal]

end LinearMap
