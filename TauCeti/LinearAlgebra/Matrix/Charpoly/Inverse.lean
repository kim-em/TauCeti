/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Adjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverses of matrices lying in a subalgebra

The adjugate formula {name}`Matrix.adjugate_eq_smul_aeval_charpoly_divX` expresses the adjugate as a
polynomial in the matrix. Since the matrix inverse (see {name}`Matrix.inv_def`) is a scalar multiple
of the adjugate, a subalgebra containing the matrix also contains its inverse
({forward}`Matrix.nonsing_inv_mem`), even when the determinant is not a unit.
-/

public section

namespace Matrix

open Polynomial

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A subalgebra containing {lean}`A` also contains $`A^{-1}`, by the adjugate formula. -/
theorem nonsing_inv_mem {S : Subalgebra R (Matrix n n R)} {A : Matrix n n R} (hA : A ∈ S) :
    A⁻¹ ∈ S := by
  rw [Matrix.inv_def, Matrix.adjugate_eq_smul_aeval_charpoly_divX]
  refine S.smul_mem (S.smul_mem ?_ _) _
  rw [← coe_aeval_mk_apply (h := hA)]
  exact Subtype.property _

end Matrix
