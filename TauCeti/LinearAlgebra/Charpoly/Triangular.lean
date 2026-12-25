/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Basis.Triangular
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic polynomial of a triangular endomorphism

An endomorphism $`f` of a finite free module with a basis $`b`, a {name}`Module.Basis` of $`M` over
$`R` indexed by {name}`Fin` $`n`, such that each $`f(b(j)) - c(j) \cdot b(j)` lies in the span
$`\operatorname{flag}_b(j)` ({name}`Module.Basis.flag`) of the earlier basis vectors, has an
upper-triangular matrix in $`b` with diagonal $`c`
({name}`Module.Basis.linearMap_toMatrix_isUpperTriangular_of_sub_smul_mem_flag`). Its
characteristic polynomial is therefore $`\prod_j (X - C(c(j)))`.

## Main results

* {forward}`Module.Basis.linearMap_charpoly_eq_prod_of_sub_smul_mem_flag`: the characteristic
  polynomial of an endomorphism that is triangular with respect to the flag of a basis is the
  product of the $`X - C(c(j))` over its diagonal coefficients $`c(j)`.
-/

public section

namespace Module.Basis

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
  (b : Basis (Fin n) R M) {f : M →ₗ[R] M} {c : Fin n → R}

open Polynomial in
/-- If each $`f(b(j)) - c(j) \cdot b(j)` lies in the span
$`\operatorname{flag}_b(j)` ({lean}`b.flag`) of the earlier basis vectors, the characteristic
polynomial of {lean}`f` is {lean}`∏ j, (X - C (c j))`. -/
theorem linearMap_charpoly_eq_prod_of_sub_smul_mem_flag [Module.Free R M] [Module.Finite R M]
    (h : ∀ j, f (b j) - c j • b j ∈ b.flag j.castSucc) :
    f.charpoly = ∏ j, (X - C (c j)) := by
  rw [← LinearMap.charpoly_toMatrix f b, Matrix.charpoly_of_isUpperTriangular _
    (b.linearMap_toMatrix_isUpperTriangular_of_sub_smul_mem_flag h)]
  simp only [b.linearMap_toMatrix_apply_self_of_sub_smul_mem_flag h]

end Module.Basis
