/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The tensor product form as a tensor product bilinear map

For bilinear forms valued in the base ring, the tensor product form {name}`LinearMap.BilinForm.tmul`
of $`B` and $`C` is the tensor product bilinear map {name}`LinearMap.BilinMap.tmul` applied to $`B`
and $`C`, with values in $`R \otimes R`, followed by multiplication
({forward}`LinearMap.BilinForm.tmul_eq_compr₂_mul'`).
-/

public section

namespace LinearMap.BilinForm

open TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- For forms valued in the base ring, the tensor product form is the tensor product bilinear map
followed by multiplication. -/
theorem tmul_eq_compr₂_mul' (B : LinearMap.BilinForm R M) (C : LinearMap.BilinForm R N) :
    B.tmul C = (LinearMap.BilinMap.tmul B C).compr₂ (LinearMap.mul' R R) := by
  apply TensorProduct.ext'
  intro m n
  apply TensorProduct.ext'
  intro m' n'
  simp [mul_comm]

end LinearMap.BilinForm
