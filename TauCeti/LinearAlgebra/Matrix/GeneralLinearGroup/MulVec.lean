/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Elements of a subgroup of the general linear group acting on vectors

Let $`H` be a subgroup of $`\operatorname{GL}(n, R)`. The matrix of a product $`g \cdot h` in $`H`
acts on a column vector by $`h` and then by $`g`
({forward}`Matrix.GeneralLinearGroup.coe_subgroup_mul_mulVec`). Proofs that follow vectors through
products of elements of $`H` use this instead of pushing the product through the coercions
$`H \to \operatorname{GL}(n, R) \to \operatorname{Matrix}(n, n, R)` by hand.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [DecidableEq n] [Fintype n] [Semiring R]

/-- For a subgroup {lean}`H` of {lean}`GL n R`, the matrix of a product $`g \cdot h` in {lean}`H`
acts on a vector by {lean}`h` and then by {lean}`g`. This is {name}`Matrix.mulVec_mulVec` read
backwards, for elements of {lean}`H`. It is not a simp lemma: {tactic}`simp` pushes the coercions
through the product instead. -/
theorem coe_subgroup_mul_mulVec {H : Subgroup (GL n R)} (g h : H) (v : n → R) :
    (((g * h : H) : GL n R) : Matrix n n R) *ᵥ v =
      ((g : GL n R) : Matrix n n R) *ᵥ (((h : GL n R) : Matrix n n R) *ᵥ v) := by
  rw [Subgroup.coe_mul, Units.val_mul, mulVec_mulVec]

end Matrix.GeneralLinearGroup
