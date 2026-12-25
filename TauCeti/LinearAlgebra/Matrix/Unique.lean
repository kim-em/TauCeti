/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Unique
import scripts.DocRoles

set_option doc.verso true

/-!
# Star equivalence for $`1 \times 1` matrices

For a singleton index type $`m` ({forward_lean}`[Unique m]`) and a non-unital, non-associative
semiring $`A` equipped with a {name}`Star` operation, reading off the unique entry upgrades
{name}`Matrix.uniqueRingEquiv` to a $`\star`-ring equivalence
{forward_lean}`Matrix.uniqueStarRingEquiv : Matrix m m A ≃⋆+* A`.

The equivalence takes {forward_lean}`[Fintype m]` as an explicit typeclass argument alongside
{forward_lean}`[Unique m]` so that the multiplication instance on {forward_lean}`Matrix m m A`
agrees definitionally with any ambient {forward_lean}`Fintype m` instance (such as on
{lean}`Fin 1`), while still synthesizing automatically from {forward_lean}`[Unique m]` when no
separate {forward_lean}`Fintype m` is in scope.

## Main definitions

* {forward}`Matrix.uniqueStarRingEquiv`: the $`\star`-ring equivalence from
  $`\operatorname{Matrix}(m, m, A)` to $`A` for {forward_lean}`[Unique m]`.
-/

public section

namespace Matrix

variable {m A : Type*} [Fintype m] [Unique m] [NonUnitalNonAssocSemiring A] [Star A]

/-- $`M_1(A)` and {lean}`A` are equivalent as $`\star`-rings by reading off the unique entry. -/
def uniqueStarRingEquiv : Matrix m m A ≃⋆+* A where
  __ := uniqueAddEquiv
  map_mul' M N := by
    cases Subsingleton.elim ‹Fintype m› Unique.fintype
    exact uniqueRingEquiv.map_mul' M N
  map_star' _ := rfl

@[simp]
theorem uniqueStarRingEquiv_apply (M : Matrix m m A) :
    uniqueStarRingEquiv M = M default default :=
  (rfl)

@[simp]
theorem uniqueStarRingEquiv_symm_apply (a : A) :
    (uniqueStarRingEquiv (m := m)).symm a = Matrix.of fun _ _ ↦ a :=
  (rfl)

end Matrix
