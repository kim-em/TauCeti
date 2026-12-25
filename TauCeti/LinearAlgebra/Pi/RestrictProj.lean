/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection of a product onto a set of coordinates

For a decidable predicate $`p` on the index set $`\iota`, the projection
{forward}`TauCeti.restrictProj` (applied to $`R` and $`p`), an $`R`-linear endomorphism of
$`\prod_i M_i`, keeps the coordinates at the indices satisfying $`p` and replaces the others by
zero ({forward}`TauCeti.restrictProj_apply`). It is the
product-type analogue of {name (scope := "Mathlib.Data.DFinsupp.Module")}`DFinsupp.filterLinearMap`,
as an endomorphism of the product.

The chains of the Bott complex restricted to a set of critical components, and the chains of a
complex filtered by a value on its generators, are the motivating examples.
-/

public section

namespace TauCeti

variable {R : Type*} [Semiring R] {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]

variable (R) (p : ι → Prop) [DecidablePred p] in
/-- *The projection onto the coordinates in {lean}`p`*, which keeps the coordinates at the indices
of {lean}`p` and replaces the others by zero. -/
def restrictProj : (∀ i, M i) →ₗ[R] ∀ i, M i :=
  LinearMap.pi fun i ↦ if p i then LinearMap.proj i else 0

@[simp]
theorem restrictProj_apply {p : ι → Prop} [DecidablePred p] (x : ∀ i, M i) (i : ι) :
    restrictProj R p x i = if p i then x i else 0 := by
  by_cases hi : p i <;> simp [restrictProj, hi]

end TauCeti
