/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.Domain
import scripts.DocRoles

set_option doc.verso true

/-!
# The rank of a tensor product of submodules

Over an integral domain, the image under {name}`Submodule.map₂` of {name}`TensorProduct.mk` of two
free submodules $`P` and $`Q`, spanned by their pure tensors, has {name}`Module.finrank` the
product of their
{name}`Module.finrank`s ({forward}`Submodule.finrank_map₂_tensorProductMk`). It is the image of
$`P \otimes Q \to M \otimes N`, which is injective because free modules are flat and $`R` is a
domain ({name}`TensorProduct.map_injective_of_flat_flat_of_isDomain`). Over a field every subspace
is free, so this computes the dimension of the tensor product of any two subspaces.
-/

public section

open Module

namespace Submodule

/-- Over an integral domain, the submodule spanned by the pure tensors of two free submodules has
{name}`finrank` the product of their {name}`finrank`s. Over a field this is the dimension of the
tensor product of any two subspaces. -/
@[simp]
theorem finrank_map₂_tensorProductMk {R M N : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : Submodule R M) (Q : Submodule R N)
    [Module.Free R P] [Module.Free R Q] :
    finrank R (map₂ (TensorProduct.mk R M N) P Q) = finrank R P * finrank R Q := by
  rw [← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (TensorProduct.map_injective_of_flat_flat_of_isDomain
      P.subtype Q.subtype P.subtype_injective Q.subtype_injective),
    Module.finrank_tensorProduct]

end Submodule
