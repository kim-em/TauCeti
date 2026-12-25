/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of tensor algebras

A linear map $`f` from $`M` to $`N` over $`R` induces the algebra homomorphism
{forward}`TensorAlgebra.map` of $`R` and $`f` between tensor algebras, sending each generator
$`\iota R m` to $`\iota R (f(m))`. This file constructs it from the universal property and proves
its identity and composition laws.

The construction and its lemma set follow Mathlib's
{name (scope := "Mathlib.LinearAlgebra.ExteriorAlgebra.Basic")}`ExteriorAlgebra.map` and
{name (scope := "Mathlib.LinearAlgebra.CliffordAlgebra.Basic")}`CliffordAlgebra.map`
({module -checked}`Mathlib.LinearAlgebra.ExteriorAlgebra.Basic` and
{module -checked}`Mathlib.LinearAlgebra.CliffordAlgebra.Basic`), and Tau Ceti's
{name (scope := "TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality")}`SymmetricAlgebra.map`.

## Main definitions

* {forward}`TensorAlgebra.map`: the algebra homomorphism induced by a linear map.

## Main results

* {forward}`TensorAlgebra.map_apply_ι`: evaluation of the induced map on a canonical generator.
* {forward}`TensorAlgebra.map_id` and {forward}`TensorAlgebra.map_comp_map`: functoriality laws.
-/

public section

namespace TensorAlgebra

variable (R : Type*) [CommSemiring R]
variable {M N P : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- The algebra homomorphism between tensor algebras induced by a linear map. -/
noncomputable def map (f : M →ₗ[R] N) : TensorAlgebra R M →ₐ[R] TensorAlgebra R N :=
  lift R ((ι R).comp f)

/-- The induced map sends a canonical generator {lean}`ι R m` to {lean}`ι R (f m)`. -/
@[simp]
theorem map_apply_ι (f : M →ₗ[R] N) (m : M) : map R f (ι R m) = ι R (f m) := by
  simp [map]

/-- The induced map commutes with the canonical generator maps. -/
@[simp]
theorem map_comp_ι (f : M →ₗ[R] N) : (map R f).toLinearMap ∘ₗ ι R = ι R ∘ₗ f :=
  LinearMap.ext <| map_apply_ι R f

/-- The identity linear map induces the identity algebra homomorphism. -/
@[simp]
theorem map_id : map R (LinearMap.id : M →ₗ[R] M) = AlgHom.id R (TensorAlgebra R M) :=
  hom_ext <| LinearMap.ext fun m ↦ by simp

/-- Composition of linear maps becomes composition of the induced algebra homomorphisms. -/
@[simp]
theorem map_comp_map (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    (map R g).comp (map R f) = map R (g.comp f) :=
  hom_ext <| LinearMap.ext fun m ↦ by simp

end TensorAlgebra
