/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.RingTheory.IsTensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change along a ring epimorphism, and rational vector spaces

If $`R \to S` is an epimorphism of commutative rings ({name}`Algebra.IsEpi` for $`R` and $`S`), then
an $`S`-module is already its own extension of scalars from $`R` to $`S`: the identity, viewed as
$`R`-linear, exhibits it as such a base change. The main instance is $`\mathbb{Z} \to \mathbb{Q}`:
any additive map out of a $`\mathbb{Q}`-vector space into a $`\mathbb{Q}`-module is automatically
$`\mathbb{Q}`-linear. Consequently, for a $`\mathbb{Q}`-algebra $`A`, the concrete tensor product
$`A \otimes_{\mathbb{Q}} U` is a base change of $`U` along $`\mathbb{Z} \to A`, not merely along
$`\mathbb{Q} \to A`.

This is what allows a $`\mathbb{Q}`-vector space to be fed to constructions that take an integral
module together with an abstract model of its complexification, such as the conjugation and the pure
Hodge structures of the TauCeti/Geometry/Hodge directory.

## Main results

* {forward}`TauCeti.isBaseChange_restrictScalars_id`: for an epimorphism $`R \to S`, the identity of
  an $`S`-module, viewed as $`R`-linear, exhibits it as its own base change along $`R \to S`.
* {forward}`TauCeti.isBaseChange_ratTensorMap`: for a $`\mathbb{Q}`-algebra $`A`, the map
  $`u \mapsto 1 \otimes u` exhibits $`A \otimes_{\mathbb{Q}} U` as the base change of $`U` along
  $`\mathbb{Z} \to A`.
-/

public section

namespace TauCeti

open scoped TensorProduct

/-- If $`R \to S` is an epimorphism of commutative rings, then every {lean}`S`-module {lean}`U` is
its own base change along $`R \to S`: the identity map, viewed as a map of {lean}`R`-modules,
exhibits {lean}`U` as the extension of scalars of {lean}`U` from {lean}`R` to {lean}`S`. For
$`\mathbb{Z} \to \mathbb{Q}`, this says that a $`\mathbb{Q}`-vector space is its own
rationalification. -/
theorem isBaseChange_restrictScalars_id (R S U : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Algebra.IsEpi R S] [AddCommMonoid U] [Module R U] [Module S U]
    [IsScalarTower R S U] :
    IsBaseChange S ((LinearMap.id : U →ₗ[S] U).restrictScalars R) :=
  .of_equiv (TensorProduct.lid' R S U) fun _ ↦ by simp

variable (A : Type*) [CommRing A] [Algebra ℚ A]
variable (U : Type*) [AddCommGroup U] [Module ℚ U]

/-- The canonical map of a rational vector space into its scalar extension
$`A \otimes_{\mathbb{Q}} U`, viewed as a map of $`\mathbb{Z}`-modules. -/
def ratTensorMap : U →ₗ[ℤ] A ⊗[ℚ] U :=
  (TensorProduct.mk ℚ A U 1).restrictScalars ℤ

@[simp]
theorem ratTensorMap_apply (u : U) : ratTensorMap A U u = 1 ⊗ₜ[ℚ] u := (rfl)

/-- For a $`\mathbb{Q}`-algebra {lean}`A`, the tensor product $`A \otimes_{\mathbb{Q}} U` of a
rational vector space is a base change of {lean}`U` along $`\mathbb{Z} \to A`, and not only along
$`\mathbb{Q} \to A`. -/
theorem isBaseChange_ratTensorMap : IsBaseChange A (ratTensorMap A U) := by
  have := (isBaseChange_restrictScalars_id ℤ ℚ U).comp (TensorProduct.isBaseChange ℚ U A)
  rwa [LinearMap.restrictScalars_id, LinearMap.comp_id] at this

end TauCeti
