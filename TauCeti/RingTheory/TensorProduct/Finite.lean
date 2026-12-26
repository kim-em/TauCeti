/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.TensorProduct.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of tensor products over a larger scalar ring

Let $`S` be an $`R`-algebra, $`M` a finite $`S`-module and $`N` a finite $`R`-module. Then
$`M \otimes_{R} N`, with $`S` acting through $`M`, is a finite $`S`-module. This is the finiteness
counterpart of Mathlib's
{name (scope := "Mathlib.LinearAlgebra.FreeModule.Basic")}`Module.Free.tensor`; Mathlib's
{name}`Module.Finite.tensorProduct` is the case $`S = R` and {name}`Module.Finite.base_change` the
case $`M = S`.

Conversely, tensoring with a nonzero free module reflects finiteness: a coordinate functional of
such a module is onto the scalars, so it exhibits $`M` as a quotient of the tensor product.

## Main results

* {forward}`Module.Finite.tensor`: $`M \otimes_{R} N` is finite over $`S`.
* {forward}`Module.Finite.of_tensorProduct_left`: if $`M \otimes_{R} N` is finite and $`N` is free
  and nonzero, then $`M` is finite.
* {forward}`Module.Finite.of_tensorProduct_self`: a free module whose tensor square is finite is
  finite.
* {forward}`Module.Finite.of_baseChange`: a free module whose base change to a nontrivial algebra is
  finite is finite.
-/

public section

open TensorProduct

namespace Module.Finite

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M] [Module S M] [IsScalarTower R S M] [AddCommMonoid N] [Module R N]

/-- The tensor product of a finite {lean}`S`-module with a finite {lean}`R`-module is a finite
{lean}`S`-module. -/
instance tensor [Module.Finite S M] [Module.Finite R N] : Module.Finite S (M ⊗[R] N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R N
  exact .of_surjective ((AlgebraTensorModule.lTensor S M f) ∘ₗ
    (TensorProduct.piScalarRight R S M (Fin n)).symm.toLinearMap)
    ((LinearMap.lTensor_surjective M hf).comp (LinearEquiv.surjective _))

/-- If $`M \otimes_{R} N` is finite and {lean}`N` is free and nonzero, then {lean}`M` is finite: a
coordinate functional of {lean}`N` is onto {lean}`R`, so $`M \simeq M \otimes_{R} R` is a quotient
of $`M \otimes_{R} N`. No freeness or finiteness of {lean}`M` is assumed. -/
theorem of_tensorProduct_left [Module.Free R N] [Nontrivial N]
    (h : Module.Finite R (M ⊗[R] N)) : Module.Finite R M := by
  let b := Module.Free.chooseBasis R N
  obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex R N) := b.index_nonempty
  have hsurj : Function.Surjective (b.coord i) := fun r ↦ ⟨r • b i, by simp⟩
  exact .of_surjective ((TensorProduct.rid R M).toLinearMap ∘ₗ LinearMap.lTensor M (b.coord i))
    ((TensorProduct.rid R M).surjective.comp (LinearMap.lTensor_surjective M hsurj))

/-- A free module whose tensor square is finite is itself finite. -/
theorem of_tensorProduct_self [Module.Free R M] (h : Module.Finite R (M ⊗[R] M)) :
    Module.Finite R M := by
  obtain hM | hM := subsingleton_or_nontrivial M
  · infer_instance
  · exact of_tensorProduct_left h

/-- A free module whose base change to a nontrivial algebra is finite is itself finite: the
base change of a basis is a basis of the same index type. -/
theorem of_baseChange {R S N : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    [Nontrivial S] [AddCommMonoid N] [Module R N] [Module.Free R N]
    (h : Module.Finite S (S ⊗[R] N)) : Module.Finite R N := by
  let b := Module.Free.chooseBasis R N
  have := Module.Finite.finite_basis (Algebra.TensorProduct.basis S b)
  exact Module.Finite.of_basis b

end Module.Finite
