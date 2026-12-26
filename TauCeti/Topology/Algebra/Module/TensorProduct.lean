/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.Topology.Algebra.Module.ModuleTopology

set_option doc.verso true

/-!
# Continuity of change of coefficients on tensor products

For module topologies, a continuous algebra homomorphism $`B \to C` induces a continuous map
$`B \otimes_{A} M \to C \otimes_{A} M`. Only the source needs the module topology; the target can be
any topological $`C`-module. This applies in particular to restriction maps on finite modules over
topological algebras.

When $`T \otimes_{A} B` and $`B \otimes_{A} T` carry their $`T`-module topologies, swapping tensor
factors gives a continuous $`T`-algebra equivalence
{forward}`Algebra.TensorProduct.continuousCommRight` from $`T \otimes_{A} B` to $`B \otimes_{A} T`.
Precomposing a continuous $`T`-algebra equivalence $`e` from $`T \otimes_{A} B` to $`S` sending
$`1 \otimes b` to {name}`algebraMap` $`b` with this swap gives a continuous $`B`-algebra equivalence
{forward}`ContinuousAlgEquiv.ofCommRight` from $`B \otimes_{A} T` to $`S`.
-/

public section

namespace AlgHom

open TensorProduct

variable {A B C M : Type*} [CommSemiring A] [Semiring B] [Semiring C]
    [Algebra A B] [Algebra A C] [AddCommMonoid M] [Module A M]
    [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
    [TopologicalSpace (C ⊗[A] M)] [ContinuousAdd (C ⊗[A] M)]
    [ContinuousSMul C (C ⊗[A] M)]

/-- Changing coefficients along a continuous algebra homomorphism is continuous when the
source tensor product has the module topology over its coefficient algebra. -/
theorem continuous_rTensor (f : B →ₐ[A] C) (hf : Continuous f) :
    Continuous (f.toLinearMap.rTensor M) := by
  rw [← LinearMap.coe_baseChangeₛₗ_id]
  exact IsModuleTopology.continuous_of_linearMapₛₗ hf _

end AlgHom

namespace Algebra.TensorProduct

open scoped _root_.TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (A T B : Type*) [CommSemiring A] [CommSemiring T] [Semiring B]
  [Algebra A T] [Algebra A B] [TopologicalSpace T]
  [TopologicalSpace (T ⊗[A] B)] [IsModuleTopology T (T ⊗[A] B)]
  [TopologicalSpace (B ⊗[A] T)] [IsModuleTopology T (B ⊗[A] T)]

/-- Continuous upgrade of {name}`Algebra.TensorProduct.commRight`: when $`T \otimes_{A} B` and
$`B \otimes_{A} T` carry their {lean}`T`-module topologies (acting on the right factor of
$`B \otimes_{A} T`), swapping tensor factors is a continuous {lean}`T`-algebra equivalence
{lean}`T ⊗[A] B ≃A[T] B ⊗[A] T`. -/
noncomputable def continuousCommRight : T ⊗[A] B ≃A[T] B ⊗[A] T :=
  let h := (Algebra.TensorProduct.commRight A T B).toLinearEquiv
    |>.toContinuousLinearEquivOfIsModuleTopology
  { toAlgEquiv := Algebra.TensorProduct.commRight A T B
    continuous_toFun := h.continuous.congr fun _ ↦ by simp [h]
    continuous_invFun := h.symm.continuous.congr fun _ ↦ by simp [h] }

/-- Forgetting continuity from {name}`Algebra.TensorProduct.continuousCommRight` recovers
{name}`Algebra.TensorProduct.commRight`. -/
@[simp]
theorem continuousCommRight_toAlgEquiv :
    (continuousCommRight A T B).toAlgEquiv = Algebra.TensorProduct.commRight A T B := (rfl)

variable {A T B}

/-- {name}`Algebra.TensorProduct.continuousCommRight` acts as the ordinary tensor swap. -/
@[simp]
theorem continuousCommRight_apply (z : T ⊗[A] B) :
    continuousCommRight A T B z = Algebra.TensorProduct.comm A T B z := (rfl)

/-- The inverse of {name}`Algebra.TensorProduct.continuousCommRight` acts as the ordinary tensor
swap. -/
@[simp]
theorem continuousCommRight_symm_apply (w : B ⊗[A] T) :
    (continuousCommRight A T B).symm w = Algebra.TensorProduct.comm A B T w :=
  DFunLike.congr_fun (Algebra.TensorProduct.comm_symm (R := A) (A := T) (B := B)) w

end Algebra.TensorProduct

namespace ContinuousAlgEquiv

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {A B T S : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring T] [Semiring S]
  [Algebra A B] [Algebra A T] [Algebra B S] [Algebra T S]
  [TopologicalSpace T] [TopologicalSpace S]
  [TopologicalSpace (B ⊗[A] T)] [IsModuleTopology T (B ⊗[A] T)]
  [TopologicalSpace (T ⊗[A] B)] [IsModuleTopology T (T ⊗[A] B)]

/-- Continuous upgrade of {name}`AlgEquiv.ofCommRight`: when $`B \otimes_{A} T` and
$`T \otimes_{A} B` carry their {lean}`T`-module topologies, swapping tensor factors and applying
{lean}`e : T ⊗[A] B ≃A[T] S` is a continuous {lean}`B`-algebra equivalence {lean}`B ⊗[A] T ≃A[B] S`.
-/
noncomputable def ofCommRight (e : T ⊗[A] B ≃A[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) : B ⊗[A] T ≃A[B] S :=
  let hcomm := (Algebra.TensorProduct.continuousCommRight A T B).symm
  { toAlgEquiv := e.toAlgEquiv.ofCommRight he
    continuous_toFun := (e.continuous.comp hcomm.continuous).congr fun z ↦ by
      rw [Function.comp_apply, Algebra.TensorProduct.continuousCommRight_symm_apply]
      exact (e.toAlgEquiv.ofCommRight_apply he z).symm
    continuous_invFun := (hcomm.symm.continuous.comp e.symm.continuous).congr fun s ↦ by
      rw [Function.comp_apply, ContinuousAlgEquiv.symm_symm,
        Algebra.TensorProduct.continuousCommRight_apply, ← Algebra.TensorProduct.comm_symm]
      exact (e.toAlgEquiv.ofCommRight_symm_apply he s).symm }

/-- Forgetting continuity from {name}`ContinuousAlgEquiv.ofCommRight` recovers
{name}`AlgEquiv.ofCommRight`. -/
@[simp]
theorem ofCommRight_toAlgEquiv (e : T ⊗[A] B ≃A[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) :
    (e.ofCommRight he).toAlgEquiv = e.toAlgEquiv.ofCommRight he := (rfl)

/-- {name}`ContinuousAlgEquiv.ofCommRight` swaps tensor factors and applies {lean}`e`. -/
@[simp]
theorem ofCommRight_apply (e : T ⊗[A] B ≃A[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) (z : B ⊗[A] T) :
    e.ofCommRight he z = e (Algebra.TensorProduct.comm A B T z) :=
  e.toAlgEquiv.ofCommRight_apply he z

/-- The inverse of {name}`ContinuousAlgEquiv.ofCommRight` applies {lean}`e.symm` and swaps tensor
factors. -/
@[simp]
theorem ofCommRight_symm_apply (e : T ⊗[A] B ≃A[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) (s : S) :
    (e.ofCommRight he).symm s = (Algebra.TensorProduct.comm A B T).symm (e.symm s) :=
  e.toAlgEquiv.ofCommRight_symm_apply he s

end ContinuousAlgEquiv
