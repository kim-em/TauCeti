/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Topology.Algebra.UniformRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of a topological module to the completed ring

Let $`A` be a commutative topological ring with a compatible uniformity and $`M` a topological
$`A`-module with a compatible uniformity. For each $`m : M` the continuous linear map
$`a \mapsto a \cdot m` extends to the separated completions, giving $`\hat{A} \to \hat{M}`. These
maps are $`A`-bilinear in {forward_lean}`(â, m)` and define the canonical $`A`-linear map

$$`\hat{A} \otimes_A M \to \hat{M}`

({forward}`UniformSpace.Completion.ofTensorProduct`), sending $`a \otimes m` to the image of
$`a \cdot m` for $`a \in A`. It is the topological analogue of Mathlib's
{name (scope := "Mathlib.RingTheory.AdicCompletion.AsTensorProduct")}`AdicCompletion.ofTensorProduct`.
For finite modules over a Huber ring with a noetherian ring of definition it is bijective
({name (scope := "TauCeti.RingTheory.Huber.ModuleTopology.Completion")}`TauCeti.Huber.PairOfDefinition.ofTensorProduct_bijective`).

No completeness, separation or finiteness is assumed here.
-/

public section

open TensorProduct

namespace UniformSpace.Completion

variable (A : Type*) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  (M : Type*) [AddCommGroup M] [Module A M] [UniformSpace M] [IsUniformAddGroup M]
  [ContinuousSMul A M] [UniformContinuousConstSMul A M]

/-- The bilinear map $`(m, \hat{a}) \mapsto \hat{a} \cdot m`: for each $`m : M`, the completion of
$`a \mapsto a \cdot m`.
-/
private noncomputable def smulCompletion : M →ₗ[A] Completion A →ₗ[A] Completion M where
  toFun m := (ContinuousLinearMap.toSpanSingleton A m).completion.toLinearMap
  -- Both laws: the two sides are continuous on `Completion A` and agree on the dense image of `A`.
  map_add' m m' := LinearMap.coe_injective <| Completion.ext (by fun_prop) (by fun_prop)
    fun a ↦ by simp [coe_add, coe_smul]
  map_smul' c m := LinearMap.coe_injective <| Completion.ext (by fun_prop) (by fun_prop)
    fun a ↦ by simp [← coe_smul, smul_comm a c m]

/-- The canonical map $`\hat{A} \otimes_A M \to \hat{M}` from the base change of {lean}`M` to the
completion of {lean}`A` into the completion of {lean}`M`: it sends $`\hat{a} \otimes m` to the value
at {forward_lean}`â` of the completion of $`a \mapsto a \cdot m`. -/
noncomputable def ofTensorProduct : Completion A ⊗[A] M →ₗ[A] Completion M :=
  TensorProduct.lift (smulCompletion A M).flip

variable {A M}

/-- On a pure tensor $`\hat{a} \otimes m`, the canonical map is the completion of
$`a \mapsto a \cdot m`, evaluated at {forward_lean}`â`. -/
theorem ofTensorProduct_tmul (a : Completion A) (m : M) :
    ofTensorProduct A M (a ⊗ₜ m) = (ContinuousLinearMap.toSpanSingleton A m).completion a :=
  (rfl)

/-- The canonical map sends $`a \otimes m`, for $`a \in A`, to the image of $`a \cdot m` in the
completion. -/
@[simp]
theorem ofTensorProduct_coe_tmul (a : A) (m : M) :
    ofTensorProduct A M ((a : Completion A) ⊗ₜ m) = ↑(a • m) := by
  simp [ofTensorProduct_tmul]

/-- For fixed {lean}`m`, the canonical map is continuous in the completed scalar. -/
theorem continuous_ofTensorProduct_tmul (m : M) :
    Continuous fun a : Completion A ↦ ofTensorProduct A M (a ⊗ₜ m) :=
  (ContinuousLinearMap.toSpanSingleton A m).completion.continuous

end UniformSpace.Completion
