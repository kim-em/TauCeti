/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.LinearAlgebra.Prod.Shear
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Determinant.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Shears of a product of topological modules

For a continuous linear map $`f` from $`M_2` to $`M_1` over $`R`, the *shear*
$`(x, y) \mapsto (x + f y, y)` is a continuous linear automorphism of $`M_1 \times M_2`
({forward}`ContinuousLinearMap.shearEquiv`), with inverse $`(x, y) \mapsto (x - f y, y)`. Mathlib's
{name}`ContinuousLinearEquiv.skewProd` shears the second factor along the first; this is the shear
of the first factor along the second. Its underlying linear equivalence is {name}`LinearMap.shear`
of $`f` ({forward}`ContinuousLinearMap.shearEquiv_toLinearEquiv`), from which it inherits its
algebraic laws.

The shear fixes $`M_1 \times 0` pointwise and does not change the second component
({forward}`ContinuousLinearMap.shearEquiv_comp_inl`,
{forward}`ContinuousLinearMap.snd_comp_shearEquiv`), so it maps the subspace $`M_1 \times 0` onto
itself ({forward}`ContinuousLinearMap.map_shearEquiv_ker_snd`). The shear along $`0` is the
identity, shears compose by adding the maps and the inverse of a shear is the shear along $`-f`
({forward}`ContinuousLinearMap.shearEquiv_zero`,
{forward}`ContinuousLinearMap.shearEquiv_trans_shearEquiv`,
{forward}`ContinuousLinearMap.shearEquiv_symm`). Composing $`\operatorname{coprod}(D_1, D_2)` with
the shear along $`f` gives $`\operatorname{coprod}(D_1, D_2 + D_1 \circ f)`
({forward}`ContinuousLinearMap.coprod_comp_shearEquiv`). Over a commutative ring the shear has
determinant one ({forward}`ContinuousLinearMap.det_shearEquiv`).
-/

public section

namespace ContinuousLinearMap

variable {R : Type*} [Ring R]
  {M₁ : Type*} [TopologicalSpace M₁] [AddCommGroup M₁] [Module R M₁] [IsTopologicalAddGroup M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂]
  (f : M₂ →L[R] M₁)

/-- The *shear* of $`M_1 \times M_2` along {lean}`f : M₂ →L[R] M₁`: the continuous linear
automorphism $`(x, y) \mapsto (x + f y, y)`, with inverse $`(x, y) \mapsto (x - f y, y)`
({forward}`ContinuousLinearMap.shearEquiv_apply`,
{forward}`ContinuousLinearMap.shearEquiv_symm_apply`). It is {name}`LinearMap.shear` of {lean}`f`,
which is continuous. -/
def shearEquiv : (M₁ × M₂) ≃L[R] M₁ × M₂ where
  toLinearEquiv := (f : M₂ →ₗ[R] M₁).shear
  continuous_toFun := (show Continuous fun x : M₁ × M₂ ↦ (x.1 + f x.2, x.2) by fun_prop).congr
    fun x ↦ (LinearMap.shear_apply _ x).symm
  continuous_invFun := (show Continuous fun x : M₁ × M₂ ↦ (x.1 - f x.2, x.2) by fun_prop).congr
    fun x ↦ (LinearMap.shear_symm_apply _ x).symm

/-- The underlying linear equivalence of the shear along {lean}`f` is {name}`LinearMap.shear` of
{lean}`f`. -/
@[simp]
theorem shearEquiv_toLinearEquiv : f.shearEquiv.toLinearEquiv = (f : M₂ →ₗ[R] M₁).shear :=
  (rfl)

@[simp]
theorem shearEquiv_apply (x : M₁ × M₂) : f.shearEquiv x = (x.1 + f x.2, x.2) :=
  LinearMap.shear_apply (f : M₂ →ₗ[R] M₁) x

@[simp]
theorem shearEquiv_symm_apply (x : M₁ × M₂) : f.shearEquiv.symm x = (x.1 - f x.2, x.2) :=
  LinearMap.shear_symm_apply (f : M₂ →ₗ[R] M₁) x

/-- The shear fixes $`M_1 \times 0` pointwise. -/
@[simp]
theorem shearEquiv_comp_inl :
    (f.shearEquiv : M₁ × M₂ →L[R] M₁ × M₂).comp (inl R M₁ M₂) = inl R M₁ M₂ :=
  ext fun x ↦ by simp

/-- The shear does not change the second component. -/
@[simp]
theorem snd_comp_shearEquiv :
    (snd R M₁ M₂).comp (f.shearEquiv : M₁ × M₂ →L[R] M₁ × M₂) = snd R M₁ M₂ :=
  ext fun x ↦ by simp

/-- The shear maps the horizontal subspace $`M_1 \times 0` onto itself. -/
theorem map_shearEquiv_ker_snd :
    (LinearMap.ker (LinearMap.snd R M₁ M₂)).map
        ((f.shearEquiv : M₁ × M₂ →L[R] M₁ × M₂) : M₁ × M₂ →ₗ[R] M₁ × M₂) =
      LinearMap.ker (LinearMap.snd R M₁ M₂) := by
  ext ⟨a, b⟩
  simp

/-- The shear along $`0` is the identity. -/
@[simp]
theorem shearEquiv_zero : (0 : M₂ →L[R] M₁).shearEquiv = ContinuousLinearEquiv.refl R _ :=
  ContinuousLinearEquiv.toLinearEquiv_injective LinearMap.shear_zero

/-- Shears compose by adding the maps. -/
theorem shearEquiv_trans_shearEquiv (g : M₂ →L[R] M₁) :
    f.shearEquiv.trans g.shearEquiv = (f + g).shearEquiv :=
  ContinuousLinearEquiv.toLinearEquiv_injective <| LinearMap.shear_trans_shear _ _

/-- The inverse of the shear along {lean}`f` is the shear along $`-f`. -/
theorem shearEquiv_symm : f.shearEquiv.symm = (-f).shearEquiv :=
  ContinuousLinearEquiv.toLinearEquiv_injective <| LinearMap.shear_symm _

/-- Composing {lean}`D₁.coprod D₂` with the shear along {lean}`f` gives
$`\operatorname{coprod}(D_1, D_2 + D_1 \circ f)`.
-/
theorem coprod_comp_shearEquiv {M : Type*} [TopologicalSpace M] [AddCommMonoid M] [Module R M]
    [ContinuousAdd M] (D₁ : M₁ →L[R] M) (D₂ : M₂ →L[R] M) :
    (D₁.coprod D₂).comp (f.shearEquiv : M₁ × M₂ →L[R] M₁ × M₂) = D₁.coprod (D₂ + D₁.comp f) :=
  ext fun x ↦ by simp [add_assoc, add_comm]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {R : Type*} [CommRing R]
  {M₁ : Type*} [TopologicalSpace M₁] [AddCommGroup M₁] [Module R M₁] [IsTopologicalAddGroup M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂]

/-- The shear along {lean}`f` has determinant one, including when $`M_1 \times M_2` has no finite
basis. -/
theorem det_shearEquiv (f : M₂ →L[R] M₁) :
    LinearMap.det (f.shearEquiv : (M₁ × M₂) →ₗ[R] M₁ × M₂) = 1 := by
  -- The coercion to a linear map goes through `toLinearEquiv`, which is `LinearMap.shear` of `f`.
  rw [shearEquiv_toLinearEquiv, LinearMap.det_coe_shear]

end ContinuousLinearMap
