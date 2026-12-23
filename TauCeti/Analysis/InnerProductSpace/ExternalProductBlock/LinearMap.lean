/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Basic
import TauCeti.Analysis.Normed.Operator.Banach
import scripts.DocRoles

set_option doc.verso true

/-!
# The external product block of linear maps

Let $`a : V_0 \to V_1` and $`b : W_0 \to W_1` be linear maps between finite-dimensional inner
product spaces. The block

$`\begin{pmatrix} a \otimes 1 & -(1 \otimes b^\dagger) \\ 1 \otimes b & a^\dagger \otimes 1 \end{pmatrix} : (V_0 \otimes W_0) \times (V_1 \otimes W_1) \to (V_1 \otimes W_0) \times (V_0 \otimes W_1)`,

written with {name}`LinearMap.prod`, {name}`LinearMap.coprod`, {name}`LinearMap.rTensor`,
{name}`LinearMap.lTensor` and {name}`LinearMap.adjoint`, is the external product block
{name}`ContinuousLinearMap.externalProductBlock` of $`a` and $`b` read without the $`L^2` structure
of the two sums. This is how the block appears fibrewise, for instance for the symbols of external
products of operators between vector bundles, whose fibres are not given the $`L^2` structure of
{lean}`WithLp 2`.

This file transfers the invertibility of the external product block: the linear block is bijective
as soon as $`a` is ({forward}`LinearMap.bijective_prod_coprod_rTensor_lTensor_of_left`) or as soon
as $`b` is ({forward}`LinearMap.bijective_prod_coprod_rTensor_lTensor_of_right`), by
{name}`ContinuousLinearMap.isInvertible_externalProductBlock_of_left` and
{name}`ContinuousLinearMap.isInvertible_externalProductBlock_of_right`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbol complexes).
-/

public section

open Function
open scoped TensorProduct

namespace LinearMap

variable {𝕜 V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [FiniteDimensional 𝕜 V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [FiniteDimensional 𝕜 V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [FiniteDimensional 𝕜 W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [FiniteDimensional 𝕜 W₁]
  {a : V₀ →ₗ[𝕜] V₁} {b : W₀ →ₗ[𝕜] W₁}

/-- The linear block
$`\begin{pmatrix} a \otimes 1 & -(1 \otimes b^\dagger) \\ 1 \otimes b & a^\dagger \otimes 1 \end{pmatrix}`
is bijective when the external product block of {lean}`a` and {lean}`b` is invertible: it is that
block read without the $`L^2` structure.
-/
private theorem bijective_prod_coprod_rTensor_lTensor_of_isInvertible [CompleteSpace V₀]
    [CompleteSpace V₁] [CompleteSpace W₀] [CompleteSpace W₁]
    (h : (ContinuousLinearMap.externalProductBlock (LinearMap.toContinuousLinearMap a)
      (LinearMap.toContinuousLinearMap b)).IsInvertible) :
    Bijective (((a.rTensor W₀).coprod (-(adjoint b).lTensor V₁)).prod
      ((b.lTensor V₀).coprod ((adjoint a).rTensor W₁))) := by
  obtain ⟨e, he⟩ := h
  convert (WithLp.ofLp_bijective 2).comp (e.bijective.comp (WithLp.toLp_bijective 2)) using 1
  ext w : 1
  rw [Function.comp_apply, Function.comp_apply, ← ContinuousLinearEquiv.coe_coe, he]
  simp [ContinuousLinearMap.externalProductBlock_apply, adjoint_eq_toCLM_adjoint, sub_eq_add_neg]

/-- In finite dimensions, the linear block
$`\begin{pmatrix} a \otimes 1 & -(1 \otimes b^\dagger) \\ 1 \otimes b & a^\dagger \otimes 1 \end{pmatrix}`
of a bijective {lean}`a` and an arbitrary {lean}`b` is bijective. -/
theorem bijective_prod_coprod_rTensor_lTensor_of_left (ha : Bijective a) (b : W₀ →ₗ[𝕜] W₁) :
    Bijective (((a.rTensor W₀).coprod (-(adjoint b).lTensor V₁)).prod
      ((b.lTensor V₀).coprod ((adjoint a).rTensor W₁))) := by
  have := FiniteDimensional.completeSpace 𝕜 V₀
  have := FiniteDimensional.completeSpace 𝕜 V₁
  have := FiniteDimensional.completeSpace 𝕜 W₀
  have := FiniteDimensional.completeSpace 𝕜 W₁
  exact bijective_prod_coprod_rTensor_lTensor_of_isInvertible
    (ContinuousLinearMap.isInvertible_externalProductBlock_of_left
      ((ContinuousLinearMap.isInvertible_iff_bijective
        (f := LinearMap.toContinuousLinearMap a)).2 ha) (LinearMap.toContinuousLinearMap b))

/-- In finite dimensions, the linear block
$`\begin{pmatrix} a \otimes 1 & -(1 \otimes b^\dagger) \\ 1 \otimes b & a^\dagger \otimes 1 \end{pmatrix}`
of an arbitrary {lean}`a` and a bijective {lean}`b` is bijective. -/
theorem bijective_prod_coprod_rTensor_lTensor_of_right (a : V₀ →ₗ[𝕜] V₁) (hb : Bijective b) :
    Bijective (((a.rTensor W₀).coprod (-(adjoint b).lTensor V₁)).prod
      ((b.lTensor V₀).coprod ((adjoint a).rTensor W₁))) := by
  have := FiniteDimensional.completeSpace 𝕜 V₀
  have := FiniteDimensional.completeSpace 𝕜 V₁
  have := FiniteDimensional.completeSpace 𝕜 W₀
  have := FiniteDimensional.completeSpace 𝕜 W₁
  exact bijective_prod_coprod_rTensor_lTensor_of_isInvertible
    (ContinuousLinearMap.isInvertible_externalProductBlock_of_right
      ((ContinuousLinearMap.isInvertible_iff_bijective
        (f := LinearMap.toContinuousLinearMap b)).2 hb) (LinearMap.toContinuousLinearMap a))

end LinearMap
