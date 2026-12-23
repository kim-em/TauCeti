/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Basic
public import TauCeti.Analysis.Normed.Lp.ProdLp
public import TauCeti.RepresentationTheory.Continuous.TensorProduct
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Continuous.WithLpProd
import TauCeti.Analysis.InnerProductSpace.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariance of the external product block

Let $`A, A' : V_0 \to V_1` and $`B, B' : W_0 \to W_1` be bounded operators between Hilbert spaces,
and let $`S_0`, $`S_1`, $`T_0`, $`T_1` be unitary operators of $`V_0`, $`V_1`, $`W_0`, $`W_1`. If
$`S_0`, $`S_1` carry $`A` to $`A'` and $`T_0`, $`T_1` carry $`B` to $`B'`,

$`A' \circ S_0 = S_1 \circ A` and $`B' \circ T_0 = T_1 \circ B`,

then the tensor products of these unitaries carry the external product block
$`\begin{pmatrix} A \otimes 1 & -(1 \otimes B^\dagger) \\ 1 \otimes B & A^\dagger \otimes 1 \end{pmatrix}`
({name}`ContinuousLinearMap.externalProductBlock`) of $`A` and $`B` to that of $`A'` and $`B'`:

$`\begin{pmatrix} A' \otimes 1 & -(1 \otimes B'^\dagger) \\ 1 \otimes B' & A'^\dagger \otimes 1 \end{pmatrix} \circ (S_0 \otimes T_0 \oplus S_1 \otimes T_1) =`
$`(S_1 \otimes T_0 \oplus S_0 \otimes T_1) \circ \begin{pmatrix} A \otimes 1 & -(1 \otimes B^\dagger) \\ 1 \otimes B & A^\dagger \otimes 1 \end{pmatrix}`

({forward}`ContinuousLinearMap.externalProductBlock_comp_withLpProdMap_mapL_of_mem_unitary`).
Unitarity enters only through the adjoint entries: it makes the adjoints intertwine in the reverse
direction, $`A'^\dagger \circ S_1 = S_0 \circ A^\dagger`
({name}`ContinuousLinearMap.adjoint_comp_eq_comp_adjoint_of_mem_unitary`), and the identity holds
for arbitrary operators $`S_0`, $`S_1`, $`T_0`, $`T_1` once both the operators and their adjoints
intertwine ({forward}`ContinuousLinearMap.externalProductBlock_comp_withLpProdMap_mapL`).

For unitary representations $`\sigma_{V_0}`, $`\sigma_{V_1}` of a group $`G` and $`\sigma_{W_0}`,
$`\sigma_{W_1}` of a group $`H`, this says that the external product block of intertwined operators
intertwines the representations
$`\sigma_{V_0} \boxtimes \sigma_{W_0} \oplus \sigma_{V_1} \boxtimes \sigma_{W_1}` and
$`\sigma_{V_1} \boxtimes \sigma_{W_0} \oplus \sigma_{V_0} \boxtimes \sigma_{W_1}` of $`G \times H`,
built from the external tensor products {name}`ContRepresentation.externalTensor` and the Hilbert
direct sums {name}`ContRepresentation.withLpProd`
({forward}`ContinuousLinearMap.externalProductBlock_comp_withLpProd_externalTensor`). These are the
actions of $`G \times H` on the even and odd parts of the graded tensor product, through which the
external product of two equivariant elliptic symbols is equivariant for the product group.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §2, p. 490 (the external product of symbol complexes) and §9 (the product of two
  equivariant elliptic operators).
-/

public section

open scoped TensorProduct

namespace ContinuousLinearMap

variable {𝕜 V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]

/-- *Intertwining the external product block.* If {lean}`S₀`, {lean}`S₁` carry {lean}`A` to
{lean}`A'` and {lean}`T₀`, {lean}`T₁` carry {lean}`B` to {lean}`B'`, and the adjoints are carried in
the reverse direction, then the tensor products of these operators carry the external product block
of {lean}`A` and {lean}`B` to that of {lean}`A'` and {lean}`B'`. -/
theorem externalProductBlock_comp_withLpProdMap_mapL {A A' : V₀ →L[𝕜] V₁}
    {B B' : W₀ →L[𝕜] W₁} {S₀ : V₀ →L[𝕜] V₀} {S₁ : V₁ →L[𝕜] V₁} {T₀ : W₀ →L[𝕜] W₀}
    {T₁ : W₁ →L[𝕜] W₁} (hA : A' ∘L S₀ = S₁ ∘L A) (hA' : adjoint A' ∘L S₁ = S₀ ∘L adjoint A)
    (hB : B' ∘L T₀ = T₁ ∘L B) (hB' : adjoint B' ∘L T₁ = T₀ ∘L adjoint B) :
    externalProductBlock A' B' ∘L
        (TensorProduct.mapL S₀ T₀).withLpProdMap 2 (TensorProduct.mapL S₁ T₁) =
      (TensorProduct.mapL S₁ T₀).withLpProdMap 2 (TensorProduct.mapL S₀ T₁) ∘L
        externalProductBlock A B := by
  have h₁ : A'.rTensor W₀ ∘L TensorProduct.mapL S₀ T₀ =
      TensorProduct.mapL S₁ T₀ ∘L A.rTensor W₀ := by
    rw [rTensor_comp_mapL, mapL_comp_rTensor, hA]
  have h₂ : (adjoint B').lTensor V₁ ∘L TensorProduct.mapL S₁ T₁ =
      TensorProduct.mapL S₁ T₀ ∘L (adjoint B).lTensor V₁ := by
    rw [lTensor_comp_mapL, mapL_comp_lTensor, hB']
  have h₃ : B'.lTensor V₀ ∘L TensorProduct.mapL S₀ T₀ =
      TensorProduct.mapL S₀ T₁ ∘L B.lTensor V₀ := by
    rw [lTensor_comp_mapL, mapL_comp_lTensor, hB]
  have h₄ : (adjoint A').rTensor W₁ ∘L TensorProduct.mapL S₁ T₁ =
      TensorProduct.mapL S₀ T₁ ∘L (adjoint A).rTensor W₁ := by
    rw [rTensor_comp_mapL, mapL_comp_rTensor, hA']
  ext w : 1
  have e₁ := congr($h₁ w.fst)
  have e₂ := congr($h₂ w.snd)
  have e₃ := congr($h₃ w.fst)
  have e₄ := congr($h₄ w.snd)
  simp only [comp_apply] at e₁ e₂ e₃ e₄
  simp only [comp_apply, externalProductBlock_apply, withLpProdMap_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, map_sub, map_add, e₁, e₂, e₃, e₄]

/-- *Intertwining the external product block by unitaries.* If unitary operators {lean}`S₀`,
{lean}`S₁` carry {lean}`A` to {lean}`A'`, $`A' \circ S_0 = S_1 \circ A`, and unitary operators
{lean}`T₀`, {lean}`T₁` carry {lean}`B` to {lean}`B'`, $`B' \circ T_0 = T_1 \circ B`, then
$`S_0 \otimes T_0 \oplus S_1 \otimes T_1` and $`S_1 \otimes T_0 \oplus S_0 \otimes T_1` carry the
external product block of {lean}`A` and {lean}`B` to that of {lean}`A'` and {lean}`B'`. -/
theorem externalProductBlock_comp_withLpProdMap_mapL_of_mem_unitary {A A' : V₀ →L[𝕜] V₁}
    {B B' : W₀ →L[𝕜] W₁} {S₀ : V₀ →L[𝕜] V₀} {S₁ : V₁ →L[𝕜] V₁} {T₀ : W₀ →L[𝕜] W₀}
    {T₁ : W₁ →L[𝕜] W₁} (hS₀ : S₀ ∈ unitary (V₀ →L[𝕜] V₀)) (hS₁ : S₁ ∈ unitary (V₁ →L[𝕜] V₁))
    (hT₀ : T₀ ∈ unitary (W₀ →L[𝕜] W₀)) (hT₁ : T₁ ∈ unitary (W₁ →L[𝕜] W₁))
    (hA : A' ∘L S₀ = S₁ ∘L A) (hB : B' ∘L T₀ = T₁ ∘L B) :
    externalProductBlock A' B' ∘L
        (TensorProduct.mapL S₀ T₀).withLpProdMap 2 (TensorProduct.mapL S₁ T₁) =
      (TensorProduct.mapL S₁ T₀).withLpProdMap 2 (TensorProduct.mapL S₀ T₁) ∘L
        externalProductBlock A B :=
  externalProductBlock_comp_withLpProdMap_mapL hA
    (adjoint_comp_eq_comp_adjoint_of_mem_unitary hS₀ hS₁ hA) hB
    (adjoint_comp_eq_comp_adjoint_of_mem_unitary hT₀ hT₁ hB)

/-- *The external product block of intertwiners is an intertwiner.* Let {lean}`σV₀`, {lean}`σV₁` be
unitary representations of a group {lean}`G` and {lean}`σW₀`, {lean}`σW₁` unitary representations of
a group {lean}`H`. If {lean}`A' ∘ σV₀ g = σV₁ g ∘ A` and {lean}`B' ∘ σW₀ h = σW₁ h ∘ B`, then the
external product block carries the action of $`(g, h)` on the even part
$`(V_0 \otimes W_0) \oplus (V_1 \otimes W_1)` to its action on the odd part
$`(V_1 \otimes W_0) \oplus (V_0 \otimes W_1)`, both being Hilbert direct sums of external tensor
products. -/
theorem externalProductBlock_comp_withLpProd_externalTensor {G H : Type*} [Group G] [Group H]
    {σV₀ : ContRepresentation 𝕜 G V₀} {σV₁ : ContRepresentation 𝕜 G V₁}
    {σW₀ : ContRepresentation 𝕜 H W₀} {σW₁ : ContRepresentation 𝕜 H W₁}
    (hσV₀ : σV₀.IsUnitary) (hσV₁ : σV₁.IsUnitary) (hσW₀ : σW₀.IsUnitary)
    (hσW₁ : σW₁.IsUnitary) {A A' : V₀ →L[𝕜] V₁} {B B' : W₀ →L[𝕜] W₁} {g : G} {h : H}
    (hA : A' ∘L σV₀ g = σV₁ g ∘L A) (hB : B' ∘L σW₀ h = σW₁ h ∘L B) :
    externalProductBlock A' B' ∘L
        (σV₀.externalTensor σW₀).withLpProd 2 (σV₁.externalTensor σW₁) (g, h) =
      (σV₁.externalTensor σW₀).withLpProd 2 (σV₀.externalTensor σW₁) (g, h) ∘L
        externalProductBlock A B := by
  simp only [ContRepresentation.withLpProd_apply_eq_withLpProdMap,
    ContRepresentation.externalTensor_apply]
  exact externalProductBlock_comp_withLpProdMap_mapL_of_mem_unitary (hσV₀.mem_unitary g)
    (hσV₁.mem_unitary g) (hσW₀.mem_unitary h) (hσW₁.mem_unitary h) hA hB

end ContinuousLinearMap
