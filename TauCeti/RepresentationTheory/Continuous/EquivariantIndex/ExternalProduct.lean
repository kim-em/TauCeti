/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.Continuous.TensorProduct
public import TauCeti.RepresentationTheory.Continuous.TensorProduct.Completion
public import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.External
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.Prod
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RepresentationTheory.Continuous.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The equivariant index of an external product

Let $`A`, from $`\pi_0` to $`\pi_1`, be an intertwining map between unitary representations of a
group $`G` on Hilbert spaces $`V_0`, $`V_1`, and $`B`, from $`\rho_0` to $`\rho_1`, one between
unitary representations of a group $`H` on Hilbert spaces $`W_0`, $`W_1`. Their _external product
block_

$`D = \begin{pmatrix} A \otimes 1 & -(1 \otimes B^\dagger) \\ 1 \otimes B & A^\dagger \otimes 1 \end{pmatrix} : (V_0 \mathbin{\hat{\otimes}} W_0) \oplus (V_1 \mathbin{\hat{\otimes}} W_1) \to (V_1 \mathbin{\hat{\otimes}} W_0) \oplus (V_0 \mathbin{\hat{\otimes}} W_1)`

({name}`ContIntertwiningMap.externalProductBlockCompletion`) intertwines the actions of
$`G \times H`. It is the even-to-odd part of the graded tensor product
$`D_A \otimes 1 + \Gamma \otimes D_B`, the operator by which Atiyah and Singer multiply a
$`G`-equivariant elliptic operator and an $`H`-equivariant one. This file proves that *the
equivariant index is multiplicative*: when $`A` and $`B` are Fredholm and the four representations
strongly continuous,

$`\operatorname{ind}_{G \times H} D = \operatorname{ind}_G A \boxtimes \operatorname{ind}_H B`

in the representation ring of continuous finite-dimensional representations of $`G \times H`
({forward}`ContIntertwiningMap.equivariantIndex_externalProductBlockCompletion`). This refines the
multiplicativity of the Fredholm index
({name}`ContinuousLinearMap.index_externalProductBlockCompletion`), which is its character at the
identity.

The proof makes the kernel computations of
{name}`ContinuousLinearMap.kerExternalProductBlockCompletionEquiv` and
{name}`ContinuousLinearMap.kerAdjointExternalProductBlockCompletionEquiv` equivariant:

$`\ker D \cong (\ker A \boxtimes \ker B) \oplus (\ker A^\dagger \boxtimes \ker B^\dagger)` and
$`\ker D^\dagger \cong (\ker A^\dagger \boxtimes \ker B) \oplus (\ker A \boxtimes \ker B^\dagger)`

as representations of $`G \times H`
({forward}`ContIntertwiningMap.kerExternalProductBlockCompletionEquiv_kerRepresentation_apply`,
{forward}`ContIntertwiningMap.kerAdjointExternalProductBlockCompletionEquiv_kerRepresentation_apply`).
Since $`\operatorname{ind} T = [\ker T] - [\ker T^\dagger]` for unitary representations
({name}`ContIntertwiningMap.equivariantIndex_eq_sub_ker_adjoint`), and the class of the external
tensor product $`\sigma \boxtimes \tau` of two continuous finite-dimensional representations is the
external product of their classes
({name}`ContRepresentation.contRepRingExternalTensor_of_ofContRepresentation`), both sides expand to

$`[\ker A \boxtimes \ker B] + [\ker A^\dagger \boxtimes \ker B^\dagger] - [\ker A^\dagger \boxtimes \ker B] - [\ker A \boxtimes \ker B^\dagger]`.

## Main definitions

* {forward}`ContIntertwiningMap.kerExternalProductBlockCompletionEquiv` and
  {forward}`ContIntertwiningMap.kerAdjointExternalProductBlockCompletionEquiv`: the kernels of $`D`
  and of its adjoint as products of tensor products of kernels.

## Main statements

* {forward}`ContIntertwiningMap.kerExternalProductBlockCompletionEquiv_kerRepresentation_apply` and
  {forward}`ContIntertwiningMap.kerAdjointExternalProductBlockCompletionEquiv_kerRepresentation_apply`:
  these identifications are equivariant for $`G \times H`.
* {forward}`ContIntertwiningMap.equivariantIndex_externalProductBlockCompletion`: the equivariant
  index of the external product block is the external product of the equivariant indices.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §9, for the product of a $`G`-equivariant and an $`H`-equivariant elliptic operator and
  the multiplicativity of its index in $`R(G \times H)`.
-/

public section

noncomputable section

open CategoryTheory UniformSpace TensorProduct TauCeti

namespace ContIntertwiningMap

open ContRepresentation

section Monoid

variable {𝕜 G H V V' W W' : Type*} [RCLike 𝕜] [Monoid G] [Monoid H]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup V'] [InnerProductSpace 𝕜 V']
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [NormedAddCommGroup W'] [InnerProductSpace 𝕜 W']
  {π : ContRepresentation 𝕜 G V} {π' : ContRepresentation 𝕜 G V'}
  {ρ : ContRepresentation 𝕜 H W} {ρ' : ContRepresentation 𝕜 H W'}

/-- The inclusion $`\ker T \otimes \ker S \to V \otimes W` intertwines the external tensor product
of the kernel representations with that of {lean}`π` and {lean}`ρ`. -/
theorem mapIncl_externalTensor_kerRepresentation_apply (T : π →ⁱL π') (S : ρ →ⁱL ρ')
    (g : G × H) (x : T.toContinuousLinearMap.ker ⊗[𝕜] S.toContinuousLinearMap.ker) :
    mapIncl T.toContinuousLinearMap.ker S.toContinuousLinearMap.ker
        (T.kerRepresentation.externalTensor S.kerRepresentation g x) =
      π.externalTensor ρ g (mapIncl _ _ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Monoid

section Equivariance

variable {𝕜 G H X₀ X₁ Y₀ Y₁ X₀' X₁' Y₀' Y₁' Z : Type*} [RCLike 𝕜] [Monoid G] [Monoid H]
  [NormedAddCommGroup X₀] [InnerProductSpace 𝕜 X₀] [NormedAddCommGroup X₁] [InnerProductSpace 𝕜 X₁]
  [NormedAddCommGroup Y₀] [InnerProductSpace 𝕜 Y₀] [NormedAddCommGroup Y₁] [InnerProductSpace 𝕜 Y₁]
  [NormedAddCommGroup X₀'] [InnerProductSpace 𝕜 X₀'] [NormedAddCommGroup X₁']
  [InnerProductSpace 𝕜 X₁'] [NormedAddCommGroup Y₀'] [InnerProductSpace 𝕜 Y₀']
  [NormedAddCommGroup Y₁'] [InnerProductSpace 𝕜 Y₁'] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- If the inverse of an identification {lean}`e` of a submodule {lean}`M` of
$`(X_0 \mathbin{\hat{\otimes}} Y_0) \oplus (X_1 \mathbin{\hat{\otimes}} Y_1)` with
$`(p \otimes q) \times (p' \otimes q')` is the inclusion of tensors, then every $`w \in M` is the
pair of inclusions of the components of {lean}`e w`. -/
private theorem toLp_coe_mapIncl_apply
    {M : Submodule 𝕜 (WithLp 2 (Completion (X₀ ⊗[𝕜] Y₀) × Completion (X₁ ⊗[𝕜] Y₁)))}
    {p : Submodule 𝕜 X₀} {q : Submodule 𝕜 Y₀} {p' : Submodule 𝕜 X₁} {q' : Submodule 𝕜 Y₁}
    (e : M ≃ₗ[𝕜] (p ⊗[𝕜] q) × (p' ⊗[𝕜] q'))
    (he : ∀ x, (e.symm x : WithLp 2 (Completion (X₀ ⊗[𝕜] Y₀) × Completion (X₁ ⊗[𝕜] Y₁))) =
      WithLp.toLp 2 (((mapIncl p q x.1 : X₀ ⊗[𝕜] Y₀) : Completion (X₀ ⊗[𝕜] Y₀)),
        ((mapIncl p' q' x.2 : X₁ ⊗[𝕜] Y₁) : Completion (X₁ ⊗[𝕜] Y₁)))) (w : M) :
    WithLp.toLp 2 (((mapIncl p q (e w).1 : X₀ ⊗[𝕜] Y₀) : Completion (X₀ ⊗[𝕜] Y₀)),
        ((mapIncl p' q' (e w).2 : X₁ ⊗[𝕜] Y₁) : Completion (X₁ ⊗[𝕜] Y₁))) =
      (w : WithLp 2 (Completion (X₀ ⊗[𝕜] Y₀) × Completion (X₁ ⊗[𝕜] Y₁))) := by
  rw [← he, e.symm_apply_apply]

/-- An identification {lean}`e` of the kernel of an intertwining map {lean}`D` out of
$`(\pi_0 \mathbin{\hat{\boxtimes}} \rho_0) \oplus (\pi_1 \mathbin{\hat{\boxtimes}} \rho_1)` with
$`(\ker T \otimes \ker S) \times (\ker T' \otimes \ker S')`, whose inverse is the inclusion of
tensors of kernel vectors, intertwines the kernel representation of {lean}`D` with the external
tensor products of the kernel representations of {lean}`T`, {lean}`S`, {lean}`T'` and {lean}`S'`. -/
private theorem apply_kerRepresentation_of_coe_symm_apply
    {π₀ : ContRepresentation 𝕜 G X₀} {π₁ : ContRepresentation 𝕜 G X₁}
    {ρ₀ : ContRepresentation 𝕜 H Y₀} {ρ₁ : ContRepresentation 𝕜 H Y₁}
    {π₀' : ContRepresentation 𝕜 G X₀'} {π₁' : ContRepresentation 𝕜 G X₁'}
    {ρ₀' : ContRepresentation 𝕜 H Y₀'} {ρ₁' : ContRepresentation 𝕜 H Y₁'}
    {ψ : ContRepresentation 𝕜 (G × H) Z}
    (D : (π₀.externalTensorCompletion ρ₀).withLpProd 2 (π₁.externalTensorCompletion ρ₁) →ⁱL ψ)
    (T : π₀ →ⁱL π₀') (S : ρ₀ →ⁱL ρ₀') (T' : π₁ →ⁱL π₁') (S' : ρ₁ →ⁱL ρ₁')
    (e : D.toContinuousLinearMap.ker ≃ₗ[𝕜]
      (T.toContinuousLinearMap.ker ⊗[𝕜] S.toContinuousLinearMap.ker) ×
        (T'.toContinuousLinearMap.ker ⊗[𝕜] S'.toContinuousLinearMap.ker))
    (he : ∀ x, (e.symm x : WithLp 2 (Completion (X₀ ⊗[𝕜] Y₀) × Completion (X₁ ⊗[𝕜] Y₁))) =
      WithLp.toLp 2 (((mapIncl _ _ x.1 : X₀ ⊗[𝕜] Y₀) : Completion (X₀ ⊗[𝕜] Y₀)),
        ((mapIncl _ _ x.2 : X₁ ⊗[𝕜] Y₁) : Completion (X₁ ⊗[𝕜] Y₁))))
    (g : G × H) (w : D.toContinuousLinearMap.ker) :
    e (D.kerRepresentation g w) =
      (T.kerRepresentation.externalTensor S.kerRepresentation).prod
        (T'.kerRepresentation.externalTensor S'.kerRepresentation) g (e w) := by
  refine e.symm.injective (Subtype.ext ?_)
  rw [e.symm_apply_apply, he, coe_kerRepresentation_apply, ← toLp_coe_mapIncl_apply e he w]
  simp only [withLpProd_apply, WithLp.toLp_fst, WithLp.toLp_snd, ContRepresentation.prod_apply,
    ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd,
    mapIncl_externalTensor_kerRepresentation_apply]
  simp only [ContRepresentation.externalTensor_apply,
    ContRepresentation.externalTensorCompletion_apply, mapLCompletion_coe]

end Equivariance

section Group

variable {𝕜 G H V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜] [Group G] [Group H]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]
  {π₀ : ContRepresentation 𝕜 G V₀} {π₁ : ContRepresentation 𝕜 G V₁}
  {ρ₀ : ContRepresentation 𝕜 H W₀} {ρ₁ : ContRepresentation 𝕜 H W₁}
  (A : π₀ →ⁱL π₁) (B : ρ₀ →ⁱL ρ₁) (hπ₀ : π₀.IsUnitary) (hπ₁ : π₁.IsUnitary)
  (hρ₀ : ρ₀.IsUnitary) (hρ₁ : ρ₁.IsUnitary)
  [FiniteDimensional 𝕜 A.toContinuousLinearMap.ker]
  [FiniteDimensional 𝕜 B.toContinuousLinearMap.ker]
  [FiniteDimensional 𝕜 A.toContinuousLinearMap.adjoint.ker]
  [FiniteDimensional 𝕜 B.toContinuousLinearMap.adjoint.ker]

/-- The kernel of the equivariant external product block, identified with
$`(\ker A \otimes \ker B) \times (\ker A^\dagger \otimes \ker B^\dagger)` by
{name}`ContinuousLinearMap.kerExternalProductBlockCompletionEquiv`.
This identification is equivariant
({forward}`ContIntertwiningMap.kerExternalProductBlockCompletionEquiv_kerRepresentation_apply`). -/
def kerExternalProductBlockCompletionEquiv :
    (A.externalProductBlockCompletion B hπ₀ hπ₁ hρ₀ hρ₁).toContinuousLinearMap.ker ≃ₗ[𝕜]
      (A.toContinuousLinearMap.ker ⊗[𝕜] B.toContinuousLinearMap.ker) ×
        ((A.adjoint hπ₀ hπ₁).toContinuousLinearMap.ker ⊗[𝕜]
          (B.adjoint hρ₀ hρ₁).toContinuousLinearMap.ker) :=
  (LinearEquiv.ofEq _ _ (by rw [toContinuousLinearMap_externalProductBlockCompletion])).trans <|
    (ContinuousLinearMap.kerExternalProductBlockCompletionEquiv A.toContinuousLinearMap
      B.toContinuousLinearMap).trans <|
    (LinearEquiv.refl 𝕜 _).prodCongr <|
      TensorProduct.congr (.ofEq _ _ (by rw [toContinuousLinearMap_adjoint]))
        (.ofEq _ _ (by rw [toContinuousLinearMap_adjoint]))

/-- The identification of the kernel of the external product block sends a pair of tensors of
kernel vectors to the pair of the corresponding tensors. -/
@[simp]
theorem coe_kerExternalProductBlockCompletionEquiv_symm_apply
    (p : (A.toContinuousLinearMap.ker ⊗[𝕜] B.toContinuousLinearMap.ker) ×
      ((A.adjoint hπ₀ hπ₁).toContinuousLinearMap.ker ⊗[𝕜]
        (B.adjoint hρ₀ hρ₁).toContinuousLinearMap.ker)) :
    ((kerExternalProductBlockCompletionEquiv A B hπ₀ hπ₁ hρ₀ hρ₁).symm p :
        WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁))) =
      WithLp.toLp 2
        (((mapIncl _ _ p.1 : V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)),
          ((mapIncl _ _ p.2 : V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁))) := by
  simp only [kerExternalProductBlockCompletionEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, TensorProduct.congr_symm, LinearEquiv.ofEq_symm,
    ContinuousLinearMap.coe_kerExternalProductBlockCompletionEquiv_symm_apply,
    LinearEquiv.coe_ofEq_apply]
  rw [TensorProduct.mapIncl_congr _ _ (fun _ ↦ LinearEquiv.coe_ofEq_apply _ _)
    (fun _ ↦ LinearEquiv.coe_ofEq_apply _ _)]

/-- The identification of the kernel of the external product block sends a kernel vector to the
tensor of kernel vectors whose inclusion is its first component. -/
@[simp]
theorem coe_mapIncl_kerExternalProductBlockCompletionEquiv_apply_fst
    (w : (A.externalProductBlockCompletion B hπ₀ hπ₁ hρ₀ hρ₁).toContinuousLinearMap.ker) :
    ((mapIncl _ _ (kerExternalProductBlockCompletionEquiv A B hπ₀ hπ₁ hρ₀ hρ₁ w).1 :
        V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)) =
      (w : WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁))).fst := by
  rw [← toLp_coe_mapIncl_apply _
    (coe_kerExternalProductBlockCompletionEquiv_symm_apply A B hπ₀ hπ₁ hρ₀ hρ₁) w,
    WithLp.toLp_fst]

/-- The identification of the kernel of the external product block sends a kernel vector to the
tensor of kernel vectors whose inclusion is its second component. -/
@[simp]
theorem coe_mapIncl_kerExternalProductBlockCompletionEquiv_apply_snd
    (w : (A.externalProductBlockCompletion B hπ₀ hπ₁ hρ₀ hρ₁).toContinuousLinearMap.ker) :
    ((mapIncl _ _ (kerExternalProductBlockCompletionEquiv A B hπ₀ hπ₁ hρ₀ hρ₁ w).2 :
        V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁)) =
      (w : WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁))).snd := by
  rw [← toLp_coe_mapIncl_apply _
    (coe_kerExternalProductBlockCompletionEquiv_symm_apply A B hπ₀ hπ₁ hρ₀ hρ₁) w,
    WithLp.toLp_snd]

/-- *The kernel of the external product block, equivariantly*: the identification of the kernel of
$`D` with $`(\ker A \otimes \ker B) \times (\ker A^\dagger \otimes \ker B^\dagger)` intertwines the
action of $`G \times H` on the kernel with the external tensor products of the kernel
representations of {lean}`A`, {lean}`B`, {lean}`A.adjoint hπ₀ hπ₁` and {lean}`B.adjoint hρ₀ hρ₁`. -/
theorem kerExternalProductBlockCompletionEquiv_kerRepresentation_apply (g : G × H)
    (w : (A.externalProductBlockCompletion B hπ₀ hπ₁ hρ₀ hρ₁).toContinuousLinearMap.ker) :
    kerExternalProductBlockCompletionEquiv A B hπ₀ hπ₁ hρ₀ hρ₁
        ((A.externalProductBlockCompletion B hπ₀ hπ₁ hρ₀ hρ₁).kerRepresentation g w) =
      (A.kerRepresentation.externalTensor B.kerRepresentation).prod
        ((A.adjoint hπ₀ hπ₁).kerRepresentation.externalTensor
          (B.adjoint hρ₀ hρ₁).kerRepresentation) g
        (kerExternalProductBlockCompletionEquiv A B hπ₀ hπ₁ hρ₀ hρ₁ w) :=
  apply_kerRepresentation_of_coe_symm_apply _ _ _ _ _ _
    (coe_kerExternalProductBlockCompletionEquiv_symm_apply A B hπ₀ hπ₁ hρ₀ hρ₁) g w

/-- The kernel of the adjoint of the equivariant external product block, identified with
$`(\ker A^\dagger \otimes \ker B) \times (\ker A \otimes \ker B^\dagger)` by
{name}`ContinuousLinearMap.kerAdjointExternalProductBlockCompletionEquiv`. This identification is
equivariant
({forward}`ContIntertwiningMap.kerAdjointExternalProductBlockCompletionEquiv_kerRepresentation_apply`).
-/
def kerAdjointExternalProductBlockCompletionEquiv :
    ((A.externalProductBlockCompletion B hπ₀ hπ₁ hρ₀ hρ₁).adjoint
        ((hπ₀.externalTensorCompletion hρ₀).withLpProd (hπ₁.externalTensorCompletion hρ₁))
        ((hπ₁.externalTensorCompletion hρ₀).withLpProd
          (hπ₀.externalTensorCompletion hρ₁))).toContinuousLinearMap.ker ≃ₗ[𝕜]
      ((A.adjoint hπ₀ hπ₁).toContinuousLinearMap.ker ⊗[𝕜] B.toContinuousLinearMap.ker) ×
        (A.toContinuousLinearMap.ker ⊗[𝕜] (B.adjoint hρ₀ hρ₁).toContinuousLinearMap.ker) :=
  (LinearEquiv.ofEq _ _ (by
      rw [toContinuousLinearMap_adjoint,
        toContinuousLinearMap_externalProductBlockCompletion])).trans <|
    (ContinuousLinearMap.kerAdjointExternalProductBlockCompletionEquiv A.toContinuousLinearMap
      B.toContinuousLinearMap).trans <|
    (TensorProduct.congr (.ofEq _ _ (by rw [toContinuousLinearMap_adjoint]))
        (LinearEquiv.refl 𝕜 _)).prodCongr
      (TensorProduct.congr (LinearEquiv.refl 𝕜 _)
        (.ofEq _ _ (by rw [toContinuousLinearMap_adjoint])))

/-- The identification of the kernel of the adjoint of the external product block sends a pair of
tensors of kernel vectors to the pair of the corresponding tensors. -/
@[simp]
theorem coe_kerAdjointExternalProductBlockCompletionEquiv_symm_apply
    (p : ((A.adjoint hπ₀ hπ₁).toContinuousLinearMap.ker ⊗[𝕜] B.toContinuousLinearMap.ker) ×
      (A.toContinuousLinearMap.ker ⊗[𝕜] (B.adjoint hρ₀ hρ₁).toContinuousLinearMap.ker)) :
    ((kerAdjointExternalProductBlockCompletionEquiv A B hπ₀ hπ₁ hρ₀ hρ₁).symm p :
        WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁))) =
      WithLp.toLp 2
        (((mapIncl _ _ p.1 : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
          ((mapIncl _ _ p.2 : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁))) := by
  simp only [kerAdjointExternalProductBlockCompletionEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, LinearEquiv.refl_symm,
    TensorProduct.congr_symm, LinearEquiv.ofEq_symm,
    ContinuousLinearMap.coe_kerAdjointExternalProductBlockCompletionEquiv_symm_apply,
    LinearEquiv.coe_ofEq_apply]
  rw [TensorProduct.mapIncl_congr _ _ (fun _ ↦ LinearEquiv.coe_ofEq_apply _ _)
      (fun _ ↦ congrArg _ (LinearEquiv.refl_apply _)),
    TensorProduct.mapIncl_congr _ _ (fun _ ↦ congrArg _ (LinearEquiv.refl_apply _))
      (fun _ ↦ LinearEquiv.coe_ofEq_apply _ _)]

/-- The identification of the kernel of the adjoint of the external product block sends a kernel
vector to the tensor of kernel vectors whose inclusion is its first component. -/
@[simp]
theorem coe_mapIncl_kerAdjointExternalProductBlockCompletionEquiv_apply_fst
    (w : ((A.externalProductBlockCompletion B hπ₀ hπ₁ hρ₀ hρ₁).adjoint
        ((hπ₀.externalTensorCompletion hρ₀).withLpProd (hπ₁.externalTensorCompletion hρ₁))
        ((hπ₁.externalTensorCompletion hρ₀).withLpProd
          (hπ₀.externalTensorCompletion hρ₁))).toContinuousLinearMap.ker) :
    ((mapIncl _ _ (kerAdjointExternalProductBlockCompletionEquiv A B hπ₀ hπ₁ hρ₀ hρ₁ w).1 :
        V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)) =
      (w : WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁))).fst := by
  rw [← toLp_coe_mapIncl_apply _
    (coe_kerAdjointExternalProductBlockCompletionEquiv_symm_apply A B hπ₀ hπ₁ hρ₀ hρ₁) w,
    WithLp.toLp_fst]

/-- The identification of the kernel of the adjoint of the external product block sends a kernel
vector to the tensor of kernel vectors whose inclusion is its second component. -/
@[simp]
theorem coe_mapIncl_kerAdjointExternalProductBlockCompletionEquiv_apply_snd
    (w : ((A.externalProductBlockCompletion B hπ₀ hπ₁ hρ₀ hρ₁).adjoint
        ((hπ₀.externalTensorCompletion hρ₀).withLpProd (hπ₁.externalTensorCompletion hρ₁))
        ((hπ₁.externalTensorCompletion hρ₀).withLpProd
          (hπ₀.externalTensorCompletion hρ₁))).toContinuousLinearMap.ker) :
    ((mapIncl _ _ (kerAdjointExternalProductBlockCompletionEquiv A B hπ₀ hπ₁ hρ₀ hρ₁ w).2 :
        V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)) =
      (w : WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁))).snd := by
  rw [← toLp_coe_mapIncl_apply _
    (coe_kerAdjointExternalProductBlockCompletionEquiv_symm_apply A B hπ₀ hπ₁ hρ₀ hρ₁) w,
    WithLp.toLp_snd]

/-- *The kernel of the adjoint of the external product block, equivariantly*: the identification of
the kernel of $`D^\dagger` with
$`(\ker A^\dagger \otimes \ker B) \times (\ker A \otimes \ker B^\dagger)` intertwines the action of
$`G \times H` on the kernel with the external tensor products of the kernel representations. -/
theorem kerAdjointExternalProductBlockCompletionEquiv_kerRepresentation_apply (g : G × H)
    (w : ((A.externalProductBlockCompletion B hπ₀ hπ₁ hρ₀ hρ₁).adjoint
        ((hπ₀.externalTensorCompletion hρ₀).withLpProd (hπ₁.externalTensorCompletion hρ₁))
        ((hπ₁.externalTensorCompletion hρ₀).withLpProd
          (hπ₀.externalTensorCompletion hρ₁))).toContinuousLinearMap.ker) :
    kerAdjointExternalProductBlockCompletionEquiv A B hπ₀ hπ₁ hρ₀ hρ₁
        (((A.externalProductBlockCompletion B hπ₀ hπ₁ hρ₀ hρ₁).adjoint
          ((hπ₀.externalTensorCompletion hρ₀).withLpProd (hπ₁.externalTensorCompletion hρ₁))
          ((hπ₁.externalTensorCompletion hρ₀).withLpProd
            (hπ₀.externalTensorCompletion hρ₁))).kerRepresentation g w) =
      ((A.adjoint hπ₀ hπ₁).kerRepresentation.externalTensor B.kerRepresentation).prod
        (A.kerRepresentation.externalTensor (B.adjoint hρ₀ hρ₁).kerRepresentation) g
        (kerAdjointExternalProductBlockCompletionEquiv A B hπ₀ hπ₁ hρ₀ hρ₁ w) :=
  apply_kerRepresentation_of_coe_symm_apply _ _ _ _ _ _
    (coe_kerAdjointExternalProductBlockCompletionEquiv_symm_apply A B hπ₀ hπ₁ hρ₀ hρ₁) g w

end Group

section Index

variable {𝕜 G H V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]
  {π₀ : ContRepresentation 𝕜 G V₀} {π₁ : ContRepresentation 𝕜 G V₁}
  {ρ₀ : ContRepresentation 𝕜 H W₀} {ρ₁ : ContRepresentation 𝕜 H W₁}

omit [TopologicalSpace G] [TopologicalSpace H] in
/-- *The equivariant external product block of Fredholm maps is Fredholm.* This is
{name}`ContinuousLinearMap.IsFredholm.externalProductBlockCompletion` for the underlying operator of
{name}`ContIntertwiningMap.externalProductBlockCompletion`. -/
theorem isFredholm_externalProductBlockCompletion {A : π₀ →ⁱL π₁} {B : ρ₀ →ⁱL ρ₁}
    (hA : A.toContinuousLinearMap.IsFredholm) (hB : B.toContinuousLinearMap.IsFredholm)
    (hπ₀ : π₀.IsUnitary) (hπ₁ : π₁.IsUnitary) (hρ₀ : ρ₀.IsUnitary) (hρ₁ : ρ₁.IsUnitary) :
    (A.externalProductBlockCompletion B hπ₀ hπ₁ hρ₀ hρ₁).toContinuousLinearMap.IsFredholm := by
  rw [toContinuousLinearMap_externalProductBlockCompletion]
  exact hA.externalProductBlockCompletion hB

/-- *The equivariant index is multiplicative.* Let {lean}`A : π₀ →ⁱL π₁` and {lean}`B : ρ₀ →ⁱL ρ₁`
be Fredholm intertwining maps between strongly continuous unitary representations of groups
{lean}`G` and {lean}`H` on Hilbert spaces. The equivariant index of their external product block
$`D = \begin{pmatrix} A \otimes 1 & -(1 \otimes B^\dagger) \\ 1 \otimes B & A^\dagger \otimes 1 \end{pmatrix}`,
an intertwining map of representations of $`G \times H`, is the external product
$`\operatorname{ind}_G A \boxtimes \operatorname{ind}_H B` of their equivariant indices. This
refines {name}`ContinuousLinearMap.index_externalProductBlockCompletion`. -/
theorem equivariantIndex_externalProductBlockCompletion (A : π₀ →ⁱL π₁) (B : ρ₀ →ⁱL ρ₁)
    (hA : A.toContinuousLinearMap.IsFredholm) (hB : B.toContinuousLinearMap.IsFredholm)
    (hπ₀ : π₀.IsUnitary) (hπ₁ : π₁.IsUnitary) (hρ₀ : ρ₀.IsUnitary) (hρ₁ : ρ₁.IsUnitary)
    (hπ₀c : ∀ v, Continuous fun g ↦ π₀ g v) (hπ₁c : ∀ v, Continuous fun g ↦ π₁ g v)
    (hρ₀c : ∀ w, Continuous fun h ↦ ρ₀ h w) (hρ₁c : ∀ w, Continuous fun h ↦ ρ₁ h w) :
    (A.externalProductBlockCompletion B hπ₀ hπ₁ hρ₀ hρ₁).equivariantIndex
        (isFredholm_externalProductBlockCompletion hA hB hπ₀ hπ₁ hρ₀ hρ₁)
        (continuous_withLpProd_apply
          (continuous_externalTensorCompletion_apply hπ₀c hρ₀c hπ₀.exists_norm_le
            hρ₀.exists_norm_le)
          (continuous_externalTensorCompletion_apply hπ₁c hρ₁c hπ₁.exists_norm_le
            hρ₁.exists_norm_le))
        (continuous_withLpProd_apply
          (continuous_externalTensorCompletion_apply hπ₁c hρ₀c hπ₁.exists_norm_le
            hρ₀.exists_norm_le)
          (continuous_externalTensorCompletion_apply hπ₀c hρ₁c hπ₀.exists_norm_le
            hρ₁.exists_norm_le)) =
      contRepRingExternalTensor 𝕜 G H (A.equivariantIndex hA hπ₀c hπ₁c)
        (B.equivariantIndex hB hρ₀c hρ₁c) := by
  have := hA.finite_ker
  have := hB.finite_ker
  have := hA.adjoint.finite_ker
  have := hB.adjoint.finite_ker
  have : FiniteDimensional 𝕜 (A.adjoint hπ₀ hπ₁).toContinuousLinearMap.ker := by
    rw [toContinuousLinearMap_adjoint]
    exact hA.adjoint.finite_ker
  have : FiniteDimensional 𝕜 (B.adjoint hρ₀ hρ₁).toContinuousLinearMap.ker := by
    rw [toContinuousLinearMap_adjoint]
    exact hB.adjoint.finite_ker
  have := (kerExternalProductBlockCompletionEquiv A B hπ₀ hπ₁ hρ₀ hρ₁).symm.finiteDimensional
  have := (kerAdjointExternalProductBlockCompletionEquiv A B hπ₀ hπ₁ hρ₀ hρ₁).symm.finiteDimensional
  have hkA := A.continuous_kerRepresentation hπ₀c
  have hkB := B.continuous_kerRepresentation hρ₀c
  have hkA' := (A.adjoint hπ₀ hπ₁).continuous_kerRepresentation hπ₁c
  have hkB' := (B.adjoint hρ₀ hρ₁).continuous_kerRepresentation hρ₁c
  rw [equivariantIndex_eq_sub_ker_adjoint _ _ _ _
      ((hπ₀.externalTensorCompletion hρ₀).withLpProd (hπ₁.externalTensorCompletion hρ₁))
      ((hπ₁.externalTensorCompletion hρ₀).withLpProd (hπ₀.externalTensorCompletion hρ₁)),
    A.equivariantIndex_eq_sub_ker_adjoint hA hπ₀c hπ₁c hπ₀ hπ₁,
    B.equivariantIndex_eq_sub_ker_adjoint hB hρ₀c hρ₁c hρ₀ hρ₁]
  simp only [map_sub, AddMonoidHom.sub_apply]
  rw [contRepRingExternalTensor_of_ofContRepresentation _ _ hkA hkB,
    contRepRingExternalTensor_of_ofContRepresentation _ _ hkA hkB',
    contRepRingExternalTensor_of_ofContRepresentation _ _ hkA' hkB,
    contRepRingExternalTensor_of_ofContRepresentation _ _ hkA' hkB',
    SplitK0.of_congr (ContFDRep.ofContRepresentationIso _
      (kerExternalProductBlockCompletionEquiv_kerRepresentation_apply A B hπ₀ hπ₁ hρ₀ hρ₁) _
      (continuous_prod _ _ (continuous_externalTensor _ _ hkA hkB)
        (continuous_externalTensor _ _ hkA' hkB'))),
    SplitK0.of_congr (ContFDRep.ofContRepresentationIso _
      (kerAdjointExternalProductBlockCompletionEquiv_kerRepresentation_apply A B hπ₀ hπ₁ hρ₀ hρ₁) _
      (continuous_prod _ _ (continuous_externalTensor _ _ hkA' hkB)
        (continuous_externalTensor _ _ hkA hkB'))),
    contRepRing_of_prod, contRepRing_of_prod]
  abel

end Index

end ContIntertwiningMap
