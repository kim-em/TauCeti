/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.IsometricAction
public import TauCeti.MeasureTheory.Function.LpSection.Action
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.ExternalProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^2` sections of an external tensor product as a representation of $`G \times H`

Let a group $`G` act on $`(M, \mu)` preserving $`\mu`, and isometrically on a Hermitian vector
bundle $`V \to M` ({name}`TauCeti.IsometricBundleAction`); let $`H` act likewise on $`(N, \nu)` and
$`W \to N`. Then $`G \times H` acts on $`M \times N`, preserving $`\mu \otimes \nu`, and on
$`V \boxtimes W` ({name}`TauCeti.IsometricBundleAction.externalTensor`), hence on
$`L^2(V \boxtimes W, \mu \otimes \nu)`. This file shows that the unitary

$`L^2(V, \mu) \mathbin{\hat{\otimes}} L^2(W, \nu) \simeq_{\ell i} L^2(V \boxtimes W, \mu \otimes \nu)`

of {name}`TauCeti.LpSection.completedTensorProdEquiv` intertwines this representation with the
external tensor product $`\pi \mathbin{\hat{\boxtimes}} \rho` of the $`L^2`-section representations
of $`G` and $`H` ({forward}`TauCeti.IsometricBundleAction.lpSectionExternalTensorEquiv`).
Consequently the representation of $`G \times H` on $`L^2(V \boxtimes W, \mu \otimes \nu)` is
strongly continuous when those of $`G` and $`H` are
({forward}`TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply`).

Through these equivalences, the external product block of equivariant operators
$`A : L^2(V_0) \to L^2(V_1)` and $`B : L^2(W_0) \to L^2(W_1)` becomes an operator between the $`L^2`
sections of external tensor products,

$`D = \begin{pmatrix} A \otimes 1 & -(1 \otimes B^\dagger) \\ 1 \otimes B & A^\dagger \otimes 1 \end{pmatrix} :`
$`L^2(V_0 \boxtimes W_0) \oplus L^2(V_1 \boxtimes W_1) \to L^2(V_1 \boxtimes W_0) \oplus L^2(V_0 \boxtimes W_1)`

({forward}`ContIntertwiningMap.lpSectionExternalProductBlock`), acting on pointwise tensors of
sections as the block matrix
({forward}`ContIntertwiningMap.lpSectionExternalProductBlock_apply_prodTmul`). When $`A` and $`B`
are Fredholm, so is $`D`, and its equivariant index is the external product of theirs
({forward}`ContIntertwiningMap.equivariantIndex_lpSectionExternalProductBlock`):

$`\operatorname{ind}_{G \times H} D = \operatorname{ind}_G A \boxtimes \operatorname{ind}_H B`.

This is the multiplicativity of the equivariant index for the product of a $`G`-equivariant
operator on a bundle over $`M` and an $`H`-equivariant one on a bundle over $`N`, acting on sections
of external tensor products over $`M \times N`.

## Main definitions

* {forward}`TauCeti.IsometricBundleAction.lpSectionExternalTensorEquiv`: the equivalence of
  representations $`\pi \mathbin{\hat{\boxtimes}} \rho \simeq L^2(V \boxtimes W, \mu \otimes \nu)`.
* {forward}`ContIntertwiningMap.lpSectionExternalProductBlock`: the external product block on $`L^2`
  sections of external tensor products.

## Main results

* {forward}`TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply`:
  strong continuity of the representation of $`G \times H`.
* {forward}`ContIntertwiningMap.equivariantIndex_lpSectionExternalProductBlock`: the equivariant
  index of the external product block is the external product of the equivariant indices.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §9 (the product of a $`G`-equivariant and an $`H`-equivariant elliptic operator, acting
  on sections of external tensor products, and the multiplicativity of its index in
  $`R(G \times H)`).
-/

public section

noncomputable section

open Bundle MeasureTheory UniformSpace
open scoped TensorProduct TauCeti.IndependentProd ContRepresentation

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]
  {M N : Type*} [MeasurableSpace M] [MeasurableSpace N] {μ : Measure M} {ν : Measure N}
  [SigmaFinite μ] [SigmaFinite ν]
  {G H : Type*} [Group G] [Group H] [MulAction G M] [MulAction H N]
  [TopologicalSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
  [TopologicalSpace N] [OpensMeasurableSpace N] [SecondCountableTopology N]
  (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ) (hν : ∀ h : H, MeasurePreserving (h • ·) ν ν)

namespace IsometricBundleAction

section Equiv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
  [∀ x, FiniteDimensional 𝕜 (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle 𝕜 F V] [ContinuousFiberNorm F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace 𝕜 (W y)]
  [∀ y, FiniteDimensional 𝕜 (W y)] [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W]
  [VectorBundle 𝕜 F' W] [ContinuousFiberNorm F' W]
  (Φ : IsometricBundleAction 𝕜 F V G) (Ψ : IsometricBundleAction 𝕜 F' W H)

/-- The pair $`(g, h)` moves the pointwise tensor $`s \otimes t` of $`L^2` sections to the pointwise
tensor of the moved sections. -/
@[simp]
theorem lpSectionRepresentation_externalTensor_prodTmul (g : G × H)
    (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 F' W 2 ν) :
    (Φ.externalTensor Ψ).lpSectionRepresentation (IndependentProd.measurePreserving_smul hμ hν) 2
        g (LpSection.prodTmul s t) =
      LpSection.prodTmul (Φ.lpSectionRepresentation hμ 2 g.1 s)
        (Ψ.lpSectionRepresentation hν 2 g.2 t) := by
  refine LpSection.ext _ _ ?_
  filter_upwards [(Φ.externalTensor Ψ).coeFn_lpSectionRepresentation
      (IndependentProd.measurePreserving_smul hμ hν) g (LpSection.prodTmul s t),
    (IndependentProd.measurePreserving_smul hμ hν g⁻¹).quasiMeasurePreserving.ae
      (LpSection.coeFn_prodTmul s t),
    LpSection.coeFn_prodTmul (Φ.lpSectionRepresentation hμ 2 g.1 s)
      (Ψ.lpSectionRepresentation hν 2 g.2 t),
    Measure.quasiMeasurePreserving_fst.ae (Φ.coeFn_lpSectionRepresentation hμ g.1 s),
    Measure.quasiMeasurePreserving_snd.ae (Ψ.coeFn_lpSectionRepresentation hν g.2 t)]
    with p h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅]
  exact externalTensor_apply_tmul Φ Ψ g p _ _

/-- *$`L^2` of an external tensor product as a representation of $`G \times H`.* The unitary
$`L^2(V, \mu) \mathbin{\hat{\otimes}} L^2(W, \nu) \simeq L^2(V \boxtimes W, \mu \otimes \nu)` of
{name}`TauCeti.LpSection.completedTensorProdEquiv` intertwines the external tensor product
$`\pi \mathbin{\hat{\boxtimes}} \rho` of the $`L^2`-section representations of {lean}`G` and
{lean}`H` with the $`L^2`-section representation of $`G \times H` acting on $`V \boxtimes W`. -/
def lpSectionExternalTensorEquiv :
    ((Φ.lpSectionRepresentation hμ 2).externalTensorCompletion
        (Ψ.lpSectionRepresentation hν 2)).Equiv
      ((Φ.externalTensor Ψ).lpSectionRepresentation
        (IndependentProd.measurePreserving_smul hμ hν) 2) :=
  .mk LpSection.completedTensorProdEquiv.toContinuousLinearEquiv fun g ↦ by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    induction u using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [ContinuousLinearMap.comp_apply] at hx hy ⊢
        rw [Completion.coe_add, map_add, map_add, hx, hy, map_add, map_add]
      | tmul s t =>
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContRepresentation.externalTensorCompletion_apply_coe_tmul,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          LpSection.completedTensorProdEquiv_coe_tmul]
        exact (lpSectionRepresentation_externalTensor_prodTmul hμ hν Φ Ψ g s t).symm

/-- The equivalence $`\pi \mathbin{\hat{\boxtimes}} \rho \simeq L^2(V \boxtimes W, \mu \otimes \nu)`
is {name}`TauCeti.LpSection.completedTensorProdEquiv`. -/
@[simp]
theorem lpSectionExternalTensorEquiv_apply
    (u : Completion (LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 F' W 2 ν)) :
    lpSectionExternalTensorEquiv hμ hν Φ Ψ u = LpSection.completedTensorProdEquiv u :=
  (rfl)

/-- The inverse of the equivalence
$`\pi \mathbin{\hat{\boxtimes}} \rho \simeq L^2(V \boxtimes W, \mu \otimes \nu)` is the inverse of
{name}`TauCeti.LpSection.completedTensorProdEquiv`. -/
@[simp]
theorem lpSectionExternalTensorEquiv_symm_apply
    (f : LpSection 𝕜 (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W) 2 (μ.prod ν)) :
    (lpSectionExternalTensorEquiv hμ hν Φ Ψ).symm f = LpSection.completedTensorProdEquiv.symm f :=
  (rfl)

/-- *Strong continuity of the product representation.* If the $`L^2`-section representations of
{lean}`G` and {lean}`H` are strongly continuous, so is the $`L^2`-section representation of
$`G \times H` acting on $`V \boxtimes W`. -/
theorem continuous_lpSectionRepresentation_externalTensor_apply [TopologicalSpace G]
    [TopologicalSpace H] (hΦ : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμ 2 g f)
    (hΨ : ∀ f, Continuous fun h ↦ Ψ.lpSectionRepresentation hν 2 h f)
    (f : LpSection 𝕜 (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W) 2 (μ.prod ν)) :
    Continuous fun g ↦ (Φ.externalTensor Ψ).lpSectionRepresentation
      (IndependentProd.measurePreserving_smul hμ hν) 2 g f := by
  set e := lpSectionExternalTensorEquiv hμ hν Φ Ψ
  -- Transport the strong continuity of `π ⊠̂ ρ` along the equivalence.
  have h := (e.toContinuousLinearEquiv.continuous).comp
    (ContRepresentation.continuous_externalTensorCompletion_apply hΦ hΨ
      (Φ.isUnitary_lpSectionRepresentation hμ).exists_norm_le
      (Ψ.isUnitary_lpSectionRepresentation hν).exists_norm_le (e.symm f))
  exact h.congr fun g ↦ (e.toContIntertwiningMap.isIntertwining g (e.symm f)).trans
    (congrArg _ (e.apply_symm_apply f))

end Equiv

end IsometricBundleAction

end TauCeti

namespace ContIntertwiningMap

open TauCeti TauCeti.IsometricBundleAction ContRepresentation

variable {𝕜 : Type*} [RCLike 𝕜]
  {M N : Type*} [MeasurableSpace M] [MeasurableSpace N] {μ : Measure M} {ν : Measure N}
  [SigmaFinite μ] [SigmaFinite ν] {G H : Type*} [Group G] [Group H] [MulAction G M] [MulAction H N]
  [TopologicalSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
  [TopologicalSpace N] [OpensMeasurableSpace N] [SecondCountableTopology N]
  (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ) (hν : ∀ h : H, MeasurePreserving (h • ·) ν ν)
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {V₀ : M → Type*} [∀ x, NormedAddCommGroup (V₀ x)] [∀ x, InnerProductSpace 𝕜 (V₀ x)]
  [∀ x, FiniteDimensional 𝕜 (V₀ x)] [TopologicalSpace (TotalSpace F₀ V₀)] [FiberBundle F₀ V₀]
  [VectorBundle 𝕜 F₀ V₀] [ContinuousFiberNorm F₀ V₀]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {V₁ : M → Type*} [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, InnerProductSpace 𝕜 (V₁ x)]
  [∀ x, FiniteDimensional 𝕜 (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁]
  [VectorBundle 𝕜 F₁ V₁] [ContinuousFiberNorm F₁ V₁]
  {F₀' : Type*} [NormedAddCommGroup F₀'] [NormedSpace 𝕜 F₀'] [FiniteDimensional 𝕜 F₀']
  {W₀ : N → Type*} [∀ y, NormedAddCommGroup (W₀ y)] [∀ y, InnerProductSpace 𝕜 (W₀ y)]
  [∀ y, FiniteDimensional 𝕜 (W₀ y)] [TopologicalSpace (TotalSpace F₀' W₀)] [FiberBundle F₀' W₀]
  [VectorBundle 𝕜 F₀' W₀] [ContinuousFiberNorm F₀' W₀]
  {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁'] [FiniteDimensional 𝕜 F₁']
  {W₁ : N → Type*} [∀ y, NormedAddCommGroup (W₁ y)] [∀ y, InnerProductSpace 𝕜 (W₁ y)]
  [∀ y, FiniteDimensional 𝕜 (W₁ y)] [TopologicalSpace (TotalSpace F₁' W₁)] [FiberBundle F₁' W₁]
  [VectorBundle 𝕜 F₁' W₁] [ContinuousFiberNorm F₁' W₁]
  {Φ₀ : IsometricBundleAction 𝕜 F₀ V₀ G} {Φ₁ : IsometricBundleAction 𝕜 F₁ V₁ G}
  {Ψ₀ : IsometricBundleAction 𝕜 F₀' W₀ H} {Ψ₁ : IsometricBundleAction 𝕜 F₁' W₁ H}

/-- *The external product block on $`L^2` sections of external tensor products.* For equivariant
operators $`A : L^2(V_0, \mu) \to L^2(V_1, \mu)` and $`B : L^2(W_0, \nu) \to L^2(W_1, \nu)`, the
operator

$`D = \begin{pmatrix} A \otimes 1 & -(1 \otimes B^\dagger) \\ 1 \otimes B & A^\dagger \otimes 1 \end{pmatrix} :`
$`L^2(V_0 \boxtimes W_0) \oplus L^2(V_1 \boxtimes W_1) \to L^2(V_1 \boxtimes W_0) \oplus L^2(V_0 \boxtimes W_1)`

on the $`L^2` sections over $`M \times N` for $`\mu \otimes \nu`, intertwining the representations
of $`G \times H`. It is {name}`ContIntertwiningMap.externalProductBlockCompletion` read through the
identifications
$`L^2(V, \mu) \mathbin{\hat{\otimes}} L^2(W, \nu) \simeq L^2(V \boxtimes W, \mu \otimes \nu)`; on
pointwise tensors of sections it acts as the block matrix
({forward}`ContIntertwiningMap.lpSectionExternalProductBlock_apply_prodTmul`).
-/
def lpSectionExternalProductBlock
    (A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2)
    (B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2) :
    ((Φ₀.externalTensor Ψ₀).lpSectionRepresentation
        (IndependentProd.measurePreserving_smul hμ hν) 2).withLpProd 2
        ((Φ₁.externalTensor Ψ₁).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2) →ⁱL
      ((Φ₁.externalTensor Ψ₀).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2).withLpProd 2
        ((Φ₀.externalTensor Ψ₁).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2) :=
  ((lpSectionExternalTensorEquiv hμ hν Φ₁ Ψ₀).withLpProd 2
      (lpSectionExternalTensorEquiv hμ hν Φ₀ Ψ₁)).toContIntertwiningMap.comp
    ((A.externalProductBlockCompletion B (Φ₀.isUnitary_lpSectionRepresentation hμ)
        (Φ₁.isUnitary_lpSectionRepresentation hμ) (Ψ₀.isUnitary_lpSectionRepresentation hν)
        (Ψ₁.isUnitary_lpSectionRepresentation hν)).comp
      ((lpSectionExternalTensorEquiv hμ hν Φ₀ Ψ₀).withLpProd 2
        (lpSectionExternalTensorEquiv hμ hν Φ₁ Ψ₁)).symm.toContIntertwiningMap)

/-- The external product block on $`L^2` sections is
{name}`ContIntertwiningMap.externalProductBlockCompletion` composed on both sides with the
equivalences
$`L^2(V, \mu) \mathbin{\hat{\otimes}} L^2(W, \nu) \simeq L^2(V \boxtimes W, \mu \otimes \nu)`. -/
theorem lpSectionExternalProductBlock_def
    (A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2)
    (B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2) :
    A.lpSectionExternalProductBlock hμ hν B =
      ((lpSectionExternalTensorEquiv hμ hν Φ₁ Ψ₀).withLpProd 2
          (lpSectionExternalTensorEquiv hμ hν Φ₀ Ψ₁)).toContIntertwiningMap.comp
        ((A.externalProductBlockCompletion B (Φ₀.isUnitary_lpSectionRepresentation hμ)
            (Φ₁.isUnitary_lpSectionRepresentation hμ) (Ψ₀.isUnitary_lpSectionRepresentation hν)
            (Ψ₁.isUnitary_lpSectionRepresentation hν)).comp
          ((lpSectionExternalTensorEquiv hμ hν Φ₀ Ψ₀).withLpProd 2
            (lpSectionExternalTensorEquiv hμ hν Φ₁ Ψ₁)).symm.toContIntertwiningMap) :=
  (rfl)

/-- *The block matrix on pointwise tensors.* The external product block sends the pair of pointwise
tensors $`(s_0 \otimes t_0, s_1 \otimes t_1)` to
$`(A(s_0) \otimes t_0 - s_1 \otimes B^\dagger(t_1), s_0 \otimes B(t_0) + A^\dagger(s_1) \otimes t_1)`.
-/
@[simp]
theorem lpSectionExternalProductBlock_apply_prodTmul
    (A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2)
    (B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2)
    (s₀ : LpSection 𝕜 F₀ V₀ 2 μ) (t₀ : LpSection 𝕜 F₀' W₀ 2 ν) (s₁ : LpSection 𝕜 F₁ V₁ 2 μ)
    (t₁ : LpSection 𝕜 F₁' W₁ 2 ν) :
    A.lpSectionExternalProductBlock hμ hν B
        (WithLp.toLp 2 (LpSection.prodTmul s₀ t₀, LpSection.prodTmul s₁ t₁)) =
      WithLp.toLp 2
        (LpSection.prodTmul (A s₀) t₀ -
            LpSection.prodTmul s₁ (ContinuousLinearMap.adjoint B.toContinuousLinearMap t₁),
          LpSection.prodTmul s₀ (B t₀) +
            LpSection.prodTmul (ContinuousLinearMap.adjoint A.toContinuousLinearMap s₁) t₁) := by
  simp [lpSectionExternalProductBlock_def,
    ContinuousLinearMap.externalProductBlockCompletion_apply]

/-- *The external product block of Fredholm operators is Fredholm.* -/
theorem isFredholm_lpSectionExternalProductBlock
    {A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2}
    {B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2}
    (hA : A.toContinuousLinearMap.IsFredholm) (hB : B.toContinuousLinearMap.IsFredholm) :
    (A.lpSectionExternalProductBlock hμ hν B).toContinuousLinearMap.IsFredholm :=
  ((isFredholm_externalProductBlockCompletion hA hB (Φ₀.isUnitary_lpSectionRepresentation hμ)
      (Φ₁.isUnitary_lpSectionRepresentation hμ) (Ψ₀.isUnitary_lpSectionRepresentation hν)
      (Ψ₁.isUnitary_lpSectionRepresentation hν)).comp_equiv
      ((lpSectionExternalTensorEquiv hμ hν Φ₀ Ψ₀).withLpProd 2
        (lpSectionExternalTensorEquiv hμ hν Φ₁ Ψ₁)).symm.toContinuousLinearEquiv).equiv_comp
    ((lpSectionExternalTensorEquiv hμ hν Φ₁ Ψ₀).withLpProd 2
      (lpSectionExternalTensorEquiv hμ hν Φ₀ Ψ₁)).toContinuousLinearEquiv

/-- *The equivariant index on $`L^2` sections of external tensor products is multiplicative.* Let
{lean}`G` act on $`(M, \mu)` and isometrically on Hermitian bundles {lean}`V₀`, {lean}`V₁`, and
{lean}`H` act on $`(N, \nu)` and isometrically on Hermitian bundles {lean}`W₀`, {lean}`W₁`, with
strongly continuous $`L^2`-section representations. For equivariant Fredholm operators
$`A : L^2(V_0) \to L^2(V_1)` and $`B : L^2(W_0) \to L^2(W_1)`, the external product block
$`D : L^2(V_0 \boxtimes W_0) \oplus L^2(V_1 \boxtimes W_1) \to L^2(V_1 \boxtimes W_0) \oplus L^2(V_0 \boxtimes W_1)`
has the equivariant index

$`\operatorname{ind}_{G \times H} D = \operatorname{ind}_G A \boxtimes \operatorname{ind}_H B`

in the representation ring of continuous finite-dimensional representations of $`G \times H`. -/
theorem equivariantIndex_lpSectionExternalProductBlock [TopologicalSpace G] [TopologicalSpace H]
    {A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2}
    {B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2}
    (hA : A.toContinuousLinearMap.IsFredholm) (hB : B.toContinuousLinearMap.IsFredholm)
    (hΦ₀ : ∀ f, Continuous fun g ↦ Φ₀.lpSectionRepresentation hμ 2 g f)
    (hΦ₁ : ∀ f, Continuous fun g ↦ Φ₁.lpSectionRepresentation hμ 2 g f)
    (hΨ₀ : ∀ f, Continuous fun h ↦ Ψ₀.lpSectionRepresentation hν 2 h f)
    (hΨ₁ : ∀ f, Continuous fun h ↦ Ψ₁.lpSectionRepresentation hν 2 h f) :
    (A.lpSectionExternalProductBlock hμ hν B).equivariantIndex
        (isFredholm_lpSectionExternalProductBlock hμ hν hA hB)
        (continuous_withLpProd_apply
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₀ Ψ₀ hΦ₀ hΨ₀)
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₁ Ψ₁ hΦ₁ hΨ₁))
        (continuous_withLpProd_apply
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₁ Ψ₀ hΦ₁ hΨ₀)
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₀ Ψ₁ hΦ₀ hΨ₁)) =
      contRepRingExternalTensor 𝕜 G H (A.equivariantIndex hA hΦ₀ hΦ₁)
        (B.equivariantIndex hB hΨ₀ hΨ₁) := by
  have hu₀ := Φ₀.isUnitary_lpSectionRepresentation hμ
  have hu₁ := Φ₁.isUnitary_lpSectionRepresentation hμ
  have hu₀' := Ψ₀.isUnitary_lpSectionRepresentation hν
  have hu₁' := Ψ₁.isUnitary_lpSectionRepresentation hν
  have hD := isFredholm_externalProductBlockCompletion hA hB hu₀ hu₁ hu₀' hu₁'
  have hc₀ := continuous_withLpProd_apply (p := 2)
    (continuous_externalTensorCompletion_apply hΦ₀ hΨ₀ hu₀.exists_norm_le hu₀'.exists_norm_le)
    (continuous_externalTensorCompletion_apply hΦ₁ hΨ₁ hu₁.exists_norm_le hu₁'.exists_norm_le)
  have hc₁ := continuous_withLpProd_apply (p := 2)
    (continuous_externalTensorCompletion_apply hΦ₁ hΨ₀ hu₁.exists_norm_le hu₀'.exists_norm_le)
    (continuous_externalTensorCompletion_apply hΦ₀ hΨ₁ hu₀.exists_norm_le hu₁'.exists_norm_le)
  -- Composing with the equivalences of representations on both sides does not change the index.
  rw [ContIntertwiningMap.equivariantIndex_congr (lpSectionExternalProductBlock_def hμ hν A B) _
      ((hD.comp_equiv _).equiv_comp _),
    ContIntertwiningMap.equivariantIndex_equiv_comp _ _ (hD.comp_equiv _) _ hc₁,
    ContIntertwiningMap.equivariantIndex_comp_equiv _ _ hD _ hc₀ hc₁]
  exact A.equivariantIndex_externalProductBlockCompletion B hA hB hu₀ hu₁ hu₀' hu₁' hΦ₀ hΦ₁ hΨ₀ hΨ₁

end ContIntertwiningMap
