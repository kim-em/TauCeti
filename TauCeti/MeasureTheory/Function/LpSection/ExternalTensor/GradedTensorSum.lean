/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.ExternalProductBlock
public import TauCeti.LinearAlgebra.LinearPMap.ArrowCongr
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ArrowCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# The graded tensor sum on $`L^2` sections of external tensor products

Let $`V_0, V_1 \to M` and $`W_0, W_1 \to N` be finite-rank Hermitian vector bundles over
second-countable bases with σ-finite measures $`\mu` and $`\nu`. Atiyah and Singer form the product
of two operators $`T : L^2(V_0) \to L^2(V_1)` and $`S : L^2(W_0) \to L^2(W_1)` as the graded tensor
sum $`D = D_T \otimes 1 + \Gamma \otimes D_S` of their Hermitian dilations on the completed Hilbert
tensor product $`(L^2(V_0) \oplus L^2(V_1)) \mathbin{\hat\otimes} (L^2(W_0) \oplus L^2(W_1))`
({name}`HilbertBasis.gradedTensorSum`). Its natural home is the space of $`L^2` sections of the four
external tensor products over $`M \times N`: the even sections
$`L^2(V_0 \boxtimes W_0) \oplus L^2(V_1 \boxtimes W_1)` and the odd sections
$`L^2(V_1 \boxtimes W_0) \oplus L^2(V_0 \boxtimes W_1)` for the total grading.

This file transports the even-to-odd block of $`D` there. Splitting
$`(L^2(V_0) \oplus L^2(V_1)) \mathbin{\hat\otimes} (L^2(W_0) \oplus L^2(W_1))` into its even and odd
parts for the total grading $`\Gamma \otimes \Gamma` carries $`D` to the Hermitian dilation
$`\begin{pmatrix} 0 & K^\dagger \\ K & 0 \end{pmatrix}` of the external product block
$`K : (L^2(V_0) \mathbin{\hat\otimes} L^2(W_0)) \oplus (L^2(V_1) \mathbin{\hat\otimes} L^2(W_1)) \to (L^2(V_1) \mathbin{\hat\otimes} L^2(W_0)) \oplus (L^2(V_0) \mathbin{\hat\otimes} L^2(W_1))`
({name}`HilbertBasis.externalProductBlock`). Reading each of the four completed tensor products as
the $`L^2` sections of an external tensor product, through the unitary
$`L^2(V) \mathbin{\hat\otimes} L^2(W) \simeq L^2(V \boxtimes W)`
({name}`TauCeti.LpSection.completedTensorProdEquiv`), gives the operator

$`K : L^2(V_0 \boxtimes W_0) \oplus L^2(V_1 \boxtimes W_1) \to L^2(V_1 \boxtimes W_0) \oplus L^2(V_0 \boxtimes W_1)`

({forward}`HilbertBasis.lpSectionExternalProductBlock`, a transport {name}`LinearPMap.arrowCongr`).
On pointwise tensors it is the external product block
$`\begin{pmatrix} T \otimes 1 & -(1 \otimes S^\dagger) \\ 1 \otimes S & T^\dagger \otimes 1 \end{pmatrix}`
of Atiyah and Singer, and the kernels of $`K` and of its adjoint $`K^\dagger` have the dimensions of
the even and the odd part of the kernel of $`D`. When $`T` and $`S` are elliptic operators on closed
manifolds, this is the operator $`D^+` whose index is the product of the indices
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum")}`TauCeti.IsSectionClassicalElliptic.finrank_ker_lpSectionExternalProductBlock_sub`).

## Main declarations

* {forward}`HilbertBasis.lpSectionExternalProductBlock`: the external product block on $`L^2`
  sections.
* {forward}`HilbertBasis.lpSectionExternalProductBlock_eq_arrowCongr` and
  {forward}`HilbertBasis.mem_lpSectionExternalProductBlock_domain_iff`: it is a transport, and its
  domain.
* {forward}`HilbertBasis.mem_graph_lpSectionExternalProductBlock_iff`: its graph is that of the
  abstract external product block, read through the four unitaries.
* {forward}`HilbertBasis.dense_lpSectionExternalProductBlock_domain`: it is densely defined.
* {forward}`HilbertBasis.adjoint_lpSectionExternalProductBlock` and
  {forward}`HilbertBasis.mem_graph_adjoint_lpSectionExternalProductBlock_iff`: its adjoint is that
  of the abstract external product block, read through the same unitaries.
* {forward}`HilbertBasis.prodTmul_mem_graph_lpSectionExternalProductBlock`: its action on pointwise
  tensors.
* {forward}`HilbertBasis.finrank_ker_lpSectionExternalProductBlock` and
  {forward}`HilbertBasis.finrank_ker_adjoint_lpSectionExternalProductBlock`: the dimensions of
  $`\ker K` and $`\ker K^\dagger` are those of the even and the odd part of $`\ker D`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the product of two elliptic operators acting on the sections of the external
  tensor products).
-/

public section

noncomputable section

open Bundle MeasureTheory UniformSpace TensorProduct LinearPMap
open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]
  {M N : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  [SecondCountableTopology M] [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
  [SecondCountableTopology N]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {V₀ : M → Type*} [∀ x, NormedAddCommGroup (V₀ x)] [∀ x, InnerProductSpace 𝕜 (V₀ x)]
  [∀ x, FiniteDimensional 𝕜 (V₀ x)] [TopologicalSpace (TotalSpace F₀ V₀)] [FiberBundle F₀ V₀]
  [VectorBundle 𝕜 F₀ V₀] [TauCeti.ContinuousFiberNorm F₀ V₀]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {V₁ : M → Type*} [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, InnerProductSpace 𝕜 (V₁ x)]
  [∀ x, FiniteDimensional 𝕜 (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁]
  [VectorBundle 𝕜 F₁ V₁] [TauCeti.ContinuousFiberNorm F₁ V₁]
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace 𝕜 G₀] [FiniteDimensional 𝕜 G₀]
  {W₀ : N → Type*} [∀ y, NormedAddCommGroup (W₀ y)] [∀ y, InnerProductSpace 𝕜 (W₀ y)]
  [∀ y, FiniteDimensional 𝕜 (W₀ y)] [TopologicalSpace (TotalSpace G₀ W₀)] [FiberBundle G₀ W₀]
  [VectorBundle 𝕜 G₀ W₀] [TauCeti.ContinuousFiberNorm G₀ W₀]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [FiniteDimensional 𝕜 G₁]
  {W₁ : N → Type*} [∀ y, NormedAddCommGroup (W₁ y)] [∀ y, InnerProductSpace 𝕜 (W₁ y)]
  [∀ y, FiniteDimensional 𝕜 (W₁ y)] [TopologicalSpace (TotalSpace G₁ W₁)] [FiberBundle G₁ W₁]
  [VectorBundle 𝕜 G₁ W₁] [TauCeti.ContinuousFiberNorm G₁ W₁]
  {μ : Measure M} {ν : Measure N} [SigmaFinite μ] [SigmaFinite ν]

namespace HilbertBasis

open TauCeti TauCeti.LpSection

variable {ι κ : Type*}

/-- *The external product block on $`L^2` sections of external tensor products.* For Hilbert bases
{lean}`b` of $`L^2(V_0) \oplus L^2(V_1)` and {lean}`c` of $`L^2(W_0) \oplus L^2(W_1)` and real
eigenvalue families {lean}`lam : ι → ℝ` and $`mu : \kappa \to \mathbb{R}`, the external product
block $`K` of the graded tensor sum $`D` = {name}`HilbertBasis.gradedTensorSum` of {lean}`b`,
{lean}`c`, {lean}`lam` and {lean}`mu` with the grading $`1 \oplus -1`
({name}`HilbertBasis.externalProductBlock`), read on the $`L^2` sections of the external tensor
products through {name}`TauCeti.LpSection.completedTensorProdEquiv` in each of the four summands:
the operator

$`K : L^2(V_0 \boxtimes W_0) \oplus L^2(V_1 \boxtimes W_1) \to L^2(V_1 \boxtimes W_0) \oplus L^2(V_0 \boxtimes W_1)`.

When {lean}`b` and {lean}`c` are eigenbases of the Hermitian dilations of
$`T : L^2(V_0) \to L^2(V_1)` and $`S : L^2(W_0) \to L^2(W_1)`, it acts on pointwise tensors as
$`\begin{pmatrix} T \otimes 1 & -(1 \otimes S^\dagger) \\ 1 \otimes S & T^\dagger \otimes 1 \end{pmatrix}`
({forward}`HilbertBasis.prodTmul_mem_graph_lpSectionExternalProductBlock`). -/
def lpSectionExternalProductBlock
    (b : HilbertBasis ι 𝕜 (WithLp 2 (LpSection 𝕜 F₀ V₀ 2 μ × LpSection 𝕜 F₁ V₁ 2 μ)))
    (c : HilbertBasis κ 𝕜 (WithLp 2 (LpSection 𝕜 G₀ W₀ 2 ν × LpSection 𝕜 G₁ W₁ 2 ν)))
    (lam : ι → ℝ) (mu : κ → ℝ) :
    WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₀) (ExternalTensor 𝕜 V₀ W₀) 2 (μ.prod ν) ×
        LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₁) (ExternalTensor 𝕜 V₁ W₁) 2 (μ.prod ν)) →ₗ.[𝕜]
      WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₀) (ExternalTensor 𝕜 V₁ W₀) 2 (μ.prod ν) ×
        LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₁) (ExternalTensor 𝕜 V₀ W₁) 2 (μ.prod ν)) :=
  (b.externalProductBlock c lam mu).arrowCongr
    (LinearIsometryEquiv.withLpProdCongr 2 completedTensorProdEquiv
      completedTensorProdEquiv).toContinuousLinearEquiv.toLinearEquiv
    (LinearIsometryEquiv.withLpProdCongr 2 completedTensorProdEquiv
      completedTensorProdEquiv).toContinuousLinearEquiv.toLinearEquiv

variable {b : HilbertBasis ι 𝕜 (WithLp 2 (LpSection 𝕜 F₀ V₀ 2 μ × LpSection 𝕜 F₁ V₁ 2 μ))}
  {c : HilbertBasis κ 𝕜 (WithLp 2 (LpSection 𝕜 G₀ W₀ 2 ν × LpSection 𝕜 G₁ W₁ 2 ν))}
  {lam : ι → ℝ} {mu : κ → ℝ}

/-- The external product block on $`L^2` sections is the transport {name}`LinearPMap.arrowCongr` of
the abstract external product block along the unitary
{name}`TauCeti.LpSection.completedTensorProdEquiv` in each summand, on both sides. -/
theorem lpSectionExternalProductBlock_eq_arrowCongr :
    b.lpSectionExternalProductBlock c lam mu =
      ((b.externalProductBlock c lam mu).arrowCongr
        (LinearIsometryEquiv.withLpProdCongr 2 completedTensorProdEquiv
          completedTensorProdEquiv).toContinuousLinearEquiv.toLinearEquiv
        (LinearIsometryEquiv.withLpProdCongr 2 completedTensorProdEquiv
          completedTensorProdEquiv).toContinuousLinearEquiv.toLinearEquiv :
        WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₀) (ExternalTensor 𝕜 V₀ W₀) 2 (μ.prod ν) ×
            LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₁) (ExternalTensor 𝕜 V₁ W₁) 2 (μ.prod ν)) →ₗ.[𝕜]
          WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₀) (ExternalTensor 𝕜 V₁ W₀) 2 (μ.prod ν) ×
            LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₁) (ExternalTensor 𝕜 V₀ W₁) 2 (μ.prod ν))) :=
  (rfl)

/-- *The domain of the external product block on $`L^2` sections.* {lean}`x` lies in the domain of
$`K` exactly when its components, read back in the completed tensor products through
{name}`TauCeti.LpSection.completedTensorProdEquiv`, lie in the domain of the abstract external
product block. -/
theorem mem_lpSectionExternalProductBlock_domain_iff
    {x : WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₀) (ExternalTensor 𝕜 V₀ W₀) 2 (μ.prod ν) ×
      LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₁) (ExternalTensor 𝕜 V₁ W₁) 2 (μ.prod ν))} :
    x ∈ (b.lpSectionExternalProductBlock c lam mu).domain ↔
      WithLp.toLp 2 (completedTensorProdEquiv.symm x.fst, completedTensorProdEquiv.symm x.snd) ∈
        (b.externalProductBlock c lam mu).domain := by
  rw [lpSectionExternalProductBlock_eq_arrowCongr, mem_arrowCongr_domain_iff]
  simp only [ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.withLpProdCongr_symm_apply]

/-- *The graph of the external product block on $`L^2` sections.* $`K(x) = y` exactly when the
abstract external product block sends the components of {lean}`x`, read back in the completed tensor
products through {name}`TauCeti.LpSection.completedTensorProdEquiv`, to those of {lean}`y`. -/
theorem mem_graph_lpSectionExternalProductBlock_iff
    {x : WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₀) (ExternalTensor 𝕜 V₀ W₀) 2 (μ.prod ν) ×
      LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₁) (ExternalTensor 𝕜 V₁ W₁) 2 (μ.prod ν))}
    {y : WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₀) (ExternalTensor 𝕜 V₁ W₀) 2 (μ.prod ν) ×
      LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₁) (ExternalTensor 𝕜 V₀ W₁) 2 (μ.prod ν))} :
    (x, y) ∈ (b.lpSectionExternalProductBlock c lam mu).graph ↔
      (WithLp.toLp 2 (completedTensorProdEquiv.symm x.fst, completedTensorProdEquiv.symm x.snd),
        WithLp.toLp 2 (completedTensorProdEquiv.symm y.fst, completedTensorProdEquiv.symm y.snd)) ∈
        (b.externalProductBlock c lam mu).graph := by
  rw [lpSectionExternalProductBlock_eq_arrowCongr, mem_graph_arrowCongr_iff]
  simp only [ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.withLpProdCongr_symm_apply]

/-- *The external product block on $`L^2` sections is densely defined.* -/
theorem dense_lpSectionExternalProductBlock_domain
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₀ V₀ 2 μ)).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₁ V₁ 2 μ)) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 (LpSection 𝕜 G₀ W₀ 2 ν)).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 G₁ W₁ 2 ν)) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) :
    Dense ((b.lpSectionExternalProductBlock c lam mu).domain :
      Set (WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₀) (ExternalTensor 𝕜 V₀ W₀) 2 (μ.prod ν) ×
        LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₁) (ExternalTensor 𝕜 V₁ W₁) 2 (μ.prod ν)))) := by
  rw [lpSectionExternalProductBlock_eq_arrowCongr, dense_arrowCongr_domain_iff]
  exact dense_externalProductBlock_domain hΓb hΓ'c

/-- *The adjoint of the external product block on $`L^2` sections* is the adjoint of the abstract
external product block, read on the $`L^2` sections through the same four unitaries
{name}`TauCeti.LpSection.completedTensorProdEquiv`. -/
theorem adjoint_lpSectionExternalProductBlock :
    (b.lpSectionExternalProductBlock c lam mu)† =
      ((b.externalProductBlock c lam mu)†.arrowCongr
        (LinearIsometryEquiv.withLpProdCongr 2 completedTensorProdEquiv
          completedTensorProdEquiv).toContinuousLinearEquiv.toLinearEquiv
        (LinearIsometryEquiv.withLpProdCongr 2 completedTensorProdEquiv
          completedTensorProdEquiv).toContinuousLinearEquiv.toLinearEquiv :
        WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₀) (ExternalTensor 𝕜 V₁ W₀) 2 (μ.prod ν) ×
            LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₁) (ExternalTensor 𝕜 V₀ W₁) 2 (μ.prod ν)) →ₗ.[𝕜]
          WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₀) (ExternalTensor 𝕜 V₀ W₀) 2 (μ.prod ν) ×
            LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₁) (ExternalTensor 𝕜 V₁ W₁) 2 (μ.prod ν))) := by
  rw [lpSectionExternalProductBlock_eq_arrowCongr, adjoint_arrowCongr]

/-- *The graph of the adjoint of the external product block on $`L^2` sections.* $`K^\dagger(y) = x`
exactly when the adjoint of the abstract external product block sends the components of {lean}`y`,
read back in the completed tensor products through
{name}`TauCeti.LpSection.completedTensorProdEquiv`, to those of {lean}`x`. -/
theorem mem_graph_adjoint_lpSectionExternalProductBlock_iff
    {y : WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₀) (ExternalTensor 𝕜 V₁ W₀) 2 (μ.prod ν) ×
      LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₁) (ExternalTensor 𝕜 V₀ W₁) 2 (μ.prod ν))}
    {x : WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₀) (ExternalTensor 𝕜 V₀ W₀) 2 (μ.prod ν) ×
      LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₁) (ExternalTensor 𝕜 V₁ W₁) 2 (μ.prod ν))} :
    (y, x) ∈ (b.lpSectionExternalProductBlock c lam mu)†.graph ↔
      (WithLp.toLp 2 (completedTensorProdEquiv.symm y.fst, completedTensorProdEquiv.symm y.snd),
        WithLp.toLp 2 (completedTensorProdEquiv.symm x.fst, completedTensorProdEquiv.symm x.snd)) ∈
        (b.externalProductBlock c lam mu)†.graph := by
  rw [adjoint_lpSectionExternalProductBlock, mem_graph_arrowCongr_iff]
  simp only [ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.withLpProdCongr_symm_apply]

/-- *The kernel of the external product block on $`L^2` sections* has the dimension of the even part
of the kernel of the graded tensor sum $`D`, the vectors of $`\ker D` fixed by the total grading
$`\Gamma \otimes \Gamma`. -/
theorem finrank_ker_lpSectionExternalProductBlock
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₀ V₀ 2 μ)).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₁ V₁ 2 μ)) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 (LpSection 𝕜 G₀ W₀ 2 ν)).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 G₁ W₁ 2 ν)) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) :
    Module.finrank 𝕜 (b.lpSectionExternalProductBlock c lam mu).ker =
      Module.finrank 𝕜 ↥((b.gradedTensorSum c lam mu
        ((ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₀ V₀ 2 μ)).withLpProdMap 2
          (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₁ V₁ 2 μ)))).ker ⊓
        Module.End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₀ V₀ 2 μ)).withLpProdMap 2
            (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₁ V₁ 2 μ)))
          ((ContinuousLinearMap.id 𝕜 (LpSection 𝕜 G₀ W₀ 2 ν)).withLpProdMap 2
            (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 G₁ W₁ 2 ν))) :
            Module.End 𝕜 (Completion (WithLp 2 (LpSection 𝕜 F₀ V₀ 2 μ × LpSection 𝕜 F₁ V₁ 2 μ) ⊗[𝕜]
              WithLp 2 (LpSection 𝕜 G₀ W₀ 2 ν × LpSection 𝕜 G₁ W₁ 2 ν)))) 1) := by
  rw [lpSectionExternalProductBlock_eq_arrowCongr, ker_arrowCongr, LinearEquiv.finrank_map_eq,
    finrank_ker_externalProductBlock hΓb hΓ'c]

/-- *The kernel of the adjoint of the external product block on $`L^2` sections* has the
dimension of the odd part of the kernel of the graded tensor sum $`D`, the vectors of $`\ker D`
negated by the total grading $`\Gamma \otimes \Gamma`. -/
theorem finrank_ker_adjoint_lpSectionExternalProductBlock
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₀ V₀ 2 μ)).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₁ V₁ 2 μ)) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 (LpSection 𝕜 G₀ W₀ 2 ν)).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 G₁ W₁ 2 ν)) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) :
    Module.finrank 𝕜 (b.lpSectionExternalProductBlock c lam mu)†.ker =
      Module.finrank 𝕜 ↥((b.gradedTensorSum c lam mu
        ((ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₀ V₀ 2 μ)).withLpProdMap 2
          (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₁ V₁ 2 μ)))).ker ⊓
        Module.End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₀ V₀ 2 μ)).withLpProdMap 2
            (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₁ V₁ 2 μ)))
          ((ContinuousLinearMap.id 𝕜 (LpSection 𝕜 G₀ W₀ 2 ν)).withLpProdMap 2
            (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 G₁ W₁ 2 ν))) :
            Module.End 𝕜 (Completion (WithLp 2 (LpSection 𝕜 F₀ V₀ 2 μ × LpSection 𝕜 F₁ V₁ 2 μ) ⊗[𝕜]
              WithLp 2 (LpSection 𝕜 G₀ W₀ 2 ν × LpSection 𝕜 G₁ W₁ 2 ν)))) (-1)) := by
  rw [adjoint_lpSectionExternalProductBlock, ker_arrowCongr, LinearEquiv.finrank_map_eq,
    finrank_ker_adjoint_externalProductBlock hΓb hΓ'c]

/-- *The external product block on pointwise tensors.* Let $`T : L^2(V_0) \to L^2(V_1)` and
$`S : L^2(W_0) \to L^2(W_1)` be densely defined operators whose Hermitian dilations have Hilbert
bases {lean}`b` and {lean}`c` of eigenvectors with real eigenvalues. For
$`x \in \operatorname{dom}(T)`, $`y \in \operatorname{dom}(S)`,
$`x' \in \operatorname{dom}(T^\dagger)` and $`y' \in \operatorname{dom}(S^\dagger)`, the external
product block on $`L^2` sections sends the pair of pointwise tensors
$`(x \boxtimes y, x' \boxtimes y')` to
$`(T(x) \boxtimes y - x' \boxtimes S^\dagger(y'), x \boxtimes S(y) + T^\dagger(x') \boxtimes y')`:
it is
$`\begin{pmatrix} T \otimes 1 & -(1 \otimes S^\dagger) \\ 1 \otimes S & T^\dagger \otimes 1 \end{pmatrix}`.
-/
theorem prodTmul_mem_graph_lpSectionExternalProductBlock
    {T : LpSection 𝕜 F₀ V₀ 2 μ →ₗ.[𝕜] LpSection 𝕜 F₁ V₁ 2 μ}
    {S : LpSection 𝕜 G₀ W₀ 2 ν →ₗ.[𝕜] LpSection 𝕜 G₁ W₁ 2 ν}
    (hT : Dense (T.domain : Set (LpSection 𝕜 F₀ V₀ 2 μ)))
    (hb : ∀ i, ∃ hi : b i ∈ T.hermitianDilation.domain,
      T.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hS : Dense (S.domain : Set (LpSection 𝕜 G₀ W₀ 2 ν)))
    (hc : ∀ j, ∃ hj : c j ∈ S.hermitianDilation.domain,
      S.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (x : T.domain) (y : S.domain) (x' : T†.domain) (y' : S†.domain) :
    (WithLp.toLp 2 (LpSection.prodTmul (x : LpSection 𝕜 F₀ V₀ 2 μ) (y : LpSection 𝕜 G₀ W₀ 2 ν),
        LpSection.prodTmul (x' : LpSection 𝕜 F₁ V₁ 2 μ) (y' : LpSection 𝕜 G₁ W₁ 2 ν)),
      WithLp.toLp 2 (LpSection.prodTmul (T x) (y : LpSection 𝕜 G₀ W₀ 2 ν) -
          LpSection.prodTmul (x' : LpSection 𝕜 F₁ V₁ 2 μ) (S† y'),
        LpSection.prodTmul (x : LpSection 𝕜 F₀ V₀ 2 μ) (S y) +
          LpSection.prodTmul (T† x') (y' : LpSection 𝕜 G₁ W₁ 2 ν))) ∈
      (b.lpSectionExternalProductBlock c lam mu).graph := by
  rw [mem_graph_lpSectionExternalProductBlock_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, _root_.map_sub, _root_.map_add,
    completedTensorProdEquiv_symm_prodTmul]
  exact mem_graph_externalProductBlock hT hb hS hc x y x' y'

end HilbertBasis
