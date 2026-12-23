/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.L2.Product
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Operator.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^2` of a product measure is the completed Hilbert tensor product

For σ-finite measures $`\mu` and $`\nu`, the space $`L^2(\mu \otimes \nu)` is the completed Hilbert
tensor product of $`L^2(\mu)` and $`L^2(\nu)`: there is a unique unitary

$`\operatorname{Completion}(L^2(\mu) \otimes_{\mathbb{k}} L^2(\nu)) \simeq L^2(\mu \otimes \nu)`, a
$`\mathbb{k}`-linear isometric equivalence

sending each elementary tensor $`f \otimes g` to the class of the pointwise product
$`(x, y) \mapsto f(x) \cdot g(y)` ({forward}`MeasureTheory.Lp.completedTensorProdEquiv`). Here
$`L^2(\mu) \otimes_{\mathbb{k}} L^2(\nu)` is the algebraic tensor product with Mathlib's tensor
inner product
$`\langle f_1 \otimes g_1, f_2 \otimes g_2 \rangle = \langle f_1, f_2 \rangle \cdot \langle g_1, g_2 \rangle`,
and {name (full := UniformSpace.Completion)}`Completion` is its uniform completion. This is the form
in which operators on the two factors, such as elliptic operators on two compact manifolds, act on
functions on the product: an operator acting on each factor separately is an operator on the
completed tensor product, and this unitary carries it to $`L^2` of the product.

The construction has two steps.

* By Fubini's theorem the pointwise product preserves the tensor inner product
  ({name}`MeasureTheory.Lp.inner_prodMul`), so the $`\mathbb{k}`-linear map
  {forward}`MeasureTheory.Lp.tensorProdMul`,
  $`L^2(\mu) \otimes_{\mathbb{k}} L^2(\nu) \to L^2(\mu \otimes \nu)`, induced by it is an isometry
  ({forward}`MeasureTheory.Lp.tensorProdMulₗᵢ`). This needs only s-finite measures.
* Pointwise products of two Hilbert bases form a Hilbert basis of $`L^2(\mu \otimes \nu)`
  ({name}`HilbertBasis.prod`), so the range of
  {forward (full := MeasureTheory.Lp.tensorProdMul)}`tensorProdMul` is dense
  ({forward}`MeasureTheory.Lp.denseRange_tensorProdMul`). The extension of the isometry to the
  completion has complete, hence closed, range, so it is onto.

No separability is assumed: the Hilbert bases may have any index type.

## Main declarations

* {forward}`MeasureTheory.Lp.tensorProdMul`: the linear map
  $`f \otimes g \mapsto ((x, y) \mapsto f(x) \cdot g(y))` on the algebraic tensor product, with
  {forward}`MeasureTheory.Lp.inner_tensorProdMul` and
  {forward}`MeasureTheory.Lp.norm_tensorProdMul`.
* {forward}`MeasureTheory.Lp.tensorProdMulₗᵢ`: the same map as a linear isometry.
* {forward}`MeasureTheory.Lp.denseRange_tensorProdMul`: its range is dense for σ-finite measures.
* {forward}`MeasureTheory.Lp.completedTensorProdEquiv`: the unitary from the completed tensor
  product onto $`L^2(\mu \otimes \nu)`, with its values
  {forward}`MeasureTheory.Lp.completedTensorProdEquiv_coe_tmul` on elementary tensors, their almost
  everywhere representatives {forward}`MeasureTheory.Lp.coeFn_completedTensorProdEquiv_coe_tmul`,
  and the inverse {forward}`MeasureTheory.Lp.completedTensorProdEquiv_symm_prodMul`.
* {forward}`MeasureTheory.Lp.eq_completedTensorProdEquiv_iff`: it is the only continuous linear map
  from the completed tensor product with these values on elementary tensors.

## References

* M. Reed, B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, revised
  edition, Academic Press, 1980, §II.4, Theorem II.10.
-/

public section

open MeasureTheory UniformSpace
open scoped TensorProduct

variable {𝕜 α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

namespace MeasureTheory.Lp

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜]

/-- The linear map from the algebraic tensor product $`L^2(\mu) \otimes_{\mathbb{k}} L^2(\nu)` to
$`L^2(\mu \otimes \nu)` sending $`f \otimes g` to the pointwise product
$`(x, y) \mapsto f(x) \cdot g(y)`. -/
noncomputable def tensorProdMul : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν →ₗ[𝕜] Lp 𝕜 2 (μ.prod ν) :=
  TensorProduct.lift (prodMulL 𝕜 (A := 𝕜) (μ := μ) (ν := ν)).toLinearMap₁₂

/-- On an elementary tensor, {name}`tensorProdMul` is the pointwise product. -/
@[simp]
theorem tensorProdMul_tmul (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν) :
    tensorProdMul (F ⊗ₜ[𝕜] G) = prodMul F G := by
  simp [tensorProdMul]

end NontriviallyNormedField

variable [RCLike 𝕜] [SFinite μ] [SFinite ν]

/-- {name}`tensorProdMul` preserves inner products: by Fubini's theorem the pointwise product turns
the tensor inner product
$`\langle f_1 \otimes g_1, f_2 \otimes g_2 \rangle = \langle f_1, f_2 \rangle \cdot \langle g_1, g_2 \rangle`
into the inner product of $`L^2(\mu \otimes \nu)`. -/
@[simp]
theorem inner_tensorProdMul (x y : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) :
    inner 𝕜 (tensorProdMul x) (tensorProdMul y) = inner 𝕜 x y := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul F₁ G₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul F₂ G₂ => simp

/-- {name}`tensorProdMul` as a linear isometry from the algebraic tensor product into
$`L^2(\mu \otimes \nu)`. -/
noncomputable def tensorProdMulₗᵢ : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν →ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν) :=
  tensorProdMul.isometryOfInner inner_tensorProdMul

@[simp]
theorem coe_tensorProdMulₗᵢ :
    ⇑(tensorProdMulₗᵢ : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν →ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν)) = tensorProdMul := by
  rw [tensorProdMulₗᵢ, LinearMap.coe_isometryOfInner]

/-- {name}`tensorProdMul` preserves norms. -/
@[simp]
theorem norm_tensorProdMul (x : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) : ‖tensorProdMul x‖ = ‖x‖ := by
  simpa using tensorProdMulₗᵢ.norm_map x

/-- {name}`tensorProdMul` is injective. -/
theorem tensorProdMul_injective :
    Function.Injective (tensorProdMul : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν → Lp 𝕜 2 (μ.prod ν)) := by
  simpa using (tensorProdMulₗᵢ (𝕜 := 𝕜) (μ := μ) (ν := ν)).injective

omit [SFinite μ] [SFinite ν] in
/-- For σ-finite measures, finite sums of pointwise products $`(x, y) \mapsto f(x) \cdot g(y)` are
dense in $`L^2(\mu \otimes \nu)`: the range of {name}`tensorProdMul` contains the span of the
product Hilbert basis built from any Hilbert bases of $`L^2(\mu)` and $`L^2(\nu)`. -/
theorem denseRange_tensorProdMul [SigmaFinite μ] [SigmaFinite ν] :
    DenseRange (tensorProdMul : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν → Lp 𝕜 2 (μ.prod ν)) := by
  obtain ⟨w₁, b₁, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  obtain ⟨w₂, b₂, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  have hspan : Submodule.span 𝕜 (Set.range (b₁.prod b₂)) ≤ LinearMap.range tensorProdMul := by
    rw [Submodule.span_le]
    rintro _ ⟨ij, rfl⟩
    exact ⟨b₁ ij.1 ⊗ₜ[𝕜] b₂ ij.2, by simp⟩
  have hdense : Dense (Submodule.span 𝕜 (Set.range (b₁.prod b₂)) : Set (Lp 𝕜 2 (μ.prod ν))) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 (b₁.prod b₂).dense_span
  simpa only [DenseRange, ← LinearMap.coe_range] using hdense.mono hspan

variable [SigmaFinite μ] [SigmaFinite ν]

/-- *$`L^2` of a product measure is the completed Hilbert tensor product.* For σ-finite {lean}`μ`
and {lean}`ν`, the unitary from the completion of $`L^2(\mu) \otimes_{\mathbb{k}} L^2(\nu)` onto
$`L^2(\mu \otimes \nu)` sending $`f \otimes g` to the pointwise product
$`(x, y) \mapsto f(x) \cdot g(y)`. -/
noncomputable def completedTensorProdEquiv :
    Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) ≃ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν) :=
  LinearIsometryEquiv.ofSurjective _ <| tensorProdMulₗᵢ.fromCompletion_surjective_of_denseRange
    denseRange_tensorProdMul

/-- On the algebraic tensor product, {name}`completedTensorProdEquiv` is {name}`tensorProdMul`. -/
@[simp]
theorem completedTensorProdEquiv_coe (x : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) :
    completedTensorProdEquiv (x : Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν)) = tensorProdMul x :=
  tensorProdMulₗᵢ.fromCompletion_apply_coe x

/-- {name}`completedTensorProdEquiv` sends $`f \otimes g` to the pointwise product
$`(x, y) \mapsto f(x) \cdot g(y)`. -/
theorem completedTensorProdEquiv_coe_tmul (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν) :
    completedTensorProdEquiv ((F ⊗ₜ[𝕜] G : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) :
      Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν)) = prodMul F G := by
  simp

/-- The image of $`f \otimes g` under {name}`completedTensorProdEquiv` is represented almost
everywhere by the pointwise product of representatives of $`f` and $`g`. -/
theorem coeFn_completedTensorProdEquiv_coe_tmul (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν) :
    ⇑(completedTensorProdEquiv ((F ⊗ₜ[𝕜] G : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) :
      Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν))) =ᵐ[μ.prod ν] fun p ↦ F p.1 * G p.2 := by
  rw [completedTensorProdEquiv_coe_tmul]
  exact coeFn_prodMul F G

/-- The inverse of {name}`completedTensorProdEquiv` sends the pointwise product
$`(x, y) \mapsto f(x) \cdot g(y)` to $`f \otimes g`. -/
@[simp]
theorem completedTensorProdEquiv_symm_prodMul (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν) :
    completedTensorProdEquiv.symm (prodMul F G) =
      ((F ⊗ₜ[𝕜] G : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) : Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν)) := by
  rw [LinearIsometryEquiv.symm_apply_eq, completedTensorProdEquiv_coe_tmul]

/-- *Uniqueness of the unitary.* A continuous linear map from the completed tensor product to
$`L^2(\mu \otimes \nu)` is {name}`completedTensorProdEquiv` exactly when it sends every
$`f \otimes g` to the pointwise product $`(x, y) \mapsto f(x) \cdot g(y)`. -/
theorem eq_completedTensorProdEquiv_iff
    {T : Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) →L[𝕜] Lp 𝕜 2 (μ.prod ν)} :
    T = completedTensorProdEquiv.toContinuousLinearEquiv.toContinuousLinearMap ↔
      ∀ (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν),
        T ((F ⊗ₜ[𝕜] G : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) : Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν)) =
          prodMul F G := by
  refine ⟨fun h F G ↦ by simp [h], fun h ↦ ?_⟩
  -- Both maps extend `tensorProdMul` from the algebraic tensor product to its completion.
  refine (ContinuousLinearMap.fromCompletion_unique _ T fun x ↦ ?_).symm
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => rw [map_add, Completion.coe_add, map_add, h₁, h₂]
  | tmul F G => simp [h F G]

end MeasureTheory.Lp
