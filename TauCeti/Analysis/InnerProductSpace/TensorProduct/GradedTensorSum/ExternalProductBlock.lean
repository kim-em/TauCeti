/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.OddBlock
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Prod
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Core
import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Index
import TauCeti.LinearAlgebra.LinearPMap.Conj
import scripts.DocRoles

set_option doc.verso true

/-!
# The unbounded external product block of the graded tensor sum

Let $`T : V_0 \to V_1` and $`S : W_0 \to W_1` be densely defined operators between Hilbert spaces,
with Hermitian dilations $`D_T = \begin{pmatrix} 0 & T^\dagger \\ T & 0 \end{pmatrix}` on
$`V_0 \oplus V_1` and $`D_S` on $`W_0 \oplus W_1` which have Hilbert bases $`b` and $`c` of
eigenvectors with real eigenvalues $`\lambda` and $`\mu`, and grade $`V_0 \oplus V_1` by
$`\Gamma = 1 \oplus -1`. Atiyah and Singer form the product of $`T` and $`S` as the graded tensor
sum

$`D = D_T \otimes 1 + \Gamma \otimes D_S`

on $`(V_0 \oplus V_1) \mathbin{\hat{\otimes}} (W_0 \oplus W_1)`
({name}`HilbertBasis.gradedTensorSum`), an unbounded self-adjoint operator. Split this space into
its even part $`(V_0 \mathbin{\hat{\otimes}} W_0) \oplus (V_1 \mathbin{\hat{\otimes}} W_1)` and its
odd part $`(V_1 \mathbin{\hat{\otimes}} W_0) \oplus (V_0 \mathbin{\hat{\otimes}} W_1)` for the total
grading $`\Gamma \otimes \Gamma` ({name}`TensorProduct.evenOddIsometryCompletion`). This file shows
that the splitting carries $`D` to the Hermitian dilation
$`\begin{pmatrix} 0 & K^\dagger \\ K & 0 \end{pmatrix}` of an operator

$`K : (V_0 \mathbin{\hat{\otimes}} W_0) \oplus (V_1 \mathbin{\hat{\otimes}} W_1) \to (V_1 \mathbin{\hat{\otimes}} W_0) \oplus (V_0 \mathbin{\hat{\otimes}} W_1)`

({forward}`HilbertBasis.externalProductBlock`,
{forward}`HilbertBasis.conj_gradedTensorSum_eq_hermitianDilation`), the even-to-odd block of the
split $`D` ({name}`LinearPMap.evenToOddBlock`), and that on pure tensors $`K` is the external
product block of Atiyah and Singer,

$`K = \begin{pmatrix} T \otimes 1 & -(1 \otimes S^\dagger) \\ 1 \otimes S & T^\dagger \otimes 1 \end{pmatrix}`:

for $`x \in \operatorname{dom}(T)`, $`y \in \operatorname{dom}(S)`,
$`x' \in \operatorname{dom}(T^\dagger)` and $`y' \in \operatorname{dom}(S^\dagger)`,

$`K (x \otimes y, x' \otimes y') = (T x \otimes y - x' \otimes S^\dagger y', x \otimes S y + T^\dagger x' \otimes y')`

({forward}`HilbertBasis.mem_graph_externalProductBlock`). This is the unbounded form of
{name (scope := "TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.GradedTensorSum")}`ContinuousLinearMap.evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add`,
which makes the same identification for bounded $`T` and $`S`, with $`K` the bounded block
{name (scope := "TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Completion")}`ContinuousLinearMap.externalProductBlockCompletion`.

The splitting carries $`\Gamma \otimes \Gamma` to $`1 \oplus -1`
({name}`TensorProduct.evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg`), and $`D` is
odd for $`\Gamma \otimes \Gamma` ({name}`HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`), so
the split operator is self-adjoint and odd for $`1 \oplus -1`. Such an operator is the Hermitian
dilation of its even-to-odd block ({name}`LinearPMap.eq_hermitianDilation_evenToOddBlock`). The
kernel of a Hermitian dilation splits into the kernels of $`K` and of $`K^\dagger`
({name}`LinearPMap.kerHermitianDilationEvenEquiv`, {name}`LinearPMap.kerHermitianDilationOddEquiv`),
which the splitting identifies with the even and the odd part of $`\ker D`. The action on pure
tensors is that of $`D`
({name}`HilbertBasis.coe_tmul_mem_graph_gradedTensorSum_of_isFormalAdjoint`), read through the
splitting.

## Main declarations

* {forward}`HilbertBasis.externalProductBlock`: the even-to-odd block $`K` of the split graded
  tensor sum.
* {forward}`HilbertBasis.mem_graph_externalProductBlock_iff`: $`K x = y` exactly when $`D` sends the
  vector $`(x, 0)` of the even part to the vector $`(0, y)` of the odd part.
* {forward}`HilbertBasis.dense_externalProductBlock_domain`: $`K` is densely defined.
* {forward}`HilbertBasis.conj_gradedTensorSum_eq_hermitianDilation`: the splitting carries $`D` to
  $`\begin{pmatrix} 0 & K^\dagger \\ K & 0 \end{pmatrix}`.
* {forward}`HilbertBasis.mem_graph_externalProductBlock`: $`K` on pure tensors is
  $`\begin{pmatrix} T \otimes 1 & -(1 \otimes S^\dagger) \\ 1 \otimes S & T^\dagger \otimes 1 \end{pmatrix}`.
* {forward}`HilbertBasis.finrank_ker_externalProductBlock`,
  {forward}`HilbertBasis.finrank_ker_adjoint_externalProductBlock`: $`\ker K` and $`\ker K^\dagger`
  have the dimensions of the even and the odd part of $`\ker D`, so that
  $`\dim \ker K - \dim \ker K^\dagger` is the graded dimension of $`\ker D`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbol complexes) and §9, pp. 526–530 (the product of two
  elliptic operators).
-/

public section

noncomputable section

open UniformSpace TensorProduct LinearPMap
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁]

/-- *The external product block* built from the eigendata {lean}`b`, {lean}`c`, $`\lambda`, $`\mu`:
the even-to-odd block
$`K : (V_0 \mathbin{\hat{\otimes}} W_0) \oplus (V_1 \mathbin{\hat{\otimes}} W_1) \to (V_1 \mathbin{\hat{\otimes}} W_0) \oplus (V_0 \mathbin{\hat{\otimes}} W_1)`
of the graded tensor sum $`D` ({name}`HilbertBasis.gradedTensorSum` of {lean}`b`, {lean}`c`,
$`\lambda`, $`\mu` and the grading $`1 \oplus -1`), read through the splitting of
$`(V_0 \oplus V_1) \mathbin{\hat{\otimes}} (W_0 \oplus W_1)` into its even and odd parts. When
{lean}`b` and {lean}`c` are Hilbert bases of eigenvectors of the Hermitian dilations $`D_T` and
$`D_S` of densely defined operators $`T : V_0 \to V_1` and $`S : W_0 \to W_1`, the splitting carries
$`D` to $`\begin{pmatrix} 0 & K^\dagger \\ K & 0 \end{pmatrix}`
({forward}`HilbertBasis.conj_gradedTensorSum_eq_hermitianDilation`), and $`K` acts on pure tensors
as
$`\begin{pmatrix} T \otimes 1 & -(1 \otimes S^\dagger) \\ 1 \otimes S & T^\dagger \otimes 1 \end{pmatrix}`
({forward}`HilbertBasis.mem_graph_externalProductBlock`).
-/
def externalProductBlock (b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁)))
    (c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))) (lam : ι → ℝ) (mu : κ → ℝ) :
    WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) →ₗ.[𝕜]
      WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁)) :=
  ((b.gradedTensorSum c lam mu
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).conj
    (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toLinearEquiv).evenToOddBlock

variable {T : V₀ →ₗ.[𝕜] V₁} {S : W₀ →ₗ.[𝕜] W₁}
  {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))} {lam : ι → ℝ}
  {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))} {mu : κ → ℝ}

/-- *The split graded tensor sum is odd* for $`1 \oplus -1`, since $`D` is odd for
$`\Gamma \otimes \Gamma` when the gradings only pair basis vectors with opposite eigenvalues. This
is the oddness hypothesis of the general lemmas on {name}`LinearPMap.evenToOddBlock` for the
external product block. -/
theorem withLpProdMap_id_neg_mem_graph_conj_gradedTensorSum
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j)
    {u w : WithLp 2 (WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) ×
      WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁)))}
    (h : (u, w) ∈ ((b.gradedTensorSum c lam mu
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).conj
        (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toLinearEquiv).graph) :
    ((ContinuousLinearMap.id 𝕜 _).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 _) u,
      -(ContinuousLinearMap.id 𝕜 _).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 _) w) ∈
      ((b.gradedTensorSum c lam mu
        ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).conj
          (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toLinearEquiv).graph := by
  -- The inverse of the splitting turns `(v₊, v₋) ↦ (v₊, -v₋)` into the total grading `Γ ⊗ Γ`.
  have hΓ (v : WithLp 2 (WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) ×
      WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁)))) :
      (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).symm (WithLp.toLp 2 (v.fst, -v.snd)) =
        mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁))
          ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).symm v) := by
    rw [LinearIsometryEquiv.symm_apply_eq,
      evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg,
      LinearIsometryEquiv.apply_symm_apply]
  rw [mem_graph_conj_iff] at h ⊢
  convert mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c h using 2 <;> simp [hΓ]

/-- *The graph of the external product block.* $`K x = y` exactly when the graded tensor sum $`D`
sends the vector of the even part $`(x, 0)` to the vector of the odd part $`(0, y)`, both read back
through the splitting $`e` of $`(V_0 \oplus V_1) \mathbin{\hat{\otimes}} (W_0 \oplus W_1)`. -/
theorem mem_graph_externalProductBlock_iff
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j)
    {x : WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁))}
    {y : WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁))} :
    (x, y) ∈ (b.externalProductBlock c lam mu).graph ↔
      ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).symm (WithLp.toLp 2 (x, 0)),
        (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).symm (WithLp.toLp 2 (0, y))) ∈
        (b.gradedTensorSum c lam mu ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
          (-ContinuousLinearMap.id 𝕜 V₁))).graph := by
  rw [externalProductBlock, mem_graph_evenToOddBlock_iff
    (withLpProdMap_id_neg_mem_graph_conj_gradedTensorSum hΓb hΓ'c), mem_graph_conj_iff,
    LinearIsometryEquiv.coe_symm_toLinearEquiv]

/-- *The external product block is densely defined.* -/
theorem dense_externalProductBlock_domain
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) :
    Dense ((b.externalProductBlock c lam mu).domain :
      Set (WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)))) := by
  refine dense_evenToOddBlock_domain
    (withLpProdMap_id_neg_mem_graph_conj_gradedTensorSum hΓb hΓ'c)
    ((dense_conj_domain_iff (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toContinuousLinearEquiv).2
      (dense_gradedTensorSum_domain b c lam mu _))

/-- *The graded tensor sum is the Hermitian dilation of the external product block.* Let the
gradings $`\Gamma = 1 \oplus -1` only pair basis vectors $`b i`, $`b k` (and $`c j`, $`c l`) with
opposite eigenvalues $`\lambda k = -\lambda i` (and $`\mu l = -\mu j`), as for Hilbert bases of
eigenvectors of the Hermitian dilations $`D_T` and $`D_S` of densely defined operators
({name}`LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero`). The splitting of
$`(V_0 \oplus V_1) \mathbin{\hat{\otimes}} (W_0 \oplus W_1)` into its even part
$`(V_0 \mathbin{\hat{\otimes}} W_0) \oplus (V_1 \mathbin{\hat{\otimes}} W_1)` and its odd part
$`(V_1 \mathbin{\hat{\otimes}} W_0) \oplus (V_0 \mathbin{\hat{\otimes}} W_1)` carries the graded
tensor sum $`D = D_T \otimes 1 + \Gamma \otimes D_S` to
$`\begin{pmatrix} 0 & K^\dagger \\ K & 0 \end{pmatrix}`, for the external product block $`K`. -/
theorem conj_gradedTensorSum_eq_hermitianDilation [CompleteSpace V₀] [CompleteSpace V₁]
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) :
    (b.gradedTensorSum c lam mu
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).conj
        (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toLinearEquiv =
      (b.externalProductBlock c lam mu).hermitianDilation :=
  eq_hermitianDilation_evenToOddBlock
    ((isSelfAdjoint_gradedTensorSum ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
      ContinuousLinearMap.withLpProdMap_id_neg_mul_self hΓb).conj _)
    (withLpProdMap_id_neg_mem_graph_conj_gradedTensorSum hΓb hΓ'c)

/-- The external product block on a pure tensor $`u \otimes v`, for $`u \in \operatorname{dom}(D_T)`
and $`v \in \operatorname{dom}(D_S)`, whose splitting lies in the even part: $`K` sends it to the
splitting of $`D_T u \otimes v + \Gamma u \otimes D_S v`, which lies in the odd part. -/
private theorem mem_graph_externalProductBlock_of_tmul [CompleteSpace V₀] [CompleteSpace W₀]
    (hT : Dense (T.domain : Set V₀))
    (hb : ∀ i, ∃ hi : b i ∈ T.hermitianDilation.domain,
      T.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hS : Dense (S.domain : Set W₀))
    (hc : ∀ j, ∃ hj : c j ∈ S.hermitianDilation.domain,
      S.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (u : T.hermitianDilation.domain) (v : S.hermitianDilation.domain)
    {x : WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁))}
    {y : WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁))}
    (hx : evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ ((u : WithLp 2 (V₀ × V₁)) ⊗ₜ[𝕜]
      (v : WithLp 2 (W₀ × W₁))) = WithLp.toLp 2 (x, 0))
    (hy : evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ ((T.hermitianDilation u ⊗ₜ[𝕜]
      (v : WithLp 2 (W₀ × W₁)) + (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
        (-ContinuousLinearMap.id 𝕜 V₁) u ⊗ₜ[𝕜] S.hermitianDilation v :
          WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) = WithLp.toLp 2 (0, y)) :
    (x, y) ∈ (b.externalProductBlock c lam mu).graph := by
  rw [mem_graph_externalProductBlock_iff (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hT hb)
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hS hc), ← hx, ← hy,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  exact coe_tmul_mem_graph_gradedTensorSum_of_isFormalAdjoint
    (isFormalAdjoint_hermitianDilation hT) hb (isFormalAdjoint_hermitianDilation hS) hc u v

/-- The external product block on $`x \otimes y \in V_0 \mathbin{\hat{\otimes}} W_0`, for
$`x \in \operatorname{dom}(T)` and $`y \in \operatorname{dom}(S)`:
$`K (x \otimes y, 0) = (T x \otimes y, x \otimes S y)`. -/
private theorem mem_graph_externalProductBlock_inl [CompleteSpace V₀] [CompleteSpace W₀]
    (hT : Dense (T.domain : Set V₀))
    (hb : ∀ i, ∃ hi : b i ∈ T.hermitianDilation.domain,
      T.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hS : Dense (S.domain : Set W₀))
    (hc : ∀ j, ∃ hj : c j ∈ S.hermitianDilation.domain,
      S.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (x : T.domain) (y : S.domain) :
    (WithLp.toLp 2 ((((x : V₀) ⊗ₜ[𝕜] (y : W₀) : V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)), 0),
      WithLp.toLp 2 (((T x ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        (((x : V₀) ⊗ₜ[𝕜] S y : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) ∈
      (b.externalProductBlock c lam mu).graph := by
  refine mem_graph_externalProductBlock_of_tmul hT hb hS hc
    ⟨WithLp.toLp 2 ((x : V₀), ((0 : T†.domain) : V₁)),
      mem_hermitianDilation_domain.2 ⟨x.property, (0 : T†.domain).property⟩⟩
    ⟨WithLp.toLp 2 ((y : W₀), ((0 : S†.domain) : W₁)),
      mem_hermitianDilation_domain.2 ⟨y.property, (0 : S†.domain).property⟩⟩ ?_ ?_
  · simp
  · rw [hermitianDilation_apply_toLp, hermitianDilation_apply_toLp]
    simp [Completion.coe_add, ContinuousLinearMap.withLpProdMap_apply, WithLp.ext_iff, Prod.ext_iff]

/-- The external product block on $`x' \otimes y' \in V_1 \mathbin{\hat{\otimes}} W_1`, for
$`x' \in \operatorname{dom}(T^\dagger)` and $`y' \in \operatorname{dom}(S^\dagger)`:
$`K (0, x' \otimes y') = (-(x' \otimes S^\dagger y'), T^\dagger x' \otimes y')`. -/
private theorem mem_graph_externalProductBlock_inr [CompleteSpace V₀] [CompleteSpace W₀]
    (hT : Dense (T.domain : Set V₀))
    (hb : ∀ i, ∃ hi : b i ∈ T.hermitianDilation.domain,
      T.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hS : Dense (S.domain : Set W₀))
    (hc : ∀ j, ∃ hj : c j ∈ S.hermitianDilation.domain,
      S.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (x' : T†.domain) (y' : S†.domain) :
    (WithLp.toLp 2 (0, (((x' : V₁) ⊗ₜ[𝕜] (y' : W₁) : V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁))),
      WithLp.toLp 2 (-(((x' : V₁) ⊗ₜ[𝕜] S† y' : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        ((T† x' ⊗ₜ[𝕜] (y' : W₁) : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) ∈
      (b.externalProductBlock c lam mu).graph := by
  refine mem_graph_externalProductBlock_of_tmul hT hb hS hc
    ⟨WithLp.toLp 2 (((0 : T.domain) : V₀), (x' : V₁)),
      mem_hermitianDilation_domain.2 ⟨(0 : T.domain).property, x'.property⟩⟩
    ⟨WithLp.toLp 2 (((0 : S.domain) : W₀), (y' : W₁)),
      mem_hermitianDilation_domain.2 ⟨(0 : S.domain).property, y'.property⟩⟩ ?_ ?_
  · simp
  · rw [hermitianDilation_apply_toLp, hermitianDilation_apply_toLp]
    simp [Completion.coe_add, Completion.coe_neg, TensorProduct.neg_tmul,
      ContinuousLinearMap.withLpProdMap_apply, WithLp.ext_iff, Prod.ext_iff]

/-- *The external product block on pure tensors.* Let {lean}`T` and {lean}`S` be densely defined
operators whose Hermitian dilations have Hilbert bases {lean}`b` and {lean}`c` of eigenvectors with
real eigenvalues. For $`x \in \operatorname{dom}(T)`, $`y \in \operatorname{dom}(S)`,
$`x' \in \operatorname{dom}(T^\dagger)` and $`y' \in \operatorname{dom}(S^\dagger)`, the external
product block
$`K = \begin{pmatrix} T \otimes 1 & -(1 \otimes S^\dagger) \\ 1 \otimes S & T^\dagger \otimes 1 \end{pmatrix}`
sends $`(x \otimes y, x' \otimes y')` to
$`(T x \otimes y - x' \otimes S^\dagger y', x \otimes S y + T^\dagger x' \otimes y')`. -/
theorem mem_graph_externalProductBlock [CompleteSpace V₀] [CompleteSpace W₀]
    (hT : Dense (T.domain : Set V₀))
    (hb : ∀ i, ∃ hi : b i ∈ T.hermitianDilation.domain,
      T.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hS : Dense (S.domain : Set W₀))
    (hc : ∀ j, ∃ hj : c j ∈ S.hermitianDilation.domain,
      S.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (x : T.domain) (y : S.domain) (x' : T†.domain) (y' : S†.domain) :
    (WithLp.toLp 2 ((((x : V₀) ⊗ₜ[𝕜] (y : W₀) : V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)),
        (((x' : V₁) ⊗ₜ[𝕜] (y' : W₁) : V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁))),
      WithLp.toLp 2 (((T x ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)) -
          (((x' : V₁) ⊗ₜ[𝕜] S† y' : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        (((x : V₀) ⊗ₜ[𝕜] S y : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)) +
          ((T† x' ⊗ₜ[𝕜] (y' : W₁) : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) ∈
      (b.externalProductBlock c lam mu).graph := by
  convert (b.externalProductBlock c lam mu).graph.add_mem
    (mem_graph_externalProductBlock_inl hT hb hS hc x y)
    (mem_graph_externalProductBlock_inr hT hb hS hc x' y') using 1
  refine Prod.ext ?_ ?_ <;> simp [WithLp.ext_iff, sub_eq_add_neg]

/-- The splitting $`e` of $`(V_0 \oplus V_1) \mathbin{\hat{\otimes}} (W_0 \oplus W_1)` carries the
vectors of the kernel of an operator {lean}`A` in the {lean}`r`-eigenspace of the total grading
$`\Gamma \otimes \Gamma` onto the vectors of the kernel of $`e A e^{-1}` in the {lean}`r`-eigenspace
of $`1 \oplus -1`. -/
private theorem map_ker_inf_eigenspace_evenOddIsometryCompletion
    (A : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) →ₗ.[𝕜]
      Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) (r : 𝕜) :
    (A.ker ⊓ Module.End.eigenspace (mapLCompletion
        ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
        ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
          Module.End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) r).map
        ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toLinearEquiv :
          _ →ₗ[𝕜] WithLp 2 (WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) ×
            WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁)))) =
      (A.conj (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toLinearEquiv).ker ⊓
        Module.End.eigenspace ((ContinuousLinearMap.id 𝕜
          (WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)))).withLpProdMap 2
            (-ContinuousLinearMap.id 𝕜
              (WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁)))) :
          Module.End 𝕜 (WithLp 2 (WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) ×
            WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁))))) r := by
  rw [Submodule.map_inf _ (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).injective, ← ker_conj]
  congr 1
  ext y
  rw [Submodule.mem_map_equiv, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    ← (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).injective.eq_iff]
  simp [evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg]

/-- *The kernel of the external product block* is the even part of the kernel of the graded tensor
sum $`D`: $`\ker K` has the dimension of the vectors of $`\ker D` fixed by the total grading
$`\Gamma \otimes \Gamma`, whenever the gradings only pair basis vectors with opposite eigenvalues.
-/
theorem finrank_ker_externalProductBlock [CompleteSpace V₀] [CompleteSpace V₁]
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) :
    Module.finrank 𝕜 (b.externalProductBlock c lam mu).ker =
      Module.finrank 𝕜 ↥((b.gradedTensorSum c lam mu
        ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        Module.End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            Module.End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) 1) := by
  rw [(b.externalProductBlock c lam mu).kerHermitianDilationEvenEquiv.finrank_eq,
    ← conj_gradedTensorSum_eq_hermitianDilation hΓb hΓ'c,
    ← map_ker_inf_eigenspace_evenOddIsometryCompletion, LinearEquiv.finrank_map_eq]

/-- *The kernel of the adjoint of the external product block* is the odd part of the kernel of the
graded tensor sum $`D`: $`\ker K^\dagger` has the dimension of the vectors of $`\ker D` negated by
the total grading $`\Gamma \otimes \Gamma`, whenever the gradings only pair basis vectors with
opposite eigenvalues. -/
theorem finrank_ker_adjoint_externalProductBlock [CompleteSpace V₀] [CompleteSpace V₁]
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) :
    Module.finrank 𝕜 (b.externalProductBlock c lam mu)†.ker =
      Module.finrank 𝕜 ↥((b.gradedTensorSum c lam mu
        ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        Module.End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            Module.End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) (-1)) := by
  rw [(b.externalProductBlock c lam mu).kerHermitianDilationOddEquiv.finrank_eq,
    ← conj_gradedTensorSum_eq_hermitianDilation hΓb hΓ'c,
    ← map_ker_inf_eigenspace_evenOddIsometryCompletion, LinearEquiv.finrank_map_eq]

end HilbertBasis
