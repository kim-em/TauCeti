/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Basic
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GraphSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The graph domain of the graded tensor sum

Let $`A` and $`B` be self-adjoint operators on Hilbert spaces $`E` and $`F` with Hilbert bases $`b`
and $`c` of eigenvectors, with real eigenvalues $`\lambda i` and $`\mu j`, and let
$`D = A \otimes 1 + \Gamma \otimes B` be their graded tensor sum on $`E \mathbin{\hat{\otimes}} F`
({name}`HilbertBasis.gradedTensorSum`). Write $`G_A` and $`G_B` for the graph spaces of $`A` and
$`B`, with the graph inner products ({name}`LinearPMap.graphSpace`), and
$`A_{\mathrm{fst}} : G_A \to E`, $`B_{\mathrm{fst}} : G_B \to F` for their inclusions
({name}`LinearPMap.graphFst`). This file identifies the domain of $`D` with the intersection of the
two "partial graph spaces" $`G_A \mathbin{\hat{\otimes}} F` and $`E \mathbin{\hat{\otimes}} G_B`:

$`u \in \operatorname{dom} D \iff u \in \operatorname{range}(A_{\mathrm{fst}} \otimes 1) \land u \in \operatorname{range}(1 \otimes B_{\mathrm{fst}})`

({forward}`HilbertBasis.mem_gradedTensorSum_domain_iff_mem_range_and_mem_range`), and compares the
norms: when $`\Gamma` is a grading anticommuting with $`A`, so that the cross terms of $`\|D u\|^2`
cancel, $`\|x\|^2 + \|y\|^2 = 2 \|u\|^2 + \|D u\|^2` for the preimages
$`x \in G_A \mathbin{\hat{\otimes}} F` and $`y \in E \mathbin{\hat{\otimes}} G_B` of $`u`
({forward}`HilbertBasis.norm_sq_add_norm_sq_eq_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq`).
So the graph norm of $`D` is equivalent to the norm of the intersection.

For first-order elliptic operators $`A` and $`B` on closed manifolds $`X` and $`Y`, whose graph
spaces are the Sobolev spaces $`H^1(X)` and $`H^1(Y)` with equivalent norms, these results identify
the domain of the product operator of Atiyah and Singer with the intersection
$`(H^1(X) \mathbin{\hat{\otimes}} L^2(Y)) \cap (L^2(X) \mathbin{\hat{\otimes}} H^1(Y))` of the two
partial Sobolev spaces. This intersection is expected to be the Sobolev space $`H^1` of the product,
but that comparison is not made here.

## Main results

* {forward}`HilbertBasis.mem_gradedTensorSum_domain_iff_mem_range_and_mem_range`: the domain of $`D`
  is the intersection of $`G_A \mathbin{\hat{\otimes}} F` and $`E \mathbin{\hat{\otimes}} G_B`.
* {forward}`HilbertBasis.norm_sq_add_norm_sq_eq_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq`:
  the norm identity $`\|x\|^2 + \|y\|^2 = 2 \|u\|^2 + \|D u\|^2`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9,
  pp. 526–530, for the graded product $`D_P \otimes 1 + \Gamma \otimes D_Q` of two elliptic
  operators.
* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, Academic
  Press, 1980, §VIII.10 (tensor products of unbounded operators, defined on tensor products of
  their domains).
-/

public section

noncomputable section

open UniformSpace TensorProduct LinearPMap
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F} {lam : ι → ℝ} {mu : κ → ℝ}
  {Γ : E →L[𝕜] E} {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}

/-- *The domain of $`D = A \otimes 1 + \Gamma \otimes B`.* Let {lean}`A` and {lean}`B` be
self-adjoint operators with Hilbert bases {lean}`b` and {lean}`c` of eigenvectors, with real
eigenvalues $`\lambda i` and $`\mu j`. A vector {lean}`u` of $`E \mathbin{\hat{\otimes}} F` lies in
the domain of the graded tensor sum $`D` if and only if it is the image of
$`G_A \mathbin{\hat{\otimes}} F` under the amplification of the inclusion
$`A_{\mathrm{fst}} : G_A \to E`, and the image of $`E \mathbin{\hat{\otimes}} G_B` under the
amplification of $`B_{\mathrm{fst}} : G_B \to F`. -/
theorem mem_gradedTensorSum_domain_iff_mem_range_and_mem_range (hA : IsSelfAdjoint A)
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i) (hB : IsSelfAdjoint B)
    (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    {u : Completion (E ⊗[𝕜] F)} :
    u ∈ (b.gradedTensorSum c lam mu Γ).domain ↔
      u ∈ Set.range (A.graphFst.rTensorCompletion F) ∧
        u ∈ Set.range (B.graphFst.lTensorCompletion E) := by
  obtain rfl := hA.eq_diagonalPMap hb
  obtain rfl := hB.eq_diagonalPMap hc
  rw [gradedTensorSum_domain, Submodule.mem_inf, b.mem_range_rTensorCompletion_graphFst_iff c,
    b.mem_range_lTensorCompletion_graphFst_iff c]

/-- *The graph norm of $`D = A \otimes 1 + \Gamma \otimes B` in the partial graph spaces.* Let
{lean}`A` and {lean}`B` be self-adjoint operators with Hilbert bases {lean}`b` and {lean}`c` of
eigenvectors, with real eigenvalues $`\lambda i` and $`\mu j`, and let {lean}`Γ` be a self-adjoint
involution that only connects $`b(i)` to basis vectors $`b(k)` with $`\lambda k = -\lambda i`. If
$`x \in G_A \mathbin{\hat{\otimes}} F` and $`y \in E \mathbin{\hat{\otimes}} G_B` both map to the
vector {lean}`u` of the domain of $`D`, then $`\|x\|^2 + \|y\|^2 = 2 \|u\|^2 + \|D u\|^2`. -/
theorem norm_sq_add_norm_sq_eq_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq
    (hA : IsSelfAdjoint A) (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hB : IsSelfAdjoint B) (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (u : (b.gradedTensorSum c lam mu Γ).domain) {x : Completion (A.graphSpace ⊗[𝕜] F)}
    {y : Completion (E ⊗[𝕜] B.graphSpace)} (hx : A.graphFst.rTensorCompletion F x = u)
    (hy : B.graphFst.lTensorCompletion E y = u) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 =
      2 * ‖(u : Completion (E ⊗[𝕜] F))‖ ^ 2 + ‖b.gradedTensorSum c lam mu Γ u‖ ^ 2 := by
  obtain rfl := hA.eq_diagonalPMap hb
  obtain rfl := hB.eq_diagonalPMap hc
  -- The second graph coordinates of `x` and `y` are `(A ⊗ 1) u` and `(1 ⊗ B) u`.
  have hx' := b.rTensorCompletion_graphFst_graphSnd_mem_graph_diagonalPMap_tensorProduct c _ x
  have hy' := b.lTensorCompletion_graphFst_graphSnd_mem_graph_diagonalPMap_tensorProduct c _ y
  rw [hx] at hx'
  rw [hy] at hy'
  rw [norm_gradedTensorSum_apply_sq hΓ hΓ2 hΓb, ((image_iff _).2 hx').symm,
    ((image_iff _).2 hy').symm,
    ← norm_rTensorCompletion_graphFst_sq_add_norm_rTensorCompletion_graphSnd_sq _ x,
    ← norm_lTensorCompletion_graphFst_sq_add_norm_lTensorCompletion_graphSnd_sq _ y, hx, hy]
  ring

end HilbertBasis
