/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Completion
public import TauCeti.Analysis.InnerProductSpace.HermitianDilation.ContinuousLinearMap
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The external product block is the even-to-odd part of the graded tensor sum

Let $`A` a continuous $`\Bbbk`-linear map from $`V_0` to $`V_1` and $`B` a continuous
$`\Bbbk`-linear map from $`W_0` to $`W_1` be bounded operators between Hilbert spaces, with
Hermitian dilations $`D_A = \begin{pmatrix} 0 & A^\dagger \\ A & 0 \end{pmatrix}` on
$`V_0 \oplus V_1` and $`D_B = \begin{pmatrix} 0 & B^\dagger \\ B & 0 \end{pmatrix}` on
$`W_0 \oplus W_1` ({name}`ContinuousLinearMap.hermitianDilation`), and grade $`V_0 \oplus V_1` by
$`\Gamma = 1 \oplus -1`. Atiyah and Singer form the product of $`A` and $`B` as the graded tensor
sum

$`D = D_A \otimes 1 + \Gamma \otimes D_B`

on the completed tensor product $`(V_0 \oplus V_1) \mathbin{\hat{\otimes}} (W_0 \oplus W_1)`. Split
this space into its even part
$`(V_0 \mathbin{\hat{\otimes}} W_0) \oplus (V_1 \mathbin{\hat{\otimes}} W_1)` and its odd part
$`(V_1 \mathbin{\hat{\otimes}} W_0) \oplus (V_0 \mathbin{\hat{\otimes}} W_1)` for the total grading
$`\Gamma \otimes \Gamma'`, $`\Gamma' = 1 \oplus -1`
({name}`TensorProduct.evenOddIsometryCompletion`). This file shows that the splitting carries $`D`
to the Hermitian dilation of the external product block

$`K = \begin{pmatrix} A \otimes 1 & -(1 \otimes B^\dagger) \\ 1 \otimes B & A^\dagger \otimes 1 \end{pmatrix} : (V_0 \mathbin{\hat{\otimes}} W_0) \oplus (V_1 \mathbin{\hat{\otimes}} W_1) \to (V_1 \mathbin{\hat{\otimes}} W_0) \oplus (V_0 \mathbin{\hat{\otimes}} W_1)`

({name}`ContinuousLinearMap.externalProductBlockCompletion`), that is, $`D` becomes
$`\begin{pmatrix} 0 & K^\dagger \\ K & 0 \end{pmatrix}`
({forward}`ContinuousLinearMap.evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add`).
So $`D` is odd for $`\Gamma \otimes \Gamma'`, and its even-to-odd part is $`K`: $`D` maps an even
vector $`w` to the odd vector whose components are $`K` applied to those of $`w`
({forward (full := ContinuousLinearMap.evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add_of_eq_self)}`evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add_of_eq_self`,
in the {name}`ContinuousLinearMap` namespace). This is the identification of the even-to-odd block
of $`D` with the displayed matrix of Atiyah and Singer, whose index, for Fredholm $`A` and $`B`, is
$`\operatorname{index}(A) \cdot \operatorname{index}(B)`
({name}`ContinuousLinearMap.index_externalProductBlockCompletion`).

On a pure tensor $`(x_0, x_1) \otimes (y_0, y_1)` both sides send the even components
$`(x_0 \otimes y_0, x_1 \otimes y_1)` to
$`(A(x_0) \otimes y_0 - x_1 \otimes B^\dagger(y_1), x_0 \otimes B(y_0) + A^\dagger(x_1) \otimes y_1)`,
and the odd components $`(x_1 \otimes y_0, x_0 \otimes y_1)` to
$`(A^\dagger(x_1) \otimes y_0 + x_0 \otimes B^\dagger(y_1), A(x_0) \otimes y_1 - x_1 \otimes B(y_0))`,
the latter being $`K^\dagger = K(A^\dagger, -B)`
({name}`ContinuousLinearMap.adjoint_externalProductBlockCompletion`).

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbol complexes) and §9, pp. 526–530 (the product of two
  elliptic operators).
-/

public section

noncomputable section

open UniformSpace TensorProduct
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]

/-- *The graded tensor sum of two Hermitian dilations is the Hermitian dilation of the external
product block.* Splitting $`(V_0 \oplus V_1) \mathbin{\hat{\otimes}} (W_0 \oplus W_1)` into its even
and odd parts carries $`D_A \otimes 1 + \Gamma \otimes D_B`, for $`\Gamma = 1 \oplus -1`, to
$`\begin{pmatrix} 0 & K^\dagger \\ K & 0 \end{pmatrix}`, where $`K` is the external product block of
{lean}`A` and {lean}`B`. -/
theorem evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add (A : V₀ →L[𝕜] V₁)
    (B : W₀ →L[𝕜] W₁) (w : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) :
    evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁
        (A.hermitianDilation.rTensorCompletion (WithLp 2 (W₀ × W₁)) w +
          mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
            (-ContinuousLinearMap.id 𝕜 V₁)) B.hermitianDilation w) =
      (externalProductBlockCompletion A B).hermitianDilation
        (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ w) := by
  have h := completion_ext
    (l := ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toContinuousLinearEquiv : _ →L[𝕜] _) ∘L
      (A.hermitianDilation.rTensorCompletion (WithLp 2 (W₀ × W₁)) +
        mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
          (-ContinuousLinearMap.id 𝕜 V₁)) B.hermitianDilation))
    (l' := (externalProductBlockCompletion A B).hermitianDilation ∘L
      ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toContinuousLinearEquiv : _ →L[𝕜] _))
    fun x y ↦ by
      refine WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
        (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))) <;>
      simp [externalProductBlockCompletion_apply_coe, Completion.coe_add, Completion.coe_sub,
        Completion.coe_neg, neg_tmul] <;>
      abel
  exact congr($h w)

/-- *The even-to-odd part of the graded tensor sum is the external product block.* The graded tensor
sum $`D_A \otimes 1 + \Gamma \otimes D_B` maps an even vector {lean}`w`, one fixed by the total
grading $`(1 \oplus -1) \otimes (1 \oplus -1)`, to the odd vector whose components in
$`(V_1 \mathbin{\hat{\otimes}} W_0) \oplus (V_0 \mathbin{\hat{\otimes}} W_1)` are the external
product block $`K` of {lean}`A` and {lean}`B` applied to the components of {lean}`w` in
$`(V_0 \mathbin{\hat{\otimes}} W_0) \oplus (V_1 \mathbin{\hat{\otimes}} W_1)`. -/
theorem evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add_of_eq_self
    (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    {w : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))}
    (hw : mapLCompletion
        ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
        ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) w = w) :
    evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁
        (A.hermitianDilation.rTensorCompletion (WithLp 2 (W₀ × W₁)) w +
          mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
            (-ContinuousLinearMap.id 𝕜 V₁)) B.hermitianDilation w) =
      WithLp.toLp 2 (0,
        externalProductBlockCompletion A B (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ w).fst) := by
  rw [evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add, hermitianDilation_apply,
    mapLCompletion_withLpProdMap_id_neg_apply_eq_self_iff.1 hw, map_zero]

end ContinuousLinearMap
