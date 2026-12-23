/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Intersection
import scripts.DocRoles

set_option doc.verso true

/-!
# The external product block of two operators

Let $`A`, a continuous $`\mathbb{k}`-linear map from $`V_0` to $`V_1`, and $`B`, a continuous
$`\mathbb{k}`-linear map from $`W_0` to $`W_1`, be operators between Hilbert spaces. Grade
$`V_0 \oplus V_1` and $`W_0 \oplus W_1` by $`+` on the subscript $`0` and $`-` on the subscript
$`1`, and consider the odd self-adjoint operators
$`D_A = \begin{pmatrix} 0 & A^\dagger \\ A & 0 \end{pmatrix}` and
$`D_B = \begin{pmatrix} 0 & B^\dagger \\ B & 0 \end{pmatrix}`. The graded tensor product
$`D_A \otimes 1 + \Gamma \otimes D_B` is odd for the tensor grading, and its even-to-odd part is the
block operator

$`\begin{pmatrix} A \otimes 1 & -(1 \otimes B^\dagger) \\ 1 \otimes B & A^\dagger \otimes 1 \end{pmatrix} : (V_0 \otimes W_0) \oplus (V_1 \otimes W_1) \to (V_1 \otimes W_0) \oplus (V_0 \otimes W_1)`,

{forward}`ContinuousLinearMap.externalProductBlock` applied to $`A` and $`B`, where $`\otimes` is
the algebraic tensor product $`\otimes_{\mathbb{k}}` with Mathlib's inner product and both sums
carry the Hilbert ($`L^2`) norm. Applied pointwise to two principal symbols, this is the external
product of symbols used for the index of a product of elliptic operators.

The block is the case $`A' = A^\dagger`, $`B' = B^\dagger` of the block with four independent
entries

$`[[A \otimes 1, -(1 \otimes B')], [1 \otimes B, A' \otimes 1]]`,

{forward}`ContinuousLinearMap.externalProductBlockOfEntries` applied to $`A`, $`A'`, $`B` and $`B'`,
which is linear and continuous in the four entries jointly
({forward}`ContinuousLinearMap.externalProductBlockOfEntriesL`). The ties between the entries are
lost when the block is assembled from approximations of two operators $`P`, $`Q` and of their
adjoints $`P^*`, $`Q^*`: for instance the full symbol of the formal adjoint of a pseudodifferential
operator is not the pointwise adjoint of its full symbol.

When the four tensor products are complete, for example when the factors are finite-dimensional, the
adjoint is again such a block,
$`\operatorname{externalProductBlock}(A, B)^\dagger = \operatorname{externalProductBlock}(A^\dagger, -B)`.
The cross terms cancel in
$`\operatorname{externalProductBlock}(A^\dagger, -B) \circ \operatorname{externalProductBlock}(A, B)`,
because $`A \otimes 1` and $`1 \otimes B` commute. So, under the same completeness assumption, the
products with the adjoint are block diagonal:

$`\operatorname{externalProductBlock}(A, B)^\dagger \circ \operatorname{externalProductBlock}(A, B) = (A^\dagger A \otimes 1 + 1 \otimes B^\dagger B) \oplus (A A^\dagger \otimes 1 + 1 \otimes B B^\dagger)`

and similarly for the product in the other order. In particular, if $`A^\dagger A = A A^\dagger = s`
and $`B^\dagger B = B B^\dagger = t` are scalars, both products are the scalar $`s + t`. For the
principal symbols $`\sigma_P(\xi)` and $`\sigma_Q(\eta)` of two operators normalized so that
$`\sigma_P^* \sigma_P = \sigma_P \sigma_P^* = \|\xi\|^2` and likewise for $`\sigma_Q`, the external
product therefore satisfies $`A^* A = A A^* = \|\xi\|^2 + \|\eta\|^2`.

The kernel of the block is computed for arbitrary Hilbert spaces, with no completeness assumption on
the tensor products. Composing with $`\operatorname{externalProductBlock}(A^\dagger, -B)` turns each
block into a positive tensor sum $`A^\dagger A \otimes 1 + 1 \otimes B^\dagger B`, whose kernel is
the common kernel of $`A \otimes 1` and $`1 \otimes B`. Over a field that common kernel is
$`\ker A \otimes \ker B`, so

$`\ker(\operatorname{externalProductBlock}(A, B)) \simeq (\ker A \otimes \ker B) \times (\ker A^\dagger \otimes \ker B^\dagger)`.

The same applied to $`\operatorname{externalProductBlock}(A^\dagger, -B)`, the adjoint when the
tensor products are complete, gives
$`(\ker A^\dagger \otimes \ker B) \times (\ker A \otimes \ker B^\dagger)`. When the four kernels are
finite-dimensional, the difference of the two dimensions is the product
$`(\dim \ker A - \dim \ker A^\dagger)(\dim \ker B - \dim \ker B^\dagger)`. This is the linear
algebra behind the product formula for the index of two elliptic operators $`P` and $`Q`, where it
applies to the restrictions of $`P` and $`Q` to pairs of finite-dimensional eigenspaces of
$`P^\dagger P` and $`Q^\dagger Q`.

## Main declarations

* {forward}`ContinuousLinearMap.externalProductBlockOfEntries`: the block with four independent
  entries, bounded by the sum of the norms of its entries
  ({forward}`ContinuousLinearMap.norm_externalProductBlockOfEntries_le`), and
  {forward}`ContinuousLinearMap.externalProductBlockOfEntriesL`, the same block as a continuous
  linear map of the four entries.
* {forward}`ContinuousLinearMap.externalProductBlock`: the block operator above.
* {forward}`ContinuousLinearMap.adjoint_externalProductBlock`: its adjoint is
  $`\operatorname{externalProductBlock}(A^\dagger, -B)`.
* {forward}`ContinuousLinearMap.externalProductBlock_adjoint_neg_apply_externalProductBlock`: the
  block diagonal form of
  $`\operatorname{externalProductBlock}(A^\dagger, -B) \circ \operatorname{externalProductBlock}(A, B)`.
* {forward}`ContinuousLinearMap.adjoint_externalProductBlock_comp_self_of_eq_smul`,
  {forward}`ContinuousLinearMap.externalProductBlock_comp_adjoint_of_eq_smul` and
  {forward}`ContinuousLinearMap.norm_externalProductBlock_apply_sq_of_eq_smul`: the scalar case.
* {forward}`ContinuousLinearMap.externalProductBlock_apply_eq_zero_iff_mem_range`: the kernel of the
  block is $`(\ker A \otimes \ker B) \oplus (\ker A^\dagger \otimes \ker B^\dagger)`.
* {forward}`ContinuousLinearMap.kerExternalProductBlockEquiv`: the corresponding linear equivalence,
  and {forward}`ContinuousLinearMap.finrank_ker_externalProductBlock` for its dimension. It is built
  from {name}`ContinuousLinearMap.kerEquivProdOfInjective`.
* {forward}`ContinuousLinearMap.kerExternalProductBlockAdjointNegEquiv` and
  {forward}`ContinuousLinearMap.finrank_ker_externalProductBlock_adjoint_neg`: the kernel of the
  formal adjoint $`\operatorname{externalProductBlock}(A^\dagger, -B)` is
  $`(\ker A^\dagger \otimes \ker B) \times (\ker A \otimes \ker B^\dagger)`.
* {forward (full := ContinuousLinearMap.finrank_ker_externalProductBlock_sub_finrank_ker_externalProductBlock_adjoint_neg)}`finrank_ker_externalProductBlock_sub_finrank_ker_externalProductBlock_adjoint_neg`,
  in the {name}`ContinuousLinearMap` namespace: the difference of the kernel dimensions of the block
  and of its formal adjoint is
  $`(\dim \ker A - \dim \ker A^\dagger)(\dim \ker B - \dim \ker B^\dagger)`. The left side is the
  index of the block when the tensor products are complete and the block has closed range; the
  factors on the right are the indices of $`A` and $`B` when these have closed range.
* {forward}`ContinuousLinearMap.injective_externalProductBlock_of_left`,
  {forward}`ContinuousLinearMap.injective_externalProductBlock_of_right`: if $`A` and $`A^\dagger`
  (or $`B` and $`B^\dagger`) are injective, so is the block.
* {forward}`ContinuousLinearMap.isInvertible_externalProductBlock_of_left`,
  {forward}`ContinuousLinearMap.isInvertible_externalProductBlock_of_right`: in finite dimensions
  the block is invertible as soon as one of $`A` and $`B` is.
* {forward}`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply`: rescaling the two
  factors by real scalars $`r` and $`s` gives a block whose pairing with the original block has real
  part
  $`r(\|(A \otimes 1) w_0\|^2 + \|(A^\dagger \otimes 1) w_1\|^2) + s(\|(1 \otimes B) w_0\|^2 + \|(1 \otimes B^\dagger) w_1\|^2)`;
  the cross terms have no real part.
* {forward}`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left`,
  {forward}`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_right`: so
  for $`r, s \ge 0` the rescaled block is positive relative to the block,
  $`0 < \operatorname{re} \langle \operatorname{externalProductBlock}(A, B)(w), \operatorname{externalProductBlock}(r A, s B)(w) \rangle`
  for $`w \ne 0`, as soon as the scalar of one factor that is injective with injective adjoint is
  positive. Applied pointwise to principal symbols, an external product of two elliptic symbols
  whose factors are multiplied by nonnegative scalar cutoffs is positive relative to the uncut
  external product wherever the cutoff of a factor at a nonzero covector is positive.
* {forward}`ContinuousLinearMap.norm_externalProductBlock_le`:
  $`\|\operatorname{externalProductBlock}(A, B)\| \le 2(\|A\| + \|B\|)`. Together with
  {forward}`ContinuousLinearMap.externalProductBlock_add` and
  {forward}`ContinuousLinearMap.externalProductBlock_ofReal_smul`, this makes the block a bounded
  real-linear function of the pair $`(A, B)`. For complex Hilbert spaces it is therefore smooth over
  $`\mathbb{R}` ({forward}`ContinuousLinearMap.contDiff_externalProductBlock`), in particular
  continuous ({forward}`ContinuousLinearMap.continuous_externalProductBlock`).

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbol complexes) and §9 (the product of two elliptic
  operators).
-/

public section

noncomputable section

open scoped TensorProduct InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [NormedAddCommGroup V₁]
  [InnerProductSpace 𝕜 V₁] [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁]

section Entries

/-- The block operator with four independent entries $`A : V_0 \to V_1`, $`A' : V_1 \to V_0`,
$`B : W_0 \to W_1` and $`B' : W_1 \to W_0`,

$`[[A \otimes 1, -(1 \otimes B')], [1 \otimes B, A' \otimes 1]] : (V_0 \otimes W_0) \oplus (V_1 \otimes W_1) \to (V_1 \otimes W_0) \oplus (V_0 \otimes W_1)`

on the Hilbert sums. For $`A' = A^\dagger` and $`B' = B^\dagger` it is the external product block
$`\operatorname{externalProductBlock}(A, B)`. -/
def externalProductBlockOfEntries (A : V₀ →L[𝕜] V₁) (A' : V₁ →L[𝕜] V₀) (B : W₀ →L[𝕜] W₁)
    (B' : W₁ →L[𝕜] W₀) :
    WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁)) →L[𝕜] WithLp 2 ((V₁ ⊗[𝕜] W₀) × (V₀ ⊗[𝕜] W₁)) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.toContinuousLinearMap ∘L
    ((A.rTensor W₀ ∘L fst 𝕜 _ _ - B'.lTensor V₁ ∘L snd 𝕜 _ _).prod
      (B.lTensor V₀ ∘L fst 𝕜 _ _ + A'.rTensor W₁ ∘L snd 𝕜 _ _)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).toContinuousLinearMap

variable (A : V₀ →L[𝕜] V₁) (A' : V₁ →L[𝕜] V₀) (B : W₀ →L[𝕜] W₁) (B' : W₁ →L[𝕜] W₀)

theorem externalProductBlockOfEntries_apply (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    externalProductBlockOfEntries A A' B B' w = WithLp.toLp 2
      (A.rTensor W₀ w.fst - B'.lTensor V₁ w.snd, B.lTensor V₀ w.fst + A'.rTensor W₁ w.snd) :=
  (rfl)

@[simp]
theorem fst_externalProductBlockOfEntries (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    (externalProductBlockOfEntries A A' B B' w).fst =
      A.rTensor W₀ w.fst - B'.lTensor V₁ w.snd :=
  (rfl)

@[simp]
theorem snd_externalProductBlockOfEntries (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    (externalProductBlockOfEntries A A' B B' w).snd =
      B.lTensor V₀ w.fst + A'.rTensor W₁ w.snd :=
  (rfl)

@[simp]
theorem externalProductBlockOfEntries_zero :
    externalProductBlockOfEntries (0 : V₀ →L[𝕜] V₁) (0 : V₁ →L[𝕜] V₀) (0 : W₀ →L[𝕜] W₁)
      (0 : W₁ →L[𝕜] W₀) = 0 := by
  ext w : 1
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

/-- The block with independent entries is additive in the four entries. -/
theorem externalProductBlockOfEntries_add (A₂ : V₀ →L[𝕜] V₁) (A₂' : V₁ →L[𝕜] V₀)
    (B₂ : W₀ →L[𝕜] W₁) (B₂' : W₁ →L[𝕜] W₀) :
    externalProductBlockOfEntries (A + A₂) (A' + A₂') (B + B₂) (B' + B₂') =
      externalProductBlockOfEntries A A' B B' + externalProductBlockOfEntries A₂ A₂' B₂ B₂' := by
  ext w : 1
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_fst, fst_externalProductBlockOfEntries, rTensor_add, lTensor_add,
      add_apply, WithLp.add_fst]
    abel
  · simp only [WithLp.ofLp_snd, snd_externalProductBlockOfEntries, rTensor_add, lTensor_add,
      add_apply, WithLp.add_snd]
    abel

/-- The block with independent entries is homogeneous in the four entries. -/
theorem externalProductBlockOfEntries_smul (c : 𝕜) :
    externalProductBlockOfEntries (c • A) (c • A') (c • B) (c • B') =
      c • externalProductBlockOfEntries A A' B B' := by
  ext w : 1
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [smul_sub]
  · simp [smul_add]

/-- The block with independent entries is bounded by the sum of the norms of its entries. -/
theorem norm_externalProductBlockOfEntries_le :
    ‖externalProductBlockOfEntries A A' B B'‖ ≤ ‖A‖ + ‖A'‖ + ‖B‖ + ‖B'‖ := by
  refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have h₁ := WithLp.norm_fst_le (x := w)
  have h₂ := WithLp.norm_snd_le (x := w)
  have hA : ‖A.rTensor W₀ w.fst‖ ≤ ‖A‖ * ‖w‖ :=
    (le_opNorm_of_le _ h₁).trans (by gcongr; exact norm_rTensor_le _ _)
  have hA' : ‖A'.rTensor W₁ w.snd‖ ≤ ‖A'‖ * ‖w‖ :=
    (le_opNorm_of_le _ h₂).trans (by gcongr; exact norm_rTensor_le _ _)
  have hB : ‖B.lTensor V₀ w.fst‖ ≤ ‖B‖ * ‖w‖ :=
    (le_opNorm_of_le _ h₁).trans (by gcongr; exact norm_lTensor_le _ _)
  have hB' : ‖B'.lTensor V₁ w.snd‖ ≤ ‖B'‖ * ‖w‖ :=
    (le_opNorm_of_le _ h₂).trans (by gcongr; exact norm_lTensor_le _ _)
  have hX : ‖(externalProductBlockOfEntries A A' B B' w).fst‖ ≤ (‖A‖ + ‖B'‖) * ‖w‖ := by
    rw [fst_externalProductBlockOfEntries]
    linarith [norm_sub_le (A.rTensor W₀ w.fst) (B'.lTensor V₁ w.snd)]
  have hY : ‖(externalProductBlockOfEntries A A' B B' w).snd‖ ≤ (‖B‖ + ‖A'‖) * ‖w‖ := by
    rw [snd_externalProductBlockOfEntries]
    linarith [norm_add_le (B.lTensor V₀ w.fst) (A'.rTensor W₁ w.snd)]
  -- The `L²` norm is at most the sum of the norms of the two components.
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (externalProductBlockOfEntries A A' B B' w)
  have hc₁ : 0 ≤ (‖A‖ + ‖B'‖) * ‖w‖ := by positivity
  have hc₂ : 0 ≤ (‖B‖ + ‖A'‖) * ‖w‖ := by positivity
  nlinarith [norm_nonneg (externalProductBlockOfEntries A A' B B' w),
    norm_nonneg (externalProductBlockOfEntries A A' B B' w).fst,
    norm_nonneg (externalProductBlockOfEntries A A' B B' w).snd]

variable (𝕜 V₀ V₁ W₀ W₁) in
/-- The block with independent entries,
$`[[A \otimes 1, -(1 \otimes B')], [1 \otimes B, A' \otimes 1]]`, as a continuous linear map of the
four entries $`((A, A'), (B, B'))`. -/
def externalProductBlockOfEntriesL :
    ((V₀ →L[𝕜] V₁) × (V₁ →L[𝕜] V₀)) × ((W₀ →L[𝕜] W₁) × (W₁ →L[𝕜] W₀)) →L[𝕜]
      WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁)) →L[𝕜] WithLp 2 ((V₁ ⊗[𝕜] W₀) × (V₀ ⊗[𝕜] W₁)) :=
  LinearMap.mkContinuous
    { toFun T := externalProductBlockOfEntries T.1.1 T.1.2 T.2.1 T.2.2
      map_add' _ _ := externalProductBlockOfEntries_add _ _ _ _ _ _ _ _
      map_smul' _ _ := externalProductBlockOfEntries_smul _ _ _ _ _ }
    4 fun T ↦ (norm_externalProductBlockOfEntries_le _ _ _ _).trans (by
      have h₁ := (norm_fst_le T.1).trans (norm_fst_le T)
      have h₂ := (norm_snd_le T.1).trans (norm_fst_le T)
      have h₃ := (norm_fst_le T.2).trans (norm_snd_le T)
      have h₄ := (norm_snd_le T.2).trans (norm_snd_le T)
      linarith)

@[simp]
theorem externalProductBlockOfEntriesL_apply
    (T : ((V₀ →L[𝕜] V₁) × (V₁ →L[𝕜] V₀)) × ((W₀ →L[𝕜] W₁) × (W₁ →L[𝕜] W₀))) :
    externalProductBlockOfEntriesL 𝕜 V₀ V₁ W₀ W₁ T =
      externalProductBlockOfEntries T.1.1 T.1.2 T.2.1 T.2.2 :=
  (rfl)

end Entries

variable [CompleteSpace V₀] [CompleteSpace V₁] [CompleteSpace W₀] [CompleteSpace W₁]

/-- The external product block of {lean}`A : V₀ →L[𝕜] V₁` and {lean}`B : W₀ →L[𝕜] W₁`, the operator

$`\begin{pmatrix} A \otimes 1 & -(1 \otimes B^\dagger) \\ 1 \otimes B & A^\dagger \otimes 1 \end{pmatrix} : (V_0 \otimes W_0) \oplus (V_1 \otimes W_1) \to (V_1 \otimes W_0) \oplus (V_0 \otimes W_1)`

on the Hilbert sums, the block
$`\operatorname{externalProductBlockOfEntries}(A, A^\dagger, B, B^\dagger)`. It is the even-to-odd
part of the graded tensor product $`D_A \otimes 1 + \Gamma \otimes D_B` of
$`D_A = \begin{pmatrix} 0 & A^\dagger \\ A & 0 \end{pmatrix}` and
$`D_B = \begin{pmatrix} 0 & B^\dagger \\ B & 0 \end{pmatrix}`. -/
def externalProductBlock (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁) :
    WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁)) →L[𝕜] WithLp 2 ((V₁ ⊗[𝕜] W₀) × (V₀ ⊗[𝕜] W₁)) :=
  externalProductBlockOfEntries A A.adjoint B B.adjoint

/-- *The external product block is the block of adjoint entries.* -/
@[simp]
theorem externalProductBlockOfEntries_adjoint_adjoint (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁) :
    externalProductBlockOfEntries A A.adjoint B B.adjoint = externalProductBlock A B :=
  (rfl)

theorem externalProductBlock_apply (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    externalProductBlock A B w = WithLp.toLp 2
      (A.rTensor W₀ w.fst - B.adjoint.lTensor V₁ w.snd,
        B.lTensor V₀ w.fst + A.adjoint.rTensor W₁ w.snd) :=
  (rfl)

@[simp]
theorem fst_externalProductBlock (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    (externalProductBlock A B w).fst = A.rTensor W₀ w.fst - B.adjoint.lTensor V₁ w.snd :=
  (rfl)

@[simp]
theorem snd_externalProductBlock (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    (externalProductBlock A B w).snd = B.lTensor V₀ w.fst + A.adjoint.rTensor W₁ w.snd :=
  (rfl)

@[simp]
theorem externalProductBlock_zero_zero :
    externalProductBlock (0 : V₀ →L[𝕜] V₁) (0 : W₀ →L[𝕜] W₁) = 0 := by
  rw [externalProductBlock, map_zero, map_zero, externalProductBlockOfEntries_zero]

/-- The external product block is additive in the pair $`(A, B)`. -/
theorem externalProductBlock_add (A A' : V₀ →L[𝕜] V₁) (B B' : W₀ →L[𝕜] W₁) :
    externalProductBlock (A + A') (B + B') =
      externalProductBlock A B + externalProductBlock A' B' := by
  simp only [externalProductBlock, map_add, externalProductBlockOfEntries_add]

/-- The external product block is subtractive in the pair $`(A, B)`. -/
theorem externalProductBlock_sub (A A' : V₀ →L[𝕜] V₁) (B B' : W₀ →L[𝕜] W₁) :
    externalProductBlock (A - A') (B - B') =
      externalProductBlock A B - externalProductBlock A' B' := by
  rw [eq_sub_iff_add_eq, ← externalProductBlock_add, sub_add_cancel, sub_add_cancel]

/-- The external product block is homogeneous in the pair $`(A, B)` for real scalars, written in
{lean}`𝕜`. It is not {lean}`𝕜`-homogeneous, since the adjoint is conjugate linear. -/
theorem externalProductBlock_ofReal_smul (r : ℝ) (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁) :
    externalProductBlock ((r : 𝕜) • A) ((r : 𝕜) • B) = (r : 𝕜) • externalProductBlock A B := by
  simp only [externalProductBlock, adjoint_ofReal_smul, externalProductBlockOfEntries_smul]

/-- The external product block is bounded by $`2 (\|A\| + \|B\|)`. Together with
{name}`externalProductBlock_add`, this makes it continuous in $`(A, B)`. -/
theorem norm_externalProductBlock_le (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁) :
    ‖externalProductBlock A B‖ ≤ 2 * (‖A‖ + ‖B‖) :=
  (norm_externalProductBlockOfEntries_le A A.adjoint B B.adjoint).trans_eq (by
    rw [adjoint.norm_map, adjoint.norm_map]
    ring)

/-- The cross terms cancel:
$`\operatorname{externalProductBlock}(A^\dagger, -B) \circ \operatorname{externalProductBlock}(A, B)`
is the block diagonal operator
$`(A^\dagger A \otimes 1 + 1 \otimes B^\dagger B) \oplus (A A^\dagger \otimes 1 + 1 \otimes B B^\dagger)`.
-/
theorem externalProductBlock_adjoint_neg_apply_externalProductBlock (A : V₀ →L[𝕜] V₁)
    (B : W₀ →L[𝕜] W₁) (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    externalProductBlock A.adjoint (-B) (externalProductBlock A B w) = WithLp.toLp 2
      ((A.adjoint ∘L A).rTensor W₀ w.fst + (B.adjoint ∘L B).lTensor V₀ w.fst,
        (A ∘L A.adjoint).rTensor W₁ w.snd + (B ∘L B.adjoint).lTensor V₁ w.snd) := by
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_fst, fst_externalProductBlock, snd_externalProductBlock, map_neg,
      map_sub, map_add, lTensor_neg, neg_apply, rTensor_comp, lTensor_comp, comp_apply,
      rTensor_lTensor_apply_comm A.adjoint B.adjoint]
    abel
  · simp only [WithLp.ofLp_snd, fst_externalProductBlock, snd_externalProductBlock, map_sub,
      map_add, lTensor_neg, neg_apply, adjoint_adjoint, rTensor_comp, lTensor_comp, comp_apply,
      rTensor_lTensor_apply_comm A B]
    abel

section Kernel

/-- The external product block vanishes at {lean}`w` exactly when $`A \otimes 1` and $`1 \otimes B`
kill its even component and $`A^\dagger \otimes 1` and $`1 \otimes B^\dagger` kill its odd
component. -/
theorem externalProductBlock_apply_eq_zero_iff (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    externalProductBlock A B w = 0 ↔
      (A.rTensor W₀ w.fst = 0 ∧ B.lTensor V₀ w.fst = 0) ∧
        A.adjoint.rTensor W₁ w.snd = 0 ∧ B.adjoint.lTensor V₁ w.snd = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ ↦ ?_⟩
  · -- The formal adjoint `externalProductBlock A† (-B)` turns both blocks into positive
    -- tensor sums.
    have hw := externalProductBlock_adjoint_neg_apply_externalProductBlock A B w
    rw [h, map_zero, eq_comm, WithLp.toLp_eq_zero, Prod.mk_eq_zero] at hw
    refine ⟨(rTensor_adjoint_comp_self_apply_add_lTensor_adjoint_comp_self_apply_eq_zero_iff
      A B _).mp hw.1, ?_⟩
    have hsnd := rTensor_adjoint_comp_self_apply_add_lTensor_adjoint_comp_self_apply_eq_zero_iff
      A.adjoint B.adjoint w.snd
    rw [adjoint_adjoint, adjoint_adjoint] at hsnd
    exact hsnd.mp hw.2
  · exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [h₁, h₄]) (by simp [h₂, h₃])

/-- The kernel of the external product block is
$`(\ker A \otimes \ker B) \oplus (\ker A^\dagger \otimes \ker B^\dagger)`: its even component lies
in the image of $`\ker A \otimes \ker B` and its odd component in that of
$`\ker A^\dagger \otimes \ker B^\dagger`. -/
theorem externalProductBlock_apply_eq_zero_iff_mem_range (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    externalProductBlock A B w = 0 ↔
      w.fst ∈ LinearMap.range (TensorProduct.map A.ker.subtype B.ker.subtype) ∧
        w.snd ∈
          LinearMap.range (TensorProduct.map A.adjoint.ker.subtype B.adjoint.ker.subtype) := by
  rw [externalProductBlock_apply_eq_zero_iff,
    ← LinearMap.ker_rTensor_inf_ker_lTensor (A : V₀ →ₗ[𝕜] V₁) (B : W₀ →ₗ[𝕜] W₁),
    ← LinearMap.ker_rTensor_inf_ker_lTensor (A.adjoint : V₁ →ₗ[𝕜] V₀) (B.adjoint : W₁ →ₗ[𝕜] W₀)]
  simp

/-- The kernel of the external product block, identified with
$`(\ker A \otimes \ker B) \times (\ker A^\dagger \otimes \ker B^\dagger)` through the inclusions of
the kernels ({forward}`ContinuousLinearMap.coe_kerExternalProductBlockEquiv_symm_apply`). -/
noncomputable def kerExternalProductBlockEquiv (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁) :
    (externalProductBlock A B).ker ≃ₗ[𝕜]
      (A.ker ⊗[𝕜] B.ker) × (A.adjoint.ker ⊗[𝕜] B.adjoint.ker) :=
  kerEquivProdOfInjective _
    (TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _)
      (Submodule.injective_subtype _))
    (TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _)
      (Submodule.injective_subtype _))
    (externalProductBlock_apply_eq_zero_iff_mem_range A B)

/-- {name}`kerExternalProductBlockEquiv` sends a pair of tensors of kernel vectors to the pair of
the corresponding tensors in the source of the external product block. -/
@[simp]
theorem coe_kerExternalProductBlockEquiv_symm_apply (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    (p : (A.ker ⊗[𝕜] B.ker) × (A.adjoint.ker ⊗[𝕜] B.adjoint.ker)) :
    ((kerExternalProductBlockEquiv A B).symm p : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) =
      WithLp.toLp 2 (TensorProduct.map A.ker.subtype B.ker.subtype p.1,
        TensorProduct.map A.adjoint.ker.subtype B.adjoint.ker.subtype p.2) := by
  simp [kerExternalProductBlockEquiv]

/-- {name}`kerExternalProductBlockEquiv` sends a kernel vector to the tensor of kernel vectors whose
inclusion is its first component. -/
@[simp]
theorem map_subtype_kerExternalProductBlockEquiv_apply_fst (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    (w : (externalProductBlock A B).ker) :
    TensorProduct.map A.ker.subtype B.ker.subtype (kerExternalProductBlockEquiv A B w).1 =
      (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))).fst := by
  obtain ⟨p, rfl⟩ := (kerExternalProductBlockEquiv A B).symm.surjective w
  simp

/-- {name}`kerExternalProductBlockEquiv` sends a kernel vector to the tensor of kernel vectors whose
inclusion is its second component. -/
@[simp]
theorem map_subtype_kerExternalProductBlockEquiv_apply_snd (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    (w : (externalProductBlock A B).ker) :
    TensorProduct.map A.adjoint.ker.subtype B.adjoint.ker.subtype
        (kerExternalProductBlockEquiv A B w).2 =
      (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))).snd := by
  obtain ⟨p, rfl⟩ := (kerExternalProductBlockEquiv A B).symm.surjective w
  simp

/-- The dimension of the kernel of the external product block is
$`\dim \ker A \cdot \dim \ker B + \dim \ker A^\dagger \cdot \dim \ker B^\dagger`. -/
theorem finrank_ker_externalProductBlock (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    [FiniteDimensional 𝕜 A.ker] [FiniteDimensional 𝕜 B.ker] [FiniteDimensional 𝕜 A.adjoint.ker]
    [FiniteDimensional 𝕜 B.adjoint.ker] :
    Module.finrank 𝕜 (externalProductBlock A B).ker =
      Module.finrank 𝕜 A.ker * Module.finrank 𝕜 B.ker +
        Module.finrank 𝕜 A.adjoint.ker * Module.finrank 𝕜 B.adjoint.ker := by
  rw [(kerExternalProductBlockEquiv A B).finrank_eq, Module.finrank_prod,
    Module.finrank_tensorProduct, Module.finrank_tensorProduct]

/-- The kernel of the formal adjoint $`\operatorname{externalProductBlock}(A^\dagger, -B)` of the
external product block, identified with
$`(\ker A^\dagger \otimes \ker B) \times (\ker A \otimes \ker B^\dagger)` through the inclusions of
the kernels ({forward}`ContinuousLinearMap.coe_kerExternalProductBlockAdjointNegEquiv_symm_apply`).
-/
noncomputable def kerExternalProductBlockAdjointNegEquiv (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁) :
    (externalProductBlock A.adjoint (-B)).ker ≃ₗ[𝕜]
      (A.adjoint.ker ⊗[𝕜] B.ker) × (A.ker ⊗[𝕜] B.adjoint.ker) :=
  kerExternalProductBlockEquiv A.adjoint (-B) ≪≫ₗ
    ((TensorProduct.congr (.refl 𝕜 _) (.ofEq _ _ (by ext; simp))).prodCongr
      (TensorProduct.congr (.ofEq _ _ (by rw [adjoint_adjoint])) (.ofEq _ _ (by ext; simp))))

/-- {name}`kerExternalProductBlockAdjointNegEquiv` sends a pair of tensors of kernel vectors to the
pair of the corresponding tensors in the source of
$`\operatorname{externalProductBlock}(A^\dagger, -B)`. -/
@[simp]
theorem coe_kerExternalProductBlockAdjointNegEquiv_symm_apply (A : V₀ →L[𝕜] V₁)
    (B : W₀ →L[𝕜] W₁) (p : (A.adjoint.ker ⊗[𝕜] B.ker) × (A.ker ⊗[𝕜] B.adjoint.ker)) :
    ((kerExternalProductBlockAdjointNegEquiv A B).symm p :
        WithLp 2 ((V₁ ⊗[𝕜] W₀) × (V₀ ⊗[𝕜] W₁))) =
      WithLp.toLp 2 (TensorProduct.map A.adjoint.ker.subtype B.ker.subtype p.1,
        TensorProduct.map A.ker.subtype B.adjoint.ker.subtype p.2) := by
  simp only [kerExternalProductBlockAdjointNegEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
    coe_kerExternalProductBlockEquiv_symm_apply, TensorProduct.congr_symm]
  simp only [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_congr, TensorProduct.map_map,
    LinearEquiv.ofEq_symm, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, LinearMap.comp_id,
    Submodule.subtype_comp_ofEq]

/-- {name}`kerExternalProductBlockAdjointNegEquiv` sends a kernel vector to the tensor of kernel
vectors whose inclusion is its first component. -/
@[simp]
theorem map_subtype_kerExternalProductBlockAdjointNegEquiv_apply_fst (A : V₀ →L[𝕜] V₁)
    (B : W₀ →L[𝕜] W₁) (w : (externalProductBlock A.adjoint (-B)).ker) :
    TensorProduct.map A.adjoint.ker.subtype B.ker.subtype
        (kerExternalProductBlockAdjointNegEquiv A B w).1 =
      (w : WithLp 2 ((V₁ ⊗[𝕜] W₀) × (V₀ ⊗[𝕜] W₁))).fst := by
  conv_rhs => rw [← (kerExternalProductBlockAdjointNegEquiv A B).symm_apply_apply w,
    coe_kerExternalProductBlockAdjointNegEquiv_symm_apply, WithLp.toLp_fst]

/-- {name}`kerExternalProductBlockAdjointNegEquiv` sends a kernel vector to the tensor of kernel
vectors whose inclusion is its second component. -/
@[simp]
theorem map_subtype_kerExternalProductBlockAdjointNegEquiv_apply_snd (A : V₀ →L[𝕜] V₁)
    (B : W₀ →L[𝕜] W₁) (w : (externalProductBlock A.adjoint (-B)).ker) :
    TensorProduct.map A.ker.subtype B.adjoint.ker.subtype
        (kerExternalProductBlockAdjointNegEquiv A B w).2 =
      (w : WithLp 2 ((V₁ ⊗[𝕜] W₀) × (V₀ ⊗[𝕜] W₁))).snd := by
  conv_rhs => rw [← (kerExternalProductBlockAdjointNegEquiv A B).symm_apply_apply w,
    coe_kerExternalProductBlockAdjointNegEquiv_symm_apply, WithLp.toLp_snd]

/-- The dimension of the kernel of the formal adjoint
$`\operatorname{externalProductBlock}(A^\dagger, -B)` of the external product block is
$`\dim \ker A^\dagger \cdot \dim \ker B + \dim \ker A \cdot \dim \ker B^\dagger`. -/
theorem finrank_ker_externalProductBlock_adjoint_neg (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    [FiniteDimensional 𝕜 A.ker] [FiniteDimensional 𝕜 B.ker] [FiniteDimensional 𝕜 A.adjoint.ker]
    [FiniteDimensional 𝕜 B.adjoint.ker] :
    Module.finrank 𝕜 (externalProductBlock A.adjoint (-B)).ker =
      Module.finrank 𝕜 A.adjoint.ker * Module.finrank 𝕜 B.ker +
        Module.finrank 𝕜 A.ker * Module.finrank 𝕜 B.adjoint.ker := by
  rw [(kerExternalProductBlockAdjointNegEquiv A B).finrank_eq, Module.finrank_prod,
    Module.finrank_tensorProduct, Module.finrank_tensorProduct]

/-- *Kernel-dimension form of the product index formula.* The kernels of the external product block
and of its formal adjoint $`\operatorname{externalProductBlock}(A^\dagger, -B)` have dimensions
whose difference is the product of $`\dim \ker A - \dim \ker A^\dagger` and
$`\dim \ker B - \dim \ker B^\dagger`. When the tensor products are complete, this formal adjoint is
the adjoint ({forward}`ContinuousLinearMap.adjoint_externalProductBlock`); if moreover the block has
closed range, its adjoint's kernel is
$`(\operatorname{range} D)^\perp \cong \operatorname{coker} D`, and the left side is the index of
$`D = \operatorname{externalProductBlock}(A, B)`. -/
theorem finrank_ker_externalProductBlock_sub_finrank_ker_externalProductBlock_adjoint_neg
    (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    [FiniteDimensional 𝕜 A.ker] [FiniteDimensional 𝕜 B.ker] [FiniteDimensional 𝕜 A.adjoint.ker]
    [FiniteDimensional 𝕜 B.adjoint.ker] :
    (Module.finrank 𝕜 (externalProductBlock A B).ker : ℤ) -
        Module.finrank 𝕜 (externalProductBlock A.adjoint (-B)).ker =
      ((Module.finrank 𝕜 A.ker : ℤ) - Module.finrank 𝕜 A.adjoint.ker) *
        ((Module.finrank 𝕜 B.ker : ℤ) - Module.finrank 𝕜 B.adjoint.ker) := by
  rw [finrank_ker_externalProductBlock, finrank_ker_externalProductBlock_adjoint_neg]
  push_cast
  ring

end Kernel

section Invertible

open Function

/-- If {lean}`A` and $`A^\dagger` are injective, then the external product block of {lean}`A` and
any {lean}`B` is injective: a vector it kills has its even component killed by $`A \otimes 1` and
its odd component killed by $`A^\dagger \otimes 1`
({name}`ContinuousLinearMap.externalProductBlock_apply_eq_zero_iff`), and tensoring with a vector
space preserves injectivity. -/
theorem injective_externalProductBlock_of_left {A : V₀ →L[𝕜] V₁} (hA : Injective A)
    (hA' : Injective A.adjoint) (B : W₀ →L[𝕜] W₁) : Injective (externalProductBlock A B) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  obtain ⟨⟨h₁, -⟩, h₂, -⟩ := (externalProductBlock_apply_eq_zero_iff A B w).1 hw
  rw [rTensor_apply] at h₁ h₂
  have hfst := Module.Flat.rTensor_preserves_injective_linearMap (M := W₀)
    (A : V₀ →ₗ[𝕜] V₁) hA (h₁.trans (map_zero _).symm)
  have hsnd := Module.Flat.rTensor_preserves_injective_linearMap (M := W₁)
    (A.adjoint : V₁ →ₗ[𝕜] V₀) hA' (h₂.trans (map_zero _).symm)
  exact WithLp.ofLp_injective 2 <| Prod.ext hfst hsnd

/-- If {lean}`B` and $`B^\dagger` are injective, then the external product block of any {lean}`A`
and {lean}`B` is injective: a vector it kills has its even component killed by $`1 \otimes B` and
its odd component killed by $`1 \otimes B^\dagger`. -/
theorem injective_externalProductBlock_of_right {B : W₀ →L[𝕜] W₁} (hB : Injective B)
    (hB' : Injective B.adjoint) (A : V₀ →L[𝕜] V₁) : Injective (externalProductBlock A B) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  obtain ⟨⟨-, h₁⟩, -, h₂⟩ := (externalProductBlock_apply_eq_zero_iff A B w).1 hw
  rw [lTensor_apply] at h₁ h₂
  have hfst := Module.Flat.lTensor_preserves_injective_linearMap (M := V₀)
    (B : W₀ →ₗ[𝕜] W₁) hB (h₁.trans (map_zero _).symm)
  have hsnd := Module.Flat.lTensor_preserves_injective_linearMap (M := V₁)
    (B.adjoint : W₁ →ₗ[𝕜] W₀) hB' (h₂.trans (map_zero _).symm)
  exact WithLp.ofLp_injective 2 <| Prod.ext hfst hsnd

variable [FiniteDimensional 𝕜 V₀] [FiniteDimensional 𝕜 V₁] [FiniteDimensional 𝕜 W₀]
  [FiniteDimensional 𝕜 W₁]

/-- In finite dimensions, an injective external product block is invertible as soon as
$`\dim V_0 = \dim V_1` or $`\dim W_0 = \dim W_1`: either equality makes the dimensions
$`\dim V_0 \dim W_0 + \dim V_1 \dim W_1` of its source and $`\dim V_1 \dim W_0 + \dim V_0 \dim W_1`
of its target equal. -/
private theorem isInvertible_externalProductBlock_of_injective {A : V₀ →L[𝕜] V₁}
    {B : W₀ →L[𝕜] W₁} (h : Injective (externalProductBlock A B))
    (hdim : Module.finrank 𝕜 V₀ = Module.finrank 𝕜 V₁ ∨
      Module.finrank 𝕜 W₀ = Module.finrank 𝕜 W₁) :
    (externalProductBlock A B).IsInvertible := by
  refine (isInvertible_iff_injective_of_finrank_eq ?_).2 h
  rw [(WithLp.linearEquiv 2 𝕜 _).finrank_eq, (WithLp.linearEquiv 2 𝕜 _).finrank_eq,
    Module.finrank_prod, Module.finrank_prod, Module.finrank_tensorProduct,
    Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_tensorProduct]
  rcases hdim with h | h
  · rw [h]
  · rw [h, add_comm]

/-- In finite dimensions, the external product block of an invertible {lean}`A` and an arbitrary
{lean}`B` is invertible. Applied pointwise to two principal symbols, this is why the external
product of an elliptic symbol with any symbol is invertible wherever the first factor is. -/
theorem isInvertible_externalProductBlock_of_left {A : V₀ →L[𝕜] V₁} (hA : A.IsInvertible)
    (B : W₀ →L[𝕜] W₁) : (externalProductBlock A B).IsInvertible := by
  obtain ⟨e, -⟩ := id hA
  exact isInvertible_externalProductBlock_of_injective
    (injective_externalProductBlock_of_left hA.injective hA.adjoint.injective B)
    (.inl e.toLinearEquiv.finrank_eq)

/-- In finite dimensions, the external product block of an arbitrary {lean}`A` and an invertible
{lean}`B` is invertible. -/
theorem isInvertible_externalProductBlock_of_right {B : W₀ →L[𝕜] W₁} (hB : B.IsInvertible)
    (A : V₀ →L[𝕜] V₁) : (externalProductBlock A B).IsInvertible := by
  obtain ⟨e, -⟩ := id hB
  exact isInvertible_externalProductBlock_of_injective
    (injective_externalProductBlock_of_right hB.injective hB.adjoint.injective A)
    (.inr e.toLinearEquiv.finrank_eq)

end Invertible

section Positivity

open Function

/-- *Rescaling the two factors of an external product block.* For real {lean}`r` and {lean}`s`, the
real part of
$`\langle \operatorname{externalProductBlock}(A, B)(w), \operatorname{externalProductBlock}(r A, s B)(w) \rangle`
is

$`r(\|(A \otimes 1) w_0\|^2 + \|(A^\dagger \otimes 1) w_1\|^2) + s(\|(1 \otimes B) w_0\|^2 + \|(1 \otimes B^\dagger) w_1\|^2)`.

Up to conjugation, every cross term is the inner product $`z` of $`(A \otimes 1) w_0` and
$`(1 \otimes B^\dagger) w_1`, because $`A \otimes 1` and $`1 \otimes B` commute, and together they
contribute the purely imaginary $`(r - s)(z - \operatorname{conj}(z))`. The tensor products need not
be complete.
-/
theorem re_inner_externalProductBlock_ofReal_smul_apply
    (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁) (r s : ℝ)
    (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    RCLike.re ⟪externalProductBlock A B w,
        externalProductBlock ((r : 𝕜) • A) ((s : 𝕜) • B) w⟫_𝕜 =
      r * (‖A.rTensor W₀ w.fst‖ ^ 2 + ‖A.adjoint.rTensor W₁ w.snd‖ ^ 2) +
        s * (‖B.lTensor V₀ w.fst‖ ^ 2 + ‖B.adjoint.lTensor V₁ w.snd‖ ^ 2) := by
  have hz : ⟪A.rTensor W₀ w.fst, B.adjoint.lTensor V₁ w.snd⟫_𝕜 =
      ⟪B.lTensor V₀ w.fst, A.adjoint.rTensor W₁ w.snd⟫_𝕜 := by
    rw [lTensor_adjoint_inner_right, rTensor_adjoint_inner_right,
      rTensor_lTensor_apply_comm A B]
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, fst_externalProductBlock,
    snd_externalProductBlock, adjoint_ofReal_smul, rTensor_smul, lTensor_smul, smul_apply,
    inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, map_add, map_sub, RCLike.re_ofReal_mul, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]
  rw [inner_re_symm (𝕜 := 𝕜) (B.adjoint.lTensor V₁ w.snd), hz,
    inner_re_symm (𝕜 := 𝕜) (A.adjoint.rTensor W₁ w.snd)]
  ring

/-- *Rescaled blocks are positive relative to the block, from the left factor.* If {lean}`A` and
$`A^\dagger` are injective, $`r > 0` and $`s \ge 0`, then
$`0 < \operatorname{re} \langle \operatorname{externalProductBlock}(A, B)(w), \operatorname{externalProductBlock}(r A, s B)(w) \rangle`
for every $`w \ne 0`. The scalars may vanish elsewhere: only the factor whose scalar is positive
needs to be injective. -/
theorem re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left
    {A : V₀ →L[𝕜] V₁} (hA : Injective A) (hA' : Injective A.adjoint) (B : W₀ →L[𝕜] W₁)
    {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) {w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))}
    (hw : w ≠ 0) :
    0 < RCLike.re ⟪externalProductBlock A B w,
      externalProductBlock ((r : 𝕜) • A) ((s : 𝕜) • B) w⟫_𝕜 := by
  have hpos : 0 < ‖A.rTensor W₀ w.fst‖ ^ 2 + ‖A.adjoint.rTensor W₁ w.snd‖ ^ 2 := by
    -- Otherwise `w` lies in the kernel of the injective block of `A` and `0`.
    refine lt_of_le_of_ne (by positivity) fun h ↦ hw <|
      injective_externalProductBlock_of_left hA hA' (0 : W₀ →L[𝕜] W₁) ?_
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h.symm
    rw [sq_eq_zero_iff, norm_eq_zero] at h₁ h₂
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [h₁]) (by simp [h₂])
  rw [re_inner_externalProductBlock_ofReal_smul_apply]
  positivity

/-- *Rescaled blocks are positive relative to the block, from the right factor.* If {lean}`B` and
$`B^\dagger` are injective, $`r \ge 0` and $`s > 0`, then
$`0 < \operatorname{re} \langle \operatorname{externalProductBlock}(A, B)(w), \operatorname{externalProductBlock}(r A, s B)(w) \rangle`
for every $`w \ne 0`. -/
theorem re_inner_externalProductBlock_ofReal_smul_apply_pos_of_right
    {B : W₀ →L[𝕜] W₁} (hB : Injective B) (hB' : Injective B.adjoint) (A : V₀ →L[𝕜] V₁)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) {w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))}
    (hw : w ≠ 0) :
    0 < RCLike.re ⟪externalProductBlock A B w,
      externalProductBlock ((r : 𝕜) • A) ((s : 𝕜) • B) w⟫_𝕜 := by
  have hpos : 0 < ‖B.lTensor V₀ w.fst‖ ^ 2 + ‖B.adjoint.lTensor V₁ w.snd‖ ^ 2 := by
    -- Otherwise `w` lies in the kernel of the injective block of `0` and `B`.
    refine lt_of_le_of_ne (by positivity) fun h ↦ hw <|
      injective_externalProductBlock_of_right hB hB' (0 : V₀ →L[𝕜] V₁) ?_
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h.symm
    rw [sq_eq_zero_iff, norm_eq_zero] at h₁ h₂
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [h₂]) (by simp [h₁])
  rw [re_inner_externalProductBlock_ofReal_smul_apply]
  positivity

end Positivity

section Adjoint

variable [CompleteSpace (V₀ ⊗[𝕜] W₀)] [CompleteSpace (V₁ ⊗[𝕜] W₁)]
  [CompleteSpace (V₁ ⊗[𝕜] W₀)] [CompleteSpace (V₀ ⊗[𝕜] W₁)]

/-- The adjoint of an external product block is the external product block of $`A^\dagger` and
$`-B`, that is
$`\begin{pmatrix} A^\dagger \otimes 1 & 1 \otimes B^\dagger \\ -(1 \otimes B) & A \otimes 1 \end{pmatrix}`.
-/
@[simp]
theorem adjoint_externalProductBlock (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁) :
    (externalProductBlock A B).adjoint = externalProductBlock A.adjoint (-B) := by
  refine (eq_adjoint_iff _ _ |>.2 fun x y ↦ ?_).symm
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    fst_externalProductBlock, snd_externalProductBlock, map_neg, adjoint_adjoint,
    lTensor_neg, neg_apply, inner_add_left, inner_sub_left, inner_neg_left, inner_add_right,
    inner_sub_right, ← adjoint_rTensor, ← adjoint_lTensor, adjoint_inner_left,
    adjoint_inner_right]
  ring

/-- With $`T = \operatorname{externalProductBlock}(A, B)`, the composite $`T^\dagger \circ T`
is block diagonal, with blocks $`A^\dagger A \otimes 1 + 1 \otimes B^\dagger B` and
$`A A^\dagger \otimes 1 + 1 \otimes B B^\dagger`. -/
theorem adjoint_externalProductBlock_apply_externalProductBlock (A : V₀ →L[𝕜] V₁)
    (B : W₀ →L[𝕜] W₁) (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    (externalProductBlock A B).adjoint (externalProductBlock A B w) = WithLp.toLp 2
      ((A.adjoint ∘L A).rTensor W₀ w.fst + (B.adjoint ∘L B).lTensor V₀ w.fst,
        (A ∘L A.adjoint).rTensor W₁ w.snd + (B ∘L B.adjoint).lTensor V₁ w.snd) := by
  rw [adjoint_externalProductBlock, externalProductBlock_adjoint_neg_apply_externalProductBlock]

/-- With $`T = \operatorname{externalProductBlock}(A, B)`, the composite $`T \circ T^\dagger`
is block diagonal, with blocks $`A A^\dagger \otimes 1 + 1 \otimes B^\dagger B` and
$`A^\dagger A \otimes 1 + 1 \otimes B B^\dagger`. -/
theorem externalProductBlock_apply_adjoint_externalProductBlock (A : V₀ →L[𝕜] V₁)
    (B : W₀ →L[𝕜] W₁) (w : WithLp 2 ((V₁ ⊗[𝕜] W₀) × (V₀ ⊗[𝕜] W₁))) :
    externalProductBlock A B ((externalProductBlock A B).adjoint w) = WithLp.toLp 2
      ((A ∘L A.adjoint).rTensor W₀ w.fst + (B.adjoint ∘L B).lTensor V₁ w.fst,
        (A.adjoint ∘L A).rTensor W₁ w.snd + (B ∘L B.adjoint).lTensor V₀ w.snd) := by
  have h := externalProductBlock_adjoint_neg_apply_externalProductBlock A.adjoint (-B) w
  simp only [adjoint_adjoint, neg_neg, map_neg, comp_neg, neg_comp, neg_neg] at h
  rw [adjoint_externalProductBlock, h]

variable {A : V₀ →L[𝕜] V₁} {B : W₀ →L[𝕜] W₁}

/-- If $`A^\dagger A = A A^\dagger = s` and $`B^\dagger B = B B^\dagger = t` are scalars, then
$`\operatorname{externalProductBlock}(A, B)^\dagger \circ \operatorname{externalProductBlock}(A, B) = s + t`.
-/
theorem adjoint_externalProductBlock_comp_self_of_eq_smul {s t : 𝕜}
    (hA : A.adjoint ∘L A = s • 1) (hA' : A ∘L A.adjoint = s • 1)
    (hB : B.adjoint ∘L B = t • 1) (hB' : B ∘L B.adjoint = t • 1) :
    (externalProductBlock A B).adjoint ∘L externalProductBlock A B = (s + t) • 1 := by
  ext w : 1
  rw [comp_apply, adjoint_externalProductBlock_apply_externalProductBlock, hA, hA', hB, hB']
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [add_smul]) (by simp [add_smul])

/-- If $`A^\dagger A = A A^\dagger = s` and $`B^\dagger B = B B^\dagger = t` are scalars, then
$`\operatorname{externalProductBlock}(A, B) \circ \operatorname{externalProductBlock}(A, B)^\dagger = s + t`.
-/
theorem externalProductBlock_comp_adjoint_of_eq_smul {s t : 𝕜}
    (hA : A.adjoint ∘L A = s • 1) (hA' : A ∘L A.adjoint = s • 1)
    (hB : B.adjoint ∘L B = t • 1) (hB' : B ∘L B.adjoint = t • 1) :
    externalProductBlock A B ∘L (externalProductBlock A B).adjoint = (s + t) • 1 := by
  ext w : 1
  rw [comp_apply, externalProductBlock_apply_adjoint_externalProductBlock, hA, hA', hB, hB']
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [add_smul]) (by simp [add_smul])

/-- If $`A^\dagger A = A A^\dagger = s` and $`B^\dagger B = B B^\dagger = t` for real scalars
{lean}`s` and {lean}`t`, the external product block multiplies norms squared by $`s + t`. -/
theorem norm_externalProductBlock_apply_sq_of_eq_smul {s t : ℝ}
    (hA : A.adjoint ∘L A = (s : 𝕜) • 1) (hA' : A ∘L A.adjoint = (s : 𝕜) • 1)
    (hB : B.adjoint ∘L B = (t : 𝕜) • 1) (hB' : B ∘L B.adjoint = (t : 𝕜) • 1)
    (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    ‖externalProductBlock A B w‖ ^ 2 = (s + t) * ‖w‖ ^ 2 :=
  norm_apply_sq_of_adjoint_comp_eq_smul (by
    rw [adjoint_externalProductBlock_comp_self_of_eq_smul hA hA' hB hB', RCLike.ofReal_add]) w

/-- If $`A^\dagger A = A A^\dagger = s` and $`B^\dagger B = B B^\dagger = t` for real scalars
{lean}`s` and {lean}`t`, the adjoint of the external product block multiplies norms squared by
$`s + t`. -/
theorem norm_adjoint_externalProductBlock_apply_sq_of_eq_smul {s t : ℝ}
    (hA : A.adjoint ∘L A = (s : 𝕜) • 1) (hA' : A ∘L A.adjoint = (s : 𝕜) • 1)
    (hB : B.adjoint ∘L B = (t : 𝕜) • 1) (hB' : B ∘L B.adjoint = (t : 𝕜) • 1)
    (w : WithLp 2 ((V₁ ⊗[𝕜] W₀) × (V₀ ⊗[𝕜] W₁))) :
    ‖(externalProductBlock A B).adjoint w‖ ^ 2 = (s + t) * ‖w‖ ^ 2 :=
  norm_apply_sq_of_adjoint_comp_eq_smul (by
    rw [adjoint_adjoint, externalProductBlock_comp_adjoint_of_eq_smul hA hA' hB hB',
      RCLike.ofReal_add]) w

end Adjoint

section Complex

variable {V₀ V₁ W₀ W₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁] [NormedAddCommGroup W₀]
  [InnerProductSpace ℂ W₀] [CompleteSpace W₀] [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁]
  [CompleteSpace W₁]

/-- The external product block is a bounded real-linear, hence smooth, function of the pair of
operators. -/
theorem contDiff_externalProductBlock {n : WithTop ℕ∞} :
    ContDiff ℝ n fun AB : (V₀ →L[ℂ] V₁) × (W₀ →L[ℂ] W₁) ↦ externalProductBlock AB.1 AB.2 :=
  -- The real module structure on the space of block operators is passed explicitly: instance
  -- search for it also explores the real module structures of the tensor factors, and times out.
  IsBoundedLinearMap.contDiff
    (@IsBoundedLinearMap.mk ℝ _ _ _ _ _ _ _ _
      (@IsLinearMap.mk ℝ _ _ _ _ _ _ NormedSpace.complexToReal.toModule _
        (fun _ _ ↦ externalProductBlock_add _ _ _ _)
        (fun r AB ↦ by
          rw [Prod.smul_fst, Prod.smul_snd, ← Complex.coe_smul, ← Complex.coe_smul,
            ← Complex.coe_smul, ← RCLike.ofReal_eq_complex_ofReal]
          exact externalProductBlock_ofReal_smul r AB.1 AB.2))
      ⟨4, by norm_num, fun AB ↦ (norm_externalProductBlock_le _ _).trans (by
        linarith [norm_fst_le AB, norm_snd_le AB])⟩)

/-- The external product block is a continuous function of the pair of operators. -/
theorem continuous_externalProductBlock :
    Continuous fun AB : (V₀ →L[ℂ] V₁) × (W₀ →L[ℂ] W₁) ↦ externalProductBlock AB.1 AB.2 :=
  (contDiff_externalProductBlock (n := 0)).continuous

end Complex

end ContinuousLinearMap
