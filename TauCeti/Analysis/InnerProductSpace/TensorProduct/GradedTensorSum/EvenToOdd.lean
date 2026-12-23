/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.EvenToOdd
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Index
import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Kernel
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The even-to-odd block of the graded tensor sum

Let $`S = \operatorname{diagonalPMap}(b, \lambda)` and $`T = \operatorname{diagonalPMap}(c, \mu)` be
self-adjoint operators on Hilbert spaces $`E` and $`F`, diagonal in Hilbert bases $`b` and $`c` with
real eigenvalues, and let $`\Gamma` and $`\Gamma'` be gradings of $`E` and $`F` anticommuting with
$`S` and $`T`, in the sense that $`\Gamma` only connects $`b(i)` to basis vectors $`b(k)` with
$`\lambda(k) = -\lambda(i)`, and similarly for $`\Gamma'`. The graded tensor sum
$`D = S \otimes 1 + \Gamma \otimes T` ({name}`HilbertBasis.gradedTensorSum`) is self-adjoint and odd
for the total grading $`\Gamma \otimes \Gamma'` of $`E \mathbin{\hat{\otimes}} F`
({name}`HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`), so it has an even-to-odd block

$`D^+ : \operatorname{dom} D \cap (E \mathbin{\hat{\otimes}} F)_+ \to (E \mathbin{\hat{\otimes}} F)_-`,

the restriction of $`D` to the even vectors of its domain with the graph norm
({name}`LinearPMap.evenToOddPart`). This is the operator whose index Atiyah and Singer compute for
the external product of two elliptic operators. This file shows:

* if $`\ker S` and $`\ker T` are finite-dimensional and $`D` has closed range, then $`D^+` is a
  Fredholm operator ({forward}`HilbertBasis.isFredholm_evenToOddPart_gradedTensorSum`);
* its index is the product of the graded dimensions of $`\ker S` and $`\ker T`:

  $`\operatorname{index} D^+ = (\dim (\ker S)_+ - \dim (\ker S)_-) \cdot (\dim (\ker T)_+ - \dim (\ker T)_-)`

  ({forward}`HilbertBasis.index_evenToOddPart_gradedTensorSum`).

The kernel of $`D^+` is the even part of $`\ker D` and, since $`D` is self-adjoint with closed
range, its cokernel is the odd part ({name}`LinearPMap.index_evenToOddPart`), so the index of $`D^+`
is the graded dimension of $`\ker D`
({forward}`HilbertBasis.index_evenToOddPart_gradedTensorSum_eq_finrank_sub`); the graded dimension
of $`\ker D` is multiplicative
({name}`HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub`). The kernel of $`D` is
finite-dimensional because it is spanned by the $`b i \otimes c j` with $`\lambda(i) = 0` and
$`\mu j = 0` ({name}`HilbertBasis.finiteDimensional_ker_gradedTensorSum`), so $`D` is Fredholm on
its graph space ({name}`IsSelfAdjoint.isFredholm_graphSnd_iff`), and hence so is $`D^+`
({name}`LinearPMap.isFredholm_evenToOddPart`). The Fredholm property only needs $`\ker D` to be
finite-dimensional and the range of $`D` to be closed, as when $`D` has compact resolvent
({forward}`HilbertBasis.isFredholm_evenToOddPart_gradedTensorSum_of_finiteDimensional_ker`).

## Main results

* {forward}`HilbertBasis.isFredholm_evenToOddPart_gradedTensorSum_of_finiteDimensional_ker`: the
  even-to-odd block of $`D = S \otimes 1 + \Gamma \otimes T` is Fredholm when $`\ker D` is
  finite-dimensional and $`D` has closed range, for instance when $`D` has compact resolvent.
* {forward}`HilbertBasis.isFredholm_evenToOddPart_gradedTensorSum`: the even-to-odd block of
  $`S \otimes 1 + \Gamma \otimes T` is Fredholm when $`\ker S` and $`\ker T` are finite-dimensional.
* {forward}`HilbertBasis.index_evenToOddPart_gradedTensorSum_eq_finrank_sub`: its index is the
  graded dimension of $`\ker D`.
* {forward}`HilbertBasis.index_evenToOddPart_gradedTensorSum`: its index is the product of the
  graded dimensions of $`\ker S` and $`\ker T`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9,
  pp. 526–530, for the even-to-odd block of the graded product $`D_P \otimes 1 + \Gamma \otimes D_Q`
  and its index.
-/

public section

open UniformSpace TensorProduct LinearPMap Module
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F} {lam : ι → ℝ} {mu : κ → ℝ}
  {Γ : E →L[𝕜] E} {Γ' : F →L[𝕜] F}
  (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1) (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
  (hΓ'2 : Γ' * Γ' = 1) (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j)
  [FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker]
  [FiniteDimensional 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker]
  (hR : IsClosed (LinearMap.range (b.gradedTensorSum c lam mu Γ).toFun :
    Set (Completion (E ⊗[𝕜] F))))

include hΓ hΓ2 hΓb hΓ'2 hΓ'c hR

omit [FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker]
  [FiniteDimensional 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker] in
/-- *The even-to-odd block of the graded tensor sum is Fredholm when its kernel is
finite-dimensional.* Let {lean}`Γ` and {lean}`Γ'` be gradings that only connect basis vectors with
opposite eigenvalues of $`S = \operatorname{diagonalPMap}(b, \lambda)` and
$`T = \operatorname{diagonalPMap}(c, \mu)`. If $`D = S \otimes 1 + \Gamma \otimes T` has a
finite-dimensional kernel and closed range, for instance because $`D` has compact resolvent, its
even-to-odd block
$`D^+ : \operatorname{dom} D \cap (E \mathbin{\hat{\otimes}} F)_+ \to (E \mathbin{\hat{\otimes}} F)_-`
for the total grading $`\Gamma \otimes \Gamma'` is a Fredholm operator. -/
theorem isFredholm_evenToOddPart_gradedTensorSum_of_finiteDimensional_ker
    [FiniteDimensional 𝕜 (b.gradedTensorSum c lam mu Γ).ker] :
    (evenToOddPart fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c).IsFredholm :=
  isFredholm_evenToOddPart _ (ContinuousLinearMap.involutive_of_mul_self_eq_one
      (mapLCompletion_mul_self_eq_one hΓ2 hΓ'2))
    ((isSelfAdjoint_gradedTensorSum hΓ hΓ2 hΓb).isFredholm_graphSnd_iff.2 ⟨‹_›, hR⟩)

omit [FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker]
  [FiniteDimensional 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker] in
/-- *The index of the even-to-odd block of the graded tensor sum is the graded dimension of its
kernel.* Let {lean}`Γ` and {lean}`Γ'` be gradings that only connect basis vectors with opposite
eigenvalues of $`S = \operatorname{diagonalPMap}(b, \lambda)` and
$`T = \operatorname{diagonalPMap}(c, \mu)`. If $`D = S \otimes 1 + \Gamma \otimes T` has closed
range, the even-to-odd block $`D^+` of $`D` for the total grading $`G = \Gamma \otimes \Gamma'` has
index

$`\operatorname{index} D^+ = \dim (\ker D \cap (E \mathbin{\hat{\otimes}} F)_+) - \dim (\ker D \cap (E \mathbin{\hat{\otimes}} F)_-)`,

where $`(E \mathbin{\hat{\otimes}} F)_+` and $`(E \mathbin{\hat{\otimes}} F)_-` are the
$`\pm1`-eigenspaces of $`G`. -/
theorem index_evenToOddPart_gradedTensorSum_eq_finrank_sub :
    (evenToOddPart fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c).index =
      (finrank 𝕜 ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
          End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) 1) : ℤ) -
        finrank 𝕜 ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
          End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) (-1)) :=
  index_evenToOddPart _ (ContinuousLinearMap.involutive_of_mul_self_eq_one
      (mapLCompletion_mul_self_eq_one hΓ2 hΓ'2))
    (isSelfAdjoint_gradedTensorSum hΓ hΓ2 hΓb) hR

/-- *The even-to-odd block of the graded tensor sum is Fredholm.* Let {lean}`Γ` and {lean}`Γ'` be
gradings that only connect basis vectors with opposite eigenvalues of
$`S = \operatorname{diagonalPMap}(b, \lambda)` and $`T = \operatorname{diagonalPMap}(c, \mu)`, and
let $`\ker S` and $`\ker T` be finite-dimensional. If $`D = S \otimes 1 + \Gamma \otimes T` has
closed range, its even-to-odd block
$`D^+ : \operatorname{dom} D \cap (E \mathbin{\hat{\otimes}} F)_+ \to (E \mathbin{\hat{\otimes}} F)_-`
for the total grading $`\Gamma \otimes \Gamma'` is a Fredholm operator. -/
theorem isFredholm_evenToOddPart_gradedTensorSum :
    (evenToOddPart fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c).IsFredholm :=
  have := finiteDimensional_ker_gradedTensorSum hΓ hΓ2 hΓb (c := c) (mu := mu)
  isFredholm_evenToOddPart_gradedTensorSum_of_finiteDimensional_ker hΓ hΓ2 hΓb hΓ'2 hΓ'c hR

/-- *The index of the even-to-odd block of the graded tensor sum.* Let {lean}`Γ` and {lean}`Γ'` be
gradings that only connect basis vectors with opposite eigenvalues of
$`S = \operatorname{diagonalPMap}(b, \lambda)` and $`T = \operatorname{diagonalPMap}(c, \mu)`, and
let $`\ker S` and $`\ker T` be finite-dimensional. If $`D = S \otimes 1 + \Gamma \otimes T` has
closed range, the even-to-odd block $`D^+` of $`D` for the total grading $`\Gamma \otimes \Gamma'`
has index

$`\operatorname{index} D^+ = (\dim (\ker S)_+ - \dim (\ker S)_-) \cdot (\dim (\ker T)_+ - \dim (\ker T)_-)`,

where $`(\cdot)_+` and $`(\cdot)_-` are the $`\pm1`-eigenspaces of the respective gradings. -/
theorem index_evenToOddPart_gradedTensorSum :
    (evenToOddPart fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c).index =
      ((finrank 𝕜 ↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓
          End.eigenspace (Γ : End 𝕜 E) 1) : ℤ) -
          finrank 𝕜 ↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓
            End.eigenspace (Γ : End 𝕜 E) (-1))) *
        ((finrank 𝕜 ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓
          End.eigenspace (Γ' : End 𝕜 F) 1) : ℤ) -
          finrank 𝕜 ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓
            End.eigenspace (Γ' : End 𝕜 F) (-1))) := by
  rw [index_evenToOddPart_gradedTensorSum_eq_finrank_sub hΓ hΓ2 hΓb hΓ'2 hΓ'c hR]
  exact finrank_ker_gradedTensorSum_inf_eigenspace_sub hΓ hΓ2 hΓb hΓ'2 hΓ'c

end HilbertBasis
