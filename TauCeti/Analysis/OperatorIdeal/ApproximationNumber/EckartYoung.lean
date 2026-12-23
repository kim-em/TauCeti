/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
import Mathlib.Analysis.InnerProductSpace.NormDet
import scripts.DocRoles

set_option doc.verso true

/-!
# The Eckart–Young theorem: approximation numbers are singular values

For a bounded $`\Bbbk`-linear map $`T \colon E \to F` between finite-dimensional inner product
spaces over $`\mathbb{R}` or $`\mathbb{C}`, the approximation number $`a_n(T)`, the distance from
$`T` to the maps of rank at most $`n`, is the $`n`-th singular value
$`\sigma_n(T) = \operatorname{singularValues}(T, n)`, with $`T` viewed as a $`\Bbbk`-linear map from
$`E` to $`F`, including the zero tail from the dimension of $`E` on. This identifies the
approximation numbers, which make sense for operators between arbitrary normed spaces, with the
singular values of finite-dimensional linear algebra, so estimates proved for either sequence
transfer to the other.

Let $`(v_i)` be the right singular basis of $`T`, the orthonormal eigenbasis of $`T^\dagger T` in
which $`T^\dagger T v_i = \sigma_i^2 v_i`. Projecting away from the span of the $`v_i` with $`i < n`
gives an approximant of rank at most $`n` whose error is $`T` restricted to the span of the $`v_i`
with $`i \ge n`, of norm at most $`\sigma_n`; this is the orthogonal-tail bound
{name}`ContinuousLinearMap.singularValue_le_nnnorm_comp_orthogonal`. Conversely $`T` stretches every
vector of the $`(n + 1)`-dimensional span of the $`v_i` with $`i \le n` by at least $`\sigma_n`, so
$`\sigma_n \le a_n(T)` by the coercive-subspace bound
{name}`ContinuousLinearMap.le_singularValue_of_lt_rank`.

Consequently, for an endomorphism $`T` of an inner product space, $`\|\det T\|` is the product of
its first $`\operatorname{finrank}(\mathbb{k}, E)` approximation numbers
({forward}`ContinuousLinearMap.norm_det_eq_prod_singularValue`). Two further consequences are
recorded for linear maps: the operator norm is the largest singular value, and singular values are
$`1`-Lipschitz in the operator norm (Weyl's perturbation bound for singular values), transferred
from $`a_0(T) = \|T\|` and $`|a_n(S) - a_n(T)| \le \|S - T\|`.

## Main declarations

* {forward}`ContinuousLinearMap.singularValue_eq_linearMap_singularValues`: *Eckart–Young*,
  $`a_n(T) = \sigma_n(T)` in finite dimension.
* {forward}`ContinuousLinearMap.norm_det_eq_prod_singularValue`,
  {forward}`ContinuousLinearMap.nnnorm_det_eq_prod_singularValue`:
  $`\|\det T\| = \prod_{i < \operatorname{finrank}_{\Bbbk} E} a_i(T)`.
* {forward}`LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero`: $`\|A\| = \sigma_0(A)`.
* {forward}`LinearMap.abs_singularValues_sub_singularValues_le`:
  $`|\sigma_n(A) - \sigma_n(B)| \le \|A - B\|`.

## References

* C. Eckart, G. Young, _The approximation of one matrix by another of lower rank_,
  Psychometrika 1 (1936), 211–218.
* R. A. Horn, C. R. Johnson, _Matrix Analysis_, 2nd ed., Cambridge University Press (2013),
  Chapter 7 (the singular value decomposition and its consequences).
* A. Pietsch, _Eigenvalues and s-Numbers_, Cambridge Studies in Advanced Mathematics 13,
  Cambridge University Press (1987), Chapter 2.
-/

public section

open Module
open scoped NNReal

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

namespace ContinuousLinearMap

/-- *Eckart–Young.* Between finite-dimensional inner product spaces, the approximation numbers of a
bounded linear map are its singular values: $`a_n(T) = \sigma_n(T)` for every {lean}`n`, both sides
vanishing from the dimension of the source on. -/
theorem singularValue_eq_linearMap_singularValues (T : E →L[𝕜] F) (n : ℕ) :
    (T.singularValue n : ℝ) = (T : E →ₗ[𝕜] F).singularValues n := by
  set A : E →ₗ[𝕜] F := (T : E →ₗ[𝕜] F)
  set v := A.rightSingularBasis
  refine le_antisymm ?_ ?_
  · -- Upper bound: `T` on the orthogonal complement of the first `n` right singular vectors.
    set V := v.spanIndices ↑({i | (i : ℕ) < n} : Finset (Fin (finrank 𝕜 E)))
    refine (NNReal.coe_le_coe.mpr
      (T.singularValue_le_nnnorm_comp_orthogonal (v.rank_spanIndices_val_lt_le n))).trans ?_
    rw [coe_nnNorm]
    exact T.norm_comp_orthogonal_spanIndices_le_of_adjoint_comp_self_eigenbasis v
      (A.sq_singularValues_antitone.comp_monotone (Fin.valOrderEmb _).monotone)
      A.adjoint_comp_self_rightSingularBasis n
  · -- Lower bound: `T` is `σₙ`-coercive on the span of the first `n + 1` right singular vectors.
    rcases lt_or_ge n (finrank 𝕜 E) with hn | hn
    · set V := v.spanIndices ↑({i | (i : ℕ) < n + 1} : Finset (Fin (finrank 𝕜 E)))
      have hV : (n : Cardinal) < Module.rank 𝕜 V := by
        rw [← finrank_eq_rank, v.finrank_spanIndices, Fin.card_filter_val_lt,
          min_eq_right (Nat.succ_le_of_lt hn)]
        exact_mod_cast n.lt_succ_self
      refine T.le_singularValue_of_lt_rank hV fun x hx ↦ ?_
      have hx' : x ∈ v.spanIndices {i | (i : ℕ) ≤ n} :=
        v.spanIndices_mono (fun i hi ↦ by simpa [Nat.lt_succ_iff] using hi) hx
      simpa [A] using A.singularValues_mul_norm_le_norm_apply hx'
    · rw [A.singularValues_of_finrank_le hn]
      exact NNReal.coe_nonneg _

omit [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] in
/-- *Determinant as product of approximation numbers.* On an inner product space, the norm of the
determinant of a bounded endomorphism is the product of its first {lean}`finrank 𝕜 E` approximation
numbers: {lean}`‖T.det‖ = ∏ i ∈ Finset.range (finrank 𝕜 E), (T.singularValue i : ℝ)`. In infinite
dimension both sides equal $`1`. -/
theorem norm_det_eq_prod_singularValue (T : E →L[𝕜] E) :
    ‖T.det‖ = ∏ i ∈ Finset.range (finrank 𝕜 E), (T.singularValue i : ℝ) := by
  by_cases hE : FiniteDimensional 𝕜 E
  · simp_rw [T.singularValue_eq_linearMap_singularValues]
    rw [ContinuousLinearMap.det, ← (T : E →ₗ[𝕜] E).normDet_eq_norm_det,
      (T : E →ₗ[𝕜] E).normDet_eq_prod_singularValues]
  · rw [ContinuousLinearMap.det, LinearMap.det_eq_one_of_not_module_finite hE, norm_one,
      finrank_of_not_finite hE, Finset.range_zero, Finset.prod_empty]

omit [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] in
/-- Nonnegative-norm form of {name}`ContinuousLinearMap.norm_det_eq_prod_singularValue`:
{lean}`‖T.det‖₊ = ∏ i ∈ Finset.range (finrank 𝕜 E), T.singularValue i`. -/
theorem nnnorm_det_eq_prod_singularValue (T : E →L[𝕜] E) :
    ‖T.det‖₊ = ∏ i ∈ Finset.range (finrank 𝕜 E), T.singularValue i := by
  ext
  simpa only [coe_nnNorm, NNReal.coe_prod] using T.norm_det_eq_prod_singularValue

end ContinuousLinearMap

namespace LinearMap

/-- The operator norm of a linear map between finite-dimensional inner product spaces is its
largest singular value: $`\|A\| = \sigma_0(A)`. -/
theorem norm_toContinuousLinearMap_eq_singularValues_zero (A : E →ₗ[𝕜] F) :
    ‖LinearMap.toContinuousLinearMap A‖ = A.singularValues 0 := by
  rw [← coe_nnNorm, ← ContinuousLinearMap.singularValue_zero,
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues, coe_toContinuousLinearMap]

/-- *Weyl's perturbation bound for singular values.* Each singular value of a linear map between
finite-dimensional inner product spaces is $`1`-Lipschitz in the operator norm:
$`|\sigma_n(A) - \sigma_n(B)| \le \|A - B\|`. -/
theorem abs_singularValues_sub_singularValues_le (A B : E →ₗ[𝕜] F) (n : ℕ) :
    |A.singularValues n - B.singularValues n| ≤ ‖LinearMap.toContinuousLinearMap (A - B)‖ := by
  simpa [ContinuousLinearMap.singularValue_eq_linearMap_singularValues] using
    ContinuousLinearMap.abs_singularValue_sub_singularValue_le
      (LinearMap.toContinuousLinearMap A) (LinearMap.toContinuousLinearMap B) n

end LinearMap
