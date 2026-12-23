/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel and the rank of a Gram matrix

For a finite family $`v` of vectors of an inner product space, the Gram matrix {name}`Matrix.gram` 𝕜
$`v` kills a coefficient vector $`c` exactly when the combination $`\sum_i c(i) \cdot v(i)` vanishes
({forward}`Matrix.gram_mulVec_eq_zero_iff`): one direction is the identity
$`\operatorname{star}(c) \cdot (\operatorname{gram}(\Bbbk, v)\, c) = \langle \sum_i c(i) \cdot v(i), \sum_i c(i) \cdot v(i) \rangle`,
the other reads the entries of $`\operatorname{gram}(\Bbbk, v)\, c` as the inner products
$`\langle v(i), \sum_j c(j) \cdot v(j) \rangle`. So the kernel of the Gram matrix is the kernel of
{name}`Fintype.linearCombination` 𝕜 $`v` ({forward}`Matrix.ker_mulVecLin_gram`), and by rank–nullity
the rank of the Gram matrix is the dimension of the span of the family
({forward}`Matrix.rank_gram`), while its kernel has dimension the number of vectors minus that
dimension ({forward}`Matrix.finrank_ker_mulVecLin_gram`).

The second description of the entries needs no definiteness: over a seminormed inner product space
the Gram matrix still factors through {name}`Fintype.linearCombination` 𝕜 $`v`, so its rank is at
most the dimension of the span of the family ({forward}`Matrix.rank_gram_le`).

For equiangular lines, where the Gram matrix is $`I + \alpha S` for a Seidel matrix $`S`, the kernel
dimension is the multiplicity of the Seidel eigenvalue $`-1/\alpha`.

## References

* A. E. Brouwer, W. H. Haemers, _Spectra of graphs_, Springer, 2012, §10.6.1.
-/

public section

open Module

open scoped InnerProductSpace

namespace Matrix

variable {𝕜 E n : Type*} [RCLike 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The rank of the Gram matrix of a finite family of vectors is at most the dimension of their
span. This needs no definiteness of the inner product; over a normed space it is an equality,
{forward}`Matrix.rank_gram`. -/
theorem rank_gram_le [Finite n] (v : n → E) :
    (gram 𝕜 v).rank ≤ finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) := by
  have := Fintype.ofFinite n
  have h : (gram 𝕜 v).mulVecLin =
      (LinearMap.pi fun i => innerₛₗ 𝕜 (v i)) ∘ₗ Fintype.linearCombination 𝕜 v := by
    refine LinearMap.ext fun c => funext fun i => ?_
    simp [mulVec, dotProduct, Fintype.linearCombination_apply, mul_comm]
  rw [← finrank_range_mulVecLin, h, LinearMap.range_comp, ← Fintype.range_linearCombination]
  exact Submodule.finrank_map_le _ _

end Seminormed

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype n]

/-- The Gram matrix of a family {lean}`v` kills the coefficient vector {lean}`c` exactly when the
linear combination {lean}`∑ i, c i • v i` vanishes. -/
theorem gram_mulVec_eq_zero_iff {v : n → E} {c : n → 𝕜} :
    gram 𝕜 v *ᵥ c = 0 ↔ ∑ i, c i • v i = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hc := star_dotProduct_gram_mulVec v c c
    rwa [h, dotProduct_zero, eq_comm, inner_self_eq_zero] at hc
  · ext i
    simp [mulVec, dotProduct, mul_comm _ (c _), ← inner_smul_right, ← inner_sum, h]

/-- The kernel of the Gram matrix of a finite family {lean}`v` is the kernel of the linear
combination map {lean}`fun c : n → 𝕜 => ∑ i, c i • v i`. -/
theorem ker_mulVecLin_gram (v : n → E) :
    LinearMap.ker (gram 𝕜 v).mulVecLin = LinearMap.ker (Fintype.linearCombination 𝕜 v) := by
  ext c
  simp [gram_mulVec_eq_zero_iff, Fintype.linearCombination_apply]

/-- The kernel of the Gram matrix of a family of {lean}`n` vectors has dimension {lean}`n` minus the
dimension of the span of the family. -/
theorem finrank_ker_mulVecLin_gram (v : n → E) :
    finrank 𝕜 (LinearMap.ker (gram 𝕜 v).mulVecLin) =
      Fintype.card n - finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) := by
  have h := (Fintype.linearCombination 𝕜 v).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, finrank_fintype_fun_eq_card] at h
  rw [ker_mulVecLin_gram]
  omega

omit [Fintype n] in
/-- The rank of the Gram matrix of a family of vectors is the dimension of their span. -/
theorem rank_gram [Finite n] (v : n → E) :
    (gram 𝕜 v).rank = finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) := by
  have := Fintype.ofFinite n
  have h := (gram 𝕜 v).mulVecLin.finrank_range_add_finrank_ker
  have h' := (Fintype.linearCombination 𝕜 v).finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, ker_mulVecLin_gram] at h
  rw [Fintype.range_linearCombination] at h'
  omega

end Matrix
