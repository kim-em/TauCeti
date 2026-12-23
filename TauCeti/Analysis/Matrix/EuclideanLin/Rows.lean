/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euclidean norm of the image of a vector through the rows of a matrix

The coordinates of the image $`A v` of a vector under a rectangular matrix are the scalar products
$`A_i \cdot v` of the rows of $`A` with $`v`, so the squared Euclidean norm of $`A v` is the sum of
the squared norms of these scalar products. This is the form in which bounds on the rows of a
matrix, one row at a time, combine into a bound on $`\|A v\|`.

For a real matrix whose rows are vectors $`w(p)`, the image of $`z` is the vector of inner products
$`\langle w(p), z \rangle`, and the product of the matrix with its transpose is the Gram matrix of
the $`w(p)`. For the rows $`v_p \otimes u_p`, this product is the entrywise product of the Gram
matrices of the $`u_p` and of the $`v_p`.

## Main results

* {forward}`Matrix.norm_toEuclideanLin_sq`: $`\|A v\|^2 = \sum_i \|A_i \cdot v\|^2`.
* {forward}`Matrix.toEuclideanLin_of_apply`: the matrix with rows $`w(p)` maps $`z` to
  $`(\langle w(p), z \rangle)_p`.
* {forward}`Matrix.of_mul_transpose_of_eq_gram`: that matrix times its transpose is
  $`\operatorname{gram}(\mathbb{R}, w)`.
* {forward}`Matrix.of_mul_transpose_of_eq_gram_hadamard_gram`: for the rows $`v_p \otimes u_p` it is
  $`\operatorname{gram}(\mathbb{R}, u) \odot \operatorname{gram}(\mathbb{R}, v)`.
-/

public section

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The squared Euclidean norm of the image of a vector {lean}`v` under a matrix {lean}`A` is the
sum over the rows of {lean}`A` of the squared norms of their scalar products with {lean}`v`. -/
theorem norm_toEuclideanLin_sq (A : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    ‖toEuclideanLin A v‖ ^ 2 = ∑ i, ‖A i ⬝ᵥ v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ofLp_toLpLin, mulVec]

end Matrix

namespace Matrix

open scoped Matrix RealInnerProductSpace

variable {ι m n k : Type*} [Fintype k]

/-- The matrix whose rows are the vectors {lean}`w p` maps {lean}`z` to the vector of inner products
{lean}`⟪w p, z⟫`. -/
theorem toEuclideanLin_of_apply [DecidableEq k] (w : ι → EuclideanSpace ℝ k)
    (z : EuclideanSpace ℝ k) (p : ι) :
    (of fun p j ↦ w p j).toEuclideanLin z p = ⟪w p, z⟫ := by
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- The matrix whose rows are the vectors $`w(p)`, times its transpose, is the Gram matrix of
{lean}`w`. -/
theorem of_mul_transpose_of_eq_gram (w : ι → EuclideanSpace ℝ k) :
    (of fun p j ↦ w p j) * (of fun p j ↦ w p j)ᵀ = gram ℝ w := by
  rw [Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun k ℝ) w,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    EuclideanSpace.basisFun_repr]

/-- The matrix whose rows are the products $`v_p \otimes u_p`, times its transpose, is the entrywise
product of the Gram matrices of {lean}`u` and of {lean}`v`. -/
theorem of_mul_transpose_of_eq_gram_hadamard_gram [Fintype m] [Fintype n]
    (u : ι → EuclideanSpace ℝ n) (v : ι → EuclideanSpace ℝ m) :
    (of fun p (q : m × n) ↦ v p q.1 * u p q.2) * (of fun p (q : m × n) ↦ v p q.1 * u p q.2)ᵀ =
      gram ℝ u ⊙ gram ℝ v := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.hadamard_apply, Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    by ring)

end Matrix
