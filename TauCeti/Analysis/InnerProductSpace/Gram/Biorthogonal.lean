/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Gram matrices of biorthogonal families

Two finite families $`b` and $`d` in an inner product space over $`\mathbb{k}` ($`\mathbb{R}` or
$`\mathbb{C}`) are _biorthogonal_ when $`\langle b(i), d(j)\rangle = \delta_{ij}`. If moreover every
$`d(j)` lies in the span of the $`b(i)`, then the Gram matrices of the two families are inverse to
each other: $`\operatorname{gram}(\mathbb{k}, b) \cdot \operatorname{gram}(\mathbb{k}, d) = 1`.
Taking determinants,
$`\det(\operatorname{gram}(\mathbb{k}, b)) \cdot \det(\operatorname{gram}(\mathbb{k}, d)) = 1`.

The span hypothesis cannot be dropped: in $`\mathbb{R}^2`, $`b = (e_1)` and $`d = (e_1 + e_2)` are
biorthogonal, but their Gram matrices are $`(1)` and $`(2)`. It holds automatically when $`b` is a
basis of the space ({name}`Module.Basis.mem_span`), and then neither family needs to be orthonormal:
the real bases $`(2)` and $`(1/2)` of $`\mathbb{R}` are biorthogonal, with Gram determinants $`4`
and $`1/4`. No finite-dimensionality of the ambient space is assumed.

For a basis of a real inner product space, its dual basis for the inner product is the biorthogonal
family, and
{name (scope := "TauCeti.LinearAlgebra.Matrix.BilinearForm")}`LinearMap.BilinForm.toMatrix_dualBasis`
computes its Gram matrix; the statements here identify the Gram matrix of any biorthogonal family in
the span, over $`\mathbb{R}` or $`\mathbb{C}`, without constructing a dual basis. In the geometry of
numbers the determinant identity is the reciprocity of the Gram determinants of a lattice basis and
of the dual basis of the dual lattice.

## Main results

* {forward}`Matrix.gram_mul_gram_eq_one`: for biorthogonal $`b`, $`d` with every $`d(j)` in the span
  of $`b`, $`\operatorname{gram}(\mathbb{k}, b) \cdot \operatorname{gram}(\mathbb{k}, d) = 1`.
* {forward}`Matrix.inv_gram_eq_gram`: under the same hypotheses,
  $`\operatorname{gram}(\mathbb{k}, b)^{-1} = \operatorname{gram}(\mathbb{k}, d)`.
* {forward}`Matrix.det_gram_mul_det_gram_eq_one`: under the same hypotheses,
  $`\det(\operatorname{gram}(\mathbb{k}, b)) \cdot \det(\operatorname{gram}(\mathbb{k}, d)) = 1`.

## References

* T. Horesh and Y. Karasik, _Equidistribution of primitive lattices in ℝⁿ_, Q. J. Math. 74
  (2023), 1253–1294, Corollary A.3, p. 1285.
-/

public section

namespace Matrix

open Submodule
open scoped InnerProductSpace

variable {ι 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [SeminormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] {b d : ι → E}

/-- *Gram matrices of biorthogonal families are inverse.* If
$`\langle b(i), d(j)\rangle = \delta_{ij}` and every $`d(j)` lies in the span of the family
{lean}`b`, then {lean}`gram 𝕜 b * gram 𝕜 d = 1`. The span hypothesis holds when {lean}`b` is a basis
({name}`Module.Basis.mem_span`); without it the statement fails, for instance for $`b = (e_1)` and
$`d = (e_1 + e_2)` in $`\mathbb{R}^2`. -/
theorem gram_mul_gram_eq_one (hbd : ∀ i j, ⟪b i, d j⟫_𝕜 = if i = j then 1 else 0)
    (hd : ∀ j, d j ∈ span 𝕜 (Set.range b)) : gram 𝕜 b * gram 𝕜 d = 1 := by
  ext i j
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun 𝕜).mp (hd j)
  -- The coefficients of `d j` in the family `b` are the inner products `⟪d k, d j⟫`.
  have hcoeff (k : ι) : ⟪d k, d j⟫_𝕜 = c k := by
    simp_rw [← hc, inner_sum, inner_smul_right, ← inner_conj_symm (d k), hbd]
    simp
  rw [Matrix.mul_apply, Matrix.one_apply, ← hbd, ← hc, inner_sum]
  simp_rw [gram_apply, hcoeff, inner_smul_right, mul_comm]

/-- *The inverse Gram matrix of a family is the Gram matrix of a biorthogonal family.* If
$`\langle b(i), d(j)\rangle = \delta_{ij}` and every $`d(j)` lies in the span of the family
{lean}`b`, then {lean}`(gram 𝕜 b)⁻¹ = gram 𝕜 d`. -/
theorem inv_gram_eq_gram (hbd : ∀ i j, ⟪b i, d j⟫_𝕜 = if i = j then 1 else 0)
    (hd : ∀ j, d j ∈ span 𝕜 (Set.range b)) : (gram 𝕜 b)⁻¹ = gram 𝕜 d :=
  inv_eq_right_inv (gram_mul_gram_eq_one hbd hd)

/-- *Reciprocal Gram determinants of biorthogonal families.* If
$`\langle b(i), d(j)\rangle = \delta_{ij}` and every $`d(j)` lies in the span of the family
{lean}`b`, then {lean}`det (gram 𝕜 b) * det (gram 𝕜 d) = 1`. In particular this holds for a basis
{lean}`b` of the space, with no orthonormality of either family.
-/
theorem det_gram_mul_det_gram_eq_one (hbd : ∀ i j, ⟪b i, d j⟫_𝕜 = if i = j then 1 else 0)
    (hd : ∀ j, d j ∈ span 𝕜 (Set.range b)) : (gram 𝕜 b).det * (gram 𝕜 d).det = 1 := by
  rw [← det_mul, gram_mul_gram_eq_one hbd hd, det_one]

end Matrix
