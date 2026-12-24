/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Analysis.ODE.NormalMode
public import TauCeti.LinearAlgebra.Matrix.CrossProduct
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The spring tetrahedron: its symmetry, its force matrix and its normal modes

Four unit point masses sit at the vertices $`p_0 = (0,0,0)`, $`p_1 = (1,1,0)`, $`p_2 = (1,0,1)` and
$`p_3 = (0,1,1)` of a regular tetrahedron, and each pair is joined by a spring. A displacement of
the system is a vector
$`u \in \mathbb{R}^{12} = \mathbb{R}^{\operatorname{Fin} 4 \times \operatorname{Fin} 3}`, whose
block $`u_i = (u (i, k))_k` displaces the vertex $`p_i`. The linearized spring forces are encoded by
the force matrix $`H = -\sum_{i<j} z_{ij} z_{ij}^T`, where $`z_{ij}` has block $`p_i - p_j` at $`i`,
block $`p_j - p_i` at $`j` and zeros elsewhere.

The symmetric group {forward_lean}`S₄ = Equiv.Perm (Fin 4)` acts on the centred vertices
$`q_i = p_i - c`, $`c = (\tfrac{1}{2},\tfrac{1}{2},\tfrac{1}{2})`, by orthogonal matrices
$`R_{\sigma}` with $`R_{\sigma} q_i = q_{\sigma i}`, and hence on displacements by
$`(\sigma \cdot u)_i = R_{\sigma} u_{\sigma^{-1} i}`, which moves the displacement of vertex $`i` to
vertex $`\sigma i`. This file constructs these actions, proves that $`H` is symmetric, negative
semidefinite and $`S_4`-equivariant, and computes its spectrum exactly. The computation goes through
the coordinates $`u_i = t + A q_i`, $`t \in \mathbb{R}^3`, $`A \in M_3(\mathbb{R})`: every
displacement is uniquely of this form, and $`H` maps $`(t, A)` to
$`(0, -2(A + A^T) + 2 \operatorname{diag}(A) - 2 \operatorname{tr}(A) I)`. Hence

* translations and infinitesimal rotations ($`A^T = -A`) form the kernel, of dimension $`6`;
* diagonal trace-zero $`A` give the eigenvalue $`-2`, with multiplicity $`2`;
* symmetric $`A` with zero diagonal give the eigenvalue $`-4`, with multiplicity $`3`;
* scalar $`A` (the breathing mode) give the eigenvalue $`-8`, with multiplicity $`1`;

and the characteristic polynomial of $`H` is $`X^6 (X + 2)^2 (X + 4)^3 (X + 8)`.

These eigenspaces span $`\mathbb{R}^{12}`. Springs of stiffness $`\kappa` between particles of mass
$`m` give the linearized equation of motion $`u'' = (\kappa / (2m)) H u`, so the vibrational angular
frequencies are $`\sqrt{\kappa/m}` twice, $`\sqrt{2\kappa/m}` three times and $`2\sqrt{\kappa/m}`
once, and every motion is the uniform motion of the zero modes plus the normal-mode oscillations
{name}`TauCeti.normalModeMotion` at these frequencies.

The vertices are indexed by {lean}`Fin 4`, so $`p_i` here is the vertex $`p_{i+1}` of the handout
cited below.

## Main definitions

* {forward}`TauCeti.tetrahedronVertex`, {forward}`TauCeti.tetrahedronCenteredVertex`: the vertices
  $`p_i`, $`q_i`.
* {forward}`TauCeti.tetrahedronSymmetryMatrix`: the orthogonal representation
  $`\sigma \mapsto R_{\sigma}` of $`S_4` on $`\mathbb{R}^3`.
* {forward}`TauCeti.tetrahedronDisplacementRep`: the representation of $`S_4` on displacements.
* {forward}`TauCeti.tetrahedronSpringMatrix`: the force matrix $`H`.
* {forward}`TauCeti.tetrahedronAffineFieldEquiv`: the linear equivalence
  $`(t, A) \mapsto (t + A q_i)_i`.

## Main results

* {forward}`TauCeti.tetrahedronSymmetryMatrix_swap`: transpositions act by reflections.
* {forward}`TauCeti.det_tetrahedronSymmetryMatrix`: $`\det R_{\sigma} = \operatorname{sgn} \sigma`.
* {forward}`TauCeti.tetrahedronSymmetryMatrix_mul_crossProductMatrix_mul`:
  $`R_{\sigma} \hat{\omega} R_{\sigma}^{-1} = \operatorname{sgn} \sigma \cdot \widehat{(R_{\sigma} \omega)}`,
  where $`\hat{\omega}` is the matrix of $`x \mapsto \omega \times_3 x`.
* {forward}`TauCeti.isSymm_tetrahedronSpringMatrix`,
  {forward}`TauCeti.posSemidef_neg_tetrahedronSpringMatrix`: $`H` is symmetric and $`-H` is positive
  semidefinite.
* {forward}`TauCeti.tetrahedronSpringMatrix_mulVec_displacementRep`: $`H` commutes with the
  $`S_4`-action.
* {forward}`TauCeti.tetrahedronDisplacementRep_affineFieldEquiv`: the action in the coordinates
  $`(t, A)`.
* {forward}`TauCeti.tetrahedronSpringMatrix_mulVec_affineFieldEquiv`: $`H` in the coordinates
  $`(t, A)`.
* {forward}`TauCeti.charpoly_tetrahedronSpringMatrix`:
  $`\operatorname{charpoly}(H) = X^6 (X + 2)^2 (X + 4)^3 (X + 8)`.
* {forward}`TauCeti.finrank_eigenspace_tetrahedronSpringMatrix`: the eigenspace dimensions.
* {forward}`TauCeti.tetrahedronAffineFieldEquiv_mem_eigenspace_zero_iff` and its companions
  {forward}`TauCeti.tetrahedronAffineFieldEquiv_mem_eigenspace_neg_two_iff`,
  {forward}`TauCeti.tetrahedronAffineFieldEquiv_mem_eigenspace_neg_four_iff` and
  {forward}`TauCeti.tetrahedronAffineFieldEquiv_mem_eigenspace_neg_eight_iff`: the four
  eigenspaces in the coordinates $`(t, A)`.
* {forward}`TauCeti.sup_eigenspace_tetrahedronSpringMatrix_eq_top`: the four eigenspaces span
  $`\mathbb{R}^{12}`.
* {forward}`TauCeti.dotProduct_eq_zero_of_mem_eigenspace_tetrahedronSpringMatrix`: distinct
  eigenspaces are orthogonal.
* {forward}`TauCeti.finrank_eigenspace_smul_tetrahedronSpringMatrix`: the frequencies of
  $`u'' = (\kappa / (2m)) H u` and their multiplicities.
* {forward}`TauCeti.eq_normalModeMotion_tetrahedronSpringMatrix`: every solution of
  $`u'' = (\kappa / (2m)) H u` is a superposition of normal-mode motions.

## References

* A. Knutson, _Group theory in physics: an example_, tetrahedron handout for Math 261 (Cornell,
  2001), pp. 3–5.
-/

public section

namespace TauCeti

open Matrix

/-! ### The vertices -/

/-- The vertices $`(0,0,0)`, $`(1,1,0)`, $`(1,0,1)`, $`(0,1,1)` of a regular tetrahedron with edge
length $`\sqrt{2}`. -/
def tetrahedronVertex : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- Distinct vertices are at squared distance $`2`. -/
theorem dotProduct_self_tetrahedronVertex_sub {i j : Fin 4} (h : i ≠ j) :
    (tetrahedronVertex i - tetrahedronVertex j) ⬝ᵥ (tetrahedronVertex i - tetrahedronVertex j) =
      2 := by
  fin_cases i <;> fin_cases j <;> simp_all [tetrahedronVertex, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- The centroid $`(\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2})` of the tetrahedron. -/
noncomputable def tetrahedronCentroid : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]

/-- The centroid is the average of the four vertices. -/
theorem tetrahedronCentroid_eq : tetrahedronCentroid = (4 : ℝ)⁻¹ • ∑ i, tetrahedronVertex i := by
  ext k
  fin_cases k <;> simp [tetrahedronCentroid, tetrahedronVertex, Fin.sum_univ_four] <;> norm_num

/-- The vertices $`q_i = p_i - c` of the tetrahedron centred at its centroid. -/
noncomputable def tetrahedronCenteredVertex (i : Fin 4) : Fin 3 → ℝ :=
  tetrahedronVertex i - tetrahedronCentroid

/-- The centred vertices are $`(-\tfrac{1}{2},-\tfrac{1}{2},-\tfrac{1}{2})`,
$`(\tfrac{1}{2},\tfrac{1}{2},-\tfrac{1}{2})`, $`(\tfrac{1}{2},-\tfrac{1}{2},\tfrac{1}{2})` and
$`(-\tfrac{1}{2},\tfrac{1}{2},\tfrac{1}{2})`. -/
theorem tetrahedronCenteredVertex_eq : tetrahedronCenteredVertex =
    ![![-1 / 2, -1 / 2, -1 / 2], ![1 / 2, 1 / 2, -1 / 2], ![1 / 2, -1 / 2, 1 / 2],
      ![-1 / 2, 1 / 2, 1 / 2]] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [tetrahedronCenteredVertex, tetrahedronCentroid, tetrahedronVertex] <;> norm_num

/-- The centred vertices sum to zero. -/
theorem sum_tetrahedronCenteredVertex : ∑ i, tetrahedronCenteredVertex i = 0 := by
  ext k
  fin_cases k <;> simp [tetrahedronCenteredVertex_eq, Fin.sum_univ_four] <;> norm_num

/-- The Gram matrix of the centred vertices: $`q_i \cdot q_i = \tfrac{3}{4}` and
$`q_i \cdot q_j = -\tfrac{1}{4}` for $`i \ne j`. -/
theorem dotProduct_tetrahedronCenteredVertex (i j : Fin 4) :
    tetrahedronCenteredVertex i ⬝ᵥ tetrahedronCenteredVertex j =
      if i = j then 3 / 4 else -1 / 4 := by
  fin_cases i <;> fin_cases j <;>
    simp [tetrahedronCenteredVertex_eq, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- The centred vertices form a tight frame: $`\sum_i q_i q_i^T = 1`. -/
theorem sum_vecMulVec_tetrahedronCenteredVertex :
    ∑ i, vecMulVec (tetrahedronCenteredVertex i) (tetrahedronCenteredVertex i) = 1 := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [tetrahedronCenteredVertex_eq, Fin.sum_univ_four] <;> norm_num

/-- Every $`3 \times 3` matrix is recovered from its values on the centred vertices:
$`A = \sum_i (A q_i) q_i^T`. -/
theorem eq_sum_vecMulVec_mulVec_tetrahedronCenteredVertex (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A = ∑ i, vecMulVec (A *ᵥ tetrahedronCenteredVertex i) (tetrahedronCenteredVertex i) := by
  conv_lhs => rw [← A.mul_one, ← sum_vecMulVec_tetrahedronCenteredVertex]
  simp [Matrix.mul_sum, mul_vecMulVec]

/-- Two $`3 \times 3` matrices agreeing on the centred vertices are equal. -/
theorem ext_of_mulVec_tetrahedronCenteredVertex {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i, A *ᵥ tetrahedronCenteredVertex i = B *ᵥ tetrahedronCenteredVertex i) : A = B := by
  rw [eq_sum_vecMulVec_mulVec_tetrahedronCenteredVertex A,
    eq_sum_vecMulVec_mulVec_tetrahedronCenteredVertex B]
  simp [h]

/-- The frame identity $`\sum_i (q_i \cdot q_j) f_i = f_j - \tfrac{1}{4} \sum_i f_i`, for any family
{lean}`f` in a real vector space. -/
theorem sum_dotProduct_tetrahedronCenteredVertex_smul {M : Type*} [AddCommGroup M]
    [Module ℝ M] (f : Fin 4 → M) (j : Fin 4) :
    ∑ i, (tetrahedronCenteredVertex i ⬝ᵥ tetrahedronCenteredVertex j) • f i =
      f j - (4 : ℝ)⁻¹ • ∑ i, f i := by
  have (i : Fin 4) : tetrahedronCenteredVertex i ⬝ᵥ tetrahedronCenteredVertex j =
      (if i = j then 1 else 0) - 4⁻¹ := by
    rw [dotProduct_tetrahedronCenteredVertex]; split_ifs <;> norm_num
  simp [this, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]

/-! ### The symmetry group -/

private theorem sum_vecMulVec_perm_mulVec_tetrahedronCenteredVertex (σ : Equiv.Perm (Fin 4))
    (j : Fin 4) :
    (∑ i, vecMulVec (tetrahedronCenteredVertex (σ i)) (tetrahedronCenteredVertex i)) *ᵥ
      tetrahedronCenteredVertex j = tetrahedronCenteredVertex (σ j) := by
  simp only [Matrix.sum_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  rw [sum_dotProduct_tetrahedronCenteredVertex_smul (fun i ↦ tetrahedronCenteredVertex (σ i)),
    Equiv.sum_comp, sum_tetrahedronCenteredVertex, smul_zero, sub_zero]

/-- The symmetries of the tetrahedron: $`\sigma \in S_4` acts on $`\mathbb{R}^3` by the matrix
$`R_{\sigma} = \sum_i q_{\sigma i} q_i^T`, the unique linear map with
$`R_{\sigma} q_i = q_{\sigma i}` ({forward}`tetrahedronSymmetryMatrix_mulVec`). These matrices are
orthogonal ({forward}`tetrahedronSymmetryMatrix_mem_orthogonalGroup`). Even permutations preserve
orientation (the identity, rotations by $`2\pi/3` about vertex axes and by $`\pi` about
edge-midpoint axes); odd ones reverse it (transpositions act by plane reflections, four-cycles by
rotoreflections of order four). -/
noncomputable def tetrahedronSymmetryMatrix :
    Equiv.Perm (Fin 4) →* Matrix (Fin 3) (Fin 3) ℝ where
  toFun σ := ∑ i, vecMulVec (tetrahedronCenteredVertex (σ i)) (tetrahedronCenteredVertex i)
  map_one' := ext_of_mulVec_tetrahedronCenteredVertex fun i ↦ by
    rw [sum_vecMulVec_perm_mulVec_tetrahedronCenteredVertex, one_mulVec, Equiv.Perm.one_apply]
  map_mul' σ τ := ext_of_mulVec_tetrahedronCenteredVertex fun i ↦ by
    rw [sum_vecMulVec_perm_mulVec_tetrahedronCenteredVertex, ← mulVec_mulVec,
      sum_vecMulVec_perm_mulVec_tetrahedronCenteredVertex,
      sum_vecMulVec_perm_mulVec_tetrahedronCenteredVertex, Equiv.Perm.mul_apply]

/-- The defining formula $`R_{\sigma} = \sum_i q_{\sigma i} q_i^T`. -/
theorem tetrahedronSymmetryMatrix_apply (σ : Equiv.Perm (Fin 4)) :
    tetrahedronSymmetryMatrix σ =
      ∑ i, vecMulVec (tetrahedronCenteredVertex (σ i)) (tetrahedronCenteredVertex i) :=
  (rfl)

/-- $`R_{\sigma}` maps the centred vertex $`q_j` to $`q_{\sigma j}`. -/
@[simp]
theorem tetrahedronSymmetryMatrix_mulVec (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    tetrahedronSymmetryMatrix σ *ᵥ tetrahedronCenteredVertex j =
      tetrahedronCenteredVertex (σ j) :=
  sum_vecMulVec_perm_mulVec_tetrahedronCenteredVertex σ j

/-- $`R_{\sigma}` maps the edge vector $`p_i - p_j` to $`p_{\sigma i} - p_{\sigma j}`. -/
theorem tetrahedronSymmetryMatrix_mulVec_sub (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    tetrahedronSymmetryMatrix σ *ᵥ (tetrahedronVertex i - tetrahedronVertex j) =
      tetrahedronVertex (σ i) - tetrahedronVertex (σ j) := by
  have (i j : Fin 4) : tetrahedronVertex i - tetrahedronVertex j =
      tetrahedronCenteredVertex i - tetrahedronCenteredVertex j := by
    simp [tetrahedronCenteredVertex]
  rw [this, this, mulVec_sub, tetrahedronSymmetryMatrix_mulVec, tetrahedronSymmetryMatrix_mulVec]

/-- $`R_{\sigma}^T = R_{\sigma^{-1}}`. -/
@[simp]
theorem transpose_tetrahedronSymmetryMatrix (σ : Equiv.Perm (Fin 4)) :
    (tetrahedronSymmetryMatrix σ)ᵀ = tetrahedronSymmetryMatrix σ⁻¹ := by
  simp only [tetrahedronSymmetryMatrix_apply, transpose_sum, transpose_vecMulVec]
  exact (Equiv.sum_comp σ⁻¹ _).symm.trans (by simp)

/-- Each $`R_{\sigma}` is an orthogonal matrix. -/
theorem tetrahedronSymmetryMatrix_mem_orthogonalGroup (σ : Equiv.Perm (Fin 4)) :
    tetrahedronSymmetryMatrix σ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', transpose_tetrahedronSymmetryMatrix, ← map_mul,
    inv_mul_cancel, map_one]

/-- A transposition acts on $`\mathbb{R}^3` by the reflection in the plane orthogonal to its edge,
$`R_{(j k)} = 1 - (q_j - q_k)(q_j - q_k)^T`, the edge $`q_j - q_k` having squared length $`2` for
$`j \ne k`. For $`j = k` both sides are the identity. -/
theorem tetrahedronSymmetryMatrix_swap (j k : Fin 4) :
    tetrahedronSymmetryMatrix (Equiv.swap j k) =
      1 - vecMulVec (tetrahedronCenteredVertex j - tetrahedronCenteredVertex k)
        (tetrahedronCenteredVertex j - tetrahedronCenteredVertex k) := by
  rcases eq_or_ne j k with rfl | h
  · simp [← Equiv.Perm.one_def]
  refine ext_of_mulVec_tetrahedronCenteredVertex fun l ↦ ?_
  rw [tetrahedronSymmetryMatrix_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, sub_dotProduct, dotProduct_tetrahedronCenteredVertex,
    dotProduct_tetrahedronCenteredVertex]
  by_cases hj : l = j
  · subst hj
    simp [Ne.symm h]
    module
  by_cases hk : l = k
  · subst hk
    simp [h]
    module
  · simp [Equiv.swap_apply_of_ne_of_ne hj hk, Ne.symm hj, Ne.symm hk]

/-- *A tetrahedral symmetry has determinant $`\operatorname{sgn} \sigma`*: transpositions act by
reflections, of determinant $`-1`. -/
theorem det_tetrahedronSymmetryMatrix (σ : Equiv.Perm (Fin 4)) :
    (tetrahedronSymmetryMatrix σ).det = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  refine Equiv.Perm.swap_induction_on σ (by simp) fun f x y hxy ih ↦ ?_
  rw [map_mul, det_mul, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy,
    tetrahedronSymmetryMatrix_swap, det_one_sub_vecMulVec]
  simp [sub_dotProduct, dotProduct_sub, dotProduct_tetrahedronCenteredVertex, hxy, Ne.symm hxy]
  norm_num

/-- Conjugating the hat matrix $`\hat{\omega}` of $`x \mapsto \omega \times_3 x` by a tetrahedral
symmetry gives the hat matrix of $`R_{\sigma} \omega`, twisted by the sign:
$`R_{\sigma} \hat{\omega} R_{\sigma}^{-1} = \operatorname{sgn} \sigma \cdot \widehat{(R_{\sigma} \omega)}`.
So $`R_{\sigma}` preserves the cross product only up to $`\operatorname{sgn} \sigma`. -/
theorem tetrahedronSymmetryMatrix_mul_crossProductMatrix_mul (σ : Equiv.Perm (Fin 4))
    (ω : Fin 3 → ℝ) :
    tetrahedronSymmetryMatrix σ * crossProductMatrix ℝ ω * tetrahedronSymmetryMatrix σ⁻¹ =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) • crossProductMatrix ℝ (tetrahedronSymmetryMatrix σ *ᵥ ω) := by
  rw [← transpose_tetrahedronSymmetryMatrix,
    mul_crossProductMatrix_mul_transpose_of_mem_orthogonalGroup
      (tetrahedronSymmetryMatrix_mem_orthogonalGroup σ), det_tetrahedronSymmetryMatrix]

/-! ### Displacements -/

/-- The representation of $`S_4` on displacements
$`u \in \mathbb{R}^{\operatorname{Fin} 4 \times \operatorname{Fin} 3}`:
$`(\sigma \cdot u)_i = R_{\sigma} u_{\sigma^{-1} i}`, moving the displacement of vertex $`i` to
vertex $`\sigma i` and transforming it by $`R_{\sigma}`
({forward}`curry_tetrahedronDisplacementRep`). -/
noncomputable def tetrahedronDisplacementRep :
    Representation ℝ (Equiv.Perm (Fin 4)) (Fin 4 × Fin 3 → ℝ) where
  toFun σ :=
    { toFun u p := ∑ l, tetrahedronSymmetryMatrix σ p.2 l * u (σ⁻¹ p.1, l)
      map_add' u v := by ext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' c u := by ext p; simp [Finset.mul_sum, mul_left_comm] }
  map_one' := by ext u p; simp [Matrix.one_apply]
  map_mul' σ τ := by
    refine LinearMap.ext fun u ↦ funext fun p ↦ ?_
    simp only [map_mul, Matrix.mul_apply, Finset.sum_mul, mul_apply_eq_comp, LinearMap.coe_mk,
      AddHom.coe_mk, Finset.mul_sum, _root_.mul_inv_rev, Equiv.Perm.mul_apply]
    rw [Finset.sum_comm]
    simp [mul_assoc]

/-- The block of $`\sigma \cdot u` at vertex {lean}`i` is $`R_{\sigma} u_{\sigma^{-1} i}`. -/
@[simp]
theorem curry_tetrahedronDisplacementRep (σ : Equiv.Perm (Fin 4)) (u : Fin 4 × Fin 3 → ℝ)
    (i : Fin 4) :
    Function.curry (tetrahedronDisplacementRep σ u) i =
      tetrahedronSymmetryMatrix σ *ᵥ Function.curry u (σ⁻¹ i) := by
  ext k; rfl

/-- The displacement representation is orthogonal for the standard inner product on
$`\mathbb{R}^{12}`. -/
@[simp]
theorem dotProduct_tetrahedronDisplacementRep (σ : Equiv.Perm (Fin 4))
    (u v : Fin 4 × Fin 3 → ℝ) :
    tetrahedronDisplacementRep σ u ⬝ᵥ tetrahedronDisplacementRep σ v = u ⬝ᵥ v := by
  have hblock (w w' : Fin 4 × Fin 3 → ℝ) :
      w ⬝ᵥ w' = ∑ i, Function.curry w i ⬝ᵥ Function.curry w' i := by
    simp [dotProduct, Fintype.sum_prod_type, Function.curry]
  have hR (a b : Fin 3 → ℝ) :
      tetrahedronSymmetryMatrix σ *ᵥ a ⬝ᵥ tetrahedronSymmetryMatrix σ *ᵥ b = a ⬝ᵥ b := by
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp (tetrahedronSymmetryMatrix_mem_orthogonalGroup σ),
      vecMul_one]
  rw [hblock, hblock]
  simp only [curry_tetrahedronDisplacementRep, hR]
  exact Equiv.sum_comp σ⁻¹ fun i ↦ Function.curry u i ⬝ᵥ Function.curry v i

/-! ### The force matrix -/

/-- The edge vector $`z_{ij} \in \mathbb{R}^{12}`, with block $`p_i - p_j` at vertex {lean}`i`,
block $`p_j - p_i` at vertex {lean}`j` and zeros elsewhere: the gradient of the stretching
$`(p_i - p_j) \cdot (u_i - u_j)` of the edge $`ij`. -/
noncomputable def tetrahedronEdgeVector (i j : Fin 4) : Fin 4 × Fin 3 → ℝ :=
  Function.uncurry (Pi.single i (tetrahedronVertex i - tetrahedronVertex j) -
    Pi.single j (tetrahedronVertex i - tetrahedronVertex j))

/-- The blocks of $`z_{ij}`: $`p_i - p_j` at {lean}`i`, minus the same vector at {lean}`j`. -/
theorem curry_tetrahedronEdgeVector (i j : Fin 4) :
    Function.curry (tetrahedronEdgeVector i j) =
      Pi.single i (tetrahedronVertex i - tetrahedronVertex j) -
        Pi.single j (tetrahedronVertex i - tetrahedronVertex j) :=
  Function.curry_uncurry _

/-- $`z_{ji} = z_{ij}`: the edge vector depends only on the edge. -/
theorem tetrahedronEdgeVector_comm (i j : Fin 4) :
    tetrahedronEdgeVector j i = tetrahedronEdgeVector i j := by
  ext p
  simp only [tetrahedronEdgeVector, Function.uncurry, Pi.sub_apply,
    ← neg_sub (tetrahedronVertex i), Pi.single_neg]
  simp; abel

/-- $`z_{ii} = 0`. -/
@[simp]
theorem tetrahedronEdgeVector_self (i : Fin 4) : tetrahedronEdgeVector i i = 0 := by
  ext p; simp [tetrahedronEdgeVector, Function.uncurry]

/-- The block of $`z_{ij}` at {lean}`i` is $`p_i - p_j`. -/
@[simp]
theorem curry_tetrahedronEdgeVector_left (i j : Fin 4) :
    Function.curry (tetrahedronEdgeVector i j) i = tetrahedronVertex i - tetrahedronVertex j := by
  rw [curry_tetrahedronEdgeVector]
  by_cases h : i = j <;> simp [h]

/-- The block of $`z_{ij}` at {lean}`j` is $`p_j - p_i`. -/
@[simp]
theorem curry_tetrahedronEdgeVector_right (i j : Fin 4) :
    Function.curry (tetrahedronEdgeVector i j) j = tetrahedronVertex j - tetrahedronVertex i := by
  rw [tetrahedronEdgeVector_comm, curry_tetrahedronEdgeVector_left]

/-- The blocks of $`z_{ij}` away from {lean}`i` and {lean}`j` vanish. -/
@[simp]
theorem curry_tetrahedronEdgeVector_of_ne (i j : Fin 4) {m : Fin 4} (hi : m ≠ i) (hj : m ≠ j) :
    Function.curry (tetrahedronEdgeVector i j) m = 0 := by
  simp [curry_tetrahedronEdgeVector, hi, hj]

/-- The symmetries permute the edge vectors: $`\sigma \cdot z_{ij} = z_{\sigma i, \sigma j}`. -/
@[simp]
theorem tetrahedronDisplacementRep_edgeVector (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    tetrahedronDisplacementRep σ (tetrahedronEdgeVector i j) =
      tetrahedronEdgeVector (σ i) (σ j) := by
  ext ⟨m, k⟩
  have := congrFun (curry_tetrahedronDisplacementRep σ (tetrahedronEdgeVector i j) m) k
  simp only [Function.curry_apply] at this
  rw [this]
  simp only [tetrahedronEdgeVector, Function.curry_uncurry, Pi.sub_apply, Pi.single_apply,
    Equiv.Perm.inv_eq_iff_eq, Function.uncurry_apply_pair]
  split_ifs <;> simp [tetrahedronSymmetryMatrix_mulVec_sub]

/-- The force matrix $`H = -\sum_{i<j} z_{ij} z_{ij}^T` of the spring tetrahedron: $`(H u)_i` is
minus the sum, over the edges $`ij` at $`i`, of the stretching $`(p_i - p_j) \cdot (u_i - u_j)`
times $`p_i - p_j`. For springs of stiffness $`\kappa` along the unit edge directions and masses
$`m`, this is the operator of the linearized equation of motion $`u'' = (\kappa / (2m)) H u` of the
cited handout, the $`2` being the squared edge length
({name}`dotProduct_self_tetrahedronVertex_sub`); that equation itself is not derived here. -/
noncomputable def tetrahedronSpringMatrix : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ :=
  -∑ i, ∑ j ∈ Finset.Ioi i, vecMulVec (tetrahedronEdgeVector i j) (tetrahedronEdgeVector i j)

/-- Summing over ordered pairs counts each edge twice: $`2 H = -\sum_{i,j} z_{ij} z_{ij}^T`. -/
theorem two_smul_tetrahedronSpringMatrix :
    (2 : ℝ) • tetrahedronSpringMatrix =
      -∑ i, ∑ j, vecMulVec (tetrahedronEdgeVector i j) (tetrahedronEdgeVector i j) := by
  rw [tetrahedronSpringMatrix]
  simp only [Fin.sum_univ_succ, Fin.sum_Ioi_zero, Fin.sum_Ioi_succ, Fin.sum_univ_zero,
    Fin.reduceSucc, tetrahedronEdgeVector_self, vecMulVec_zero, zero_add, add_zero]
  rw [tetrahedronEdgeVector_comm 1 0, tetrahedronEdgeVector_comm 2 0,
    tetrahedronEdgeVector_comm 3 0, tetrahedronEdgeVector_comm 2 1,
    tetrahedronEdgeVector_comm 3 1, tetrahedronEdgeVector_comm 3 2]
  module

/-- The force matrix is symmetric. -/
theorem isSymm_tetrahedronSpringMatrix : tetrahedronSpringMatrix.IsSymm := by
  simp [Matrix.IsSymm, tetrahedronSpringMatrix, transpose_sum, transpose_vecMulVec]

/-- The force matrix is negative semidefinite. -/
theorem posSemidef_neg_tetrahedronSpringMatrix : (-tetrahedronSpringMatrix).PosSemidef := by
  rw [tetrahedronSpringMatrix, neg_neg]
  exact Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_sum _ fun j _ ↦ by
    simpa using Matrix.posSemidef_vecMulVec_self_star (tetrahedronEdgeVector i j)

private theorem two_smul_tetrahedronSpringMatrix_mulVec (u : Fin 4 × Fin 3 → ℝ) :
    (2 : ℝ) • (tetrahedronSpringMatrix *ᵥ u) =
      -∑ i, ∑ j, (tetrahedronEdgeVector i j ⬝ᵥ u) • tetrahedronEdgeVector i j := by
  rw [← smul_mulVec, two_smul_tetrahedronSpringMatrix]
  simp [neg_mulVec, sum_mulVec, vecMulVec_mulVec]

/-- The force matrix is $`S_4`-equivariant: $`H (\sigma \cdot u) = \sigma \cdot (H u)`. -/
theorem tetrahedronSpringMatrix_mulVec_displacementRep (σ : Equiv.Perm (Fin 4))
    (u : Fin 4 × Fin 3 → ℝ) :
    tetrahedronSpringMatrix *ᵥ tetrahedronDisplacementRep σ u =
      tetrahedronDisplacementRep σ (tetrahedronSpringMatrix *ᵥ u) := by
  refine smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) ?_
  simp only
  rw [← map_smul, two_smul_tetrahedronSpringMatrix_mulVec,
    two_smul_tetrahedronSpringMatrix_mulVec, map_neg, map_sum, ← Equiv.sum_comp σ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ← tetrahedronDisplacementRep_edgeVector, dotProduct_tetrahedronDisplacementRep]

/-! ### Translation and linear coordinates -/

/-- Every displacement is uniquely a translation plus a linear field on the centred vertices:
$`(t, A) \mapsto (t + A q_i)_i` is a linear equivalence
$`\mathbb{R}^3 \times M_3(\mathbb{R}) \simeq \mathbb{R}^{12}`, with inverse
$`u \mapsto (\tfrac{1}{4} \sum_i u_i, \sum_i u_i q_i^T)`. -/
noncomputable def tetrahedronAffineFieldEquiv :
    ((Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ) ≃ₗ[ℝ] (Fin 4 × Fin 3 → ℝ) where
  toFun x p := x.1 p.2 + (x.2 *ᵥ tetrahedronCenteredVertex p.1) p.2
  map_add' x y := by ext p; simp [add_mulVec]; ring
  map_smul' c x := by ext p; simp [smul_mulVec]; ring
  invFun u := ((4 : ℝ)⁻¹ • ∑ i, Function.curry u i,
    ∑ i, vecMulVec (Function.curry u i) (tetrahedronCenteredVertex i))
  left_inv x := by
    obtain ⟨t, A⟩ := x
    have hc (i : Fin 4) : Function.curry (fun p : Fin 4 × Fin 3 ↦
        t p.2 + (A *ᵥ tetrahedronCenteredVertex p.1) p.2) i =
          t + A *ᵥ tetrahedronCenteredVertex i := rfl
    have ht : ∑ i, vecMulVec t (tetrahedronCenteredVertex i) = 0 := by
      ext k l
      simp only [Matrix.sum_apply, vecMulVec_apply, ← Finset.mul_sum, Matrix.zero_apply]
      rw [← Finset.sum_apply, sum_tetrahedronCenteredVertex, Pi.zero_apply, mul_zero]
    simp only [hc, Finset.sum_add_distrib, add_vecMulVec, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Matrix.mulVec_sum, sum_tetrahedronCenteredVertex, mulVec_zero, add_zero,
      ← eq_sum_vecMulVec_mulVec_tetrahedronCenteredVertex A, ht]
    ext <;> simp
  right_inv u := by
    ext ⟨i, k⟩
    simp only [Matrix.sum_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      sum_dotProduct_tetrahedronCenteredVertex_smul]
    simp [Function.curry]

/-- The field $`(t + A q_i)_i`, read off at vertex $`i` and coordinate $`k`. -/
@[simp]
theorem tetrahedronAffineFieldEquiv_apply (t : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (p : Fin 4 × Fin 3) :
    tetrahedronAffineFieldEquiv (t, A) p = t p.2 + (A *ᵥ tetrahedronCenteredVertex p.1) p.2 :=
  (rfl)

/-- The translation part of {lean}`u` is the mean $`\tfrac{1}{4} \sum_i u_i` and its linear part is
$`\sum_i u_i q_i^T`. -/
@[simp]
theorem tetrahedronAffineFieldEquiv_symm_apply (u : Fin 4 × Fin 3 → ℝ) :
    tetrahedronAffineFieldEquiv.symm u = ((4 : ℝ)⁻¹ • ∑ i, Function.curry u i,
      ∑ i, vecMulVec (Function.curry u i) (tetrahedronCenteredVertex i)) :=
  (rfl)

/-- In the coordinates $`u_i = t + A q_i`, the symmetry {lean}`σ` acts by
$`(t, A) \mapsto (R_{\sigma} t, R_{\sigma} A R_{\sigma}^{-1})`. -/
@[simp]
theorem tetrahedronDisplacementRep_affineFieldEquiv (σ : Equiv.Perm (Fin 4)) (t : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    tetrahedronDisplacementRep σ (tetrahedronAffineFieldEquiv (t, A)) =
      tetrahedronAffineFieldEquiv (tetrahedronSymmetryMatrix σ *ᵥ t,
        tetrahedronSymmetryMatrix σ * A * tetrahedronSymmetryMatrix σ⁻¹) := by
  ext ⟨m, k⟩
  have h := congrFun
    (curry_tetrahedronDisplacementRep σ (tetrahedronAffineFieldEquiv (t, A)) m) k
  simp only [Function.curry_apply] at h
  have hc : Function.curry (tetrahedronAffineFieldEquiv (t, A)) (σ⁻¹ m) =
      t + A *ᵥ tetrahedronCenteredVertex (σ⁻¹ m) := by
    ext l; simp
  rw [h, hc]
  simp [mulVec_add, ← mulVec_mulVec]

/-- The force matrix in the coordinates $`u_i = t + A q_i`: it kills the translation {lean}`t` and
maps {lean}`A` to $`-2 (A + A^T) + 2 \operatorname{diag}(A) - 2 \operatorname{tr}(A) I`. -/
theorem tetrahedronSpringMatrix_mulVec_affineFieldEquiv (t : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    tetrahedronSpringMatrix *ᵥ tetrahedronAffineFieldEquiv (t, A) =
      tetrahedronAffineFieldEquiv
        (0, (-2 : ℝ) • (A + Aᵀ) + (2 : ℝ) • diagonal A.diag - (2 * A.trace) • 1) := by
  ext ⟨m, k⟩
  rw [tetrahedronSpringMatrix]
  simp only [Fin.sum_univ_succ, Fin.sum_Ioi_zero, Fin.sum_Ioi_succ, Fin.sum_univ_zero,
    Fin.reduceSucc]
  fin_cases m <;> fin_cases k <;>
    simp [tetrahedronAffineFieldEquiv_apply, tetrahedronEdgeVector, tetrahedronCenteredVertex_eq,
      tetrahedronVertex, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      Fin.sum_univ_three, vecMulVec_apply, Matrix.trace, Function.uncurry, Pi.single_apply,
      Matrix.one_apply, diagonal_apply] <;> ring

/-! ### The spectrum -/

/-- An eigenbasis of the force matrix in the coordinates $`(t, A)`: three translations, three
infinitesimal rotations, two diagonal trace-zero matrices, three symmetric matrices with zero
diagonal and the identity. -/
private noncomputable def tetrahedronModeCoord :
    Fin 12 → (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ :=
  ![(![1, 0, 0], 0), (![0, 1, 0], 0), (![0, 0, 1], 0),
    (0, !![0, 1, 0; -1, 0, 0; 0, 0, 0]), (0, !![0, 0, 1; 0, 0, 0; -1, 0, 0]),
    (0, !![0, 0, 0; 0, 0, 1; 0, -1, 0]),
    (0, !![1, 0, 0; 0, -1, 0; 0, 0, 0]), (0, !![0, 0, 0; 0, 1, 0; 0, 0, -1]),
    (0, !![0, 1, 0; 1, 0, 0; 0, 0, 0]), (0, !![0, 0, 1; 0, 0, 0; 1, 0, 0]),
    (0, !![0, 0, 0; 0, 0, 1; 0, 1, 0]), (0, 1)]

/-- The eigenvalues of the modes {name}`tetrahedronModeCoord`. -/
private noncomputable def tetrahedronModeEigenvalue : Fin 12 → ℝ :=
  ![0, 0, 0, 0, 0, 0, -2, -2, -4, -4, -4, -8]

private theorem linearIndependent_tetrahedronModeCoord :
    LinearIndependent ℝ tetrahedronModeCoord := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 (k : Fin 3) := congrFun (congrArg Prod.fst hg) k
  have h2 (k l : Fin 3) := congrFun (congrFun (congrArg Prod.snd hg) k) l
  have e0 := h1 0; have e1 := h1 1; have e2 := h1 2
  have e00 := h2 0 0; have e01 := h2 0 1; have e02 := h2 0 2; have e10 := h2 1 0
  have e11 := h2 1 1; have e12 := h2 1 2; have e20 := h2 2 0; have e21 := h2 2 1
  have e22 := h2 2 2
  simp [Fin.sum_univ_succ, tetrahedronModeCoord] at e0 e1 e2 e00 e01 e02 e10 e11 e12 e20 e21 e22
  fin_cases i <;> simp <;> linarith

/-- The normal modes of the spring tetrahedron, as a basis of $`\mathbb{R}^{12}`. -/
private noncomputable def tetrahedronModeBasis : Module.Basis (Fin 12) ℝ (Fin 4 × Fin 3 → ℝ) :=
  (basisOfLinearIndependentOfCardEqFinrank linearIndependent_tetrahedronModeCoord
    (by simp [Module.finrank_matrix])).map tetrahedronAffineFieldEquiv

private theorem tetrahedronSpringMatrix_mulVec_modeBasis (m : Fin 12) :
    tetrahedronSpringMatrix *ᵥ tetrahedronModeBasis m =
      tetrahedronModeEigenvalue m • tetrahedronModeBasis m := by
  simp only [tetrahedronModeBasis, Module.Basis.map_apply,
    coe_basisOfLinearIndependentOfCardEqFinrank]
  have hm : ((0 : Fin 3 → ℝ),
      (-2 : ℝ) • ((tetrahedronModeCoord m).2 + (tetrahedronModeCoord m).2ᵀ) +
        (2 : ℝ) • diagonal (tetrahedronModeCoord m).2.diag -
          (2 * (tetrahedronModeCoord m).2.trace) • 1) =
      tetrahedronModeEigenvalue m • tetrahedronModeCoord m := by
    fin_cases m <;> refine Prod.ext (funext fun i ↦ ?_) (Matrix.ext fun i j ↦ ?_) <;>
      fin_cases i <;> try fin_cases j
    all_goals
      simp [tetrahedronModeCoord, tetrahedronModeEigenvalue, Matrix.trace, Fin.sum_univ_three,
        Function.swap, Matrix.vecHead, Matrix.vecTail]
    all_goals norm_num
  rw [← map_smul, ← hm,
    ← tetrahedronSpringMatrix_mulVec_affineFieldEquiv (tetrahedronModeCoord m).1]

private theorem toMatrix_tetrahedronModeBasis :
    LinearMap.toMatrix tetrahedronModeBasis tetrahedronModeBasis tetrahedronSpringMatrix.mulVecLin =
      diagonal tetrahedronModeEigenvalue := by
  ext i j
  rw [LinearMap.toMatrix_apply, mulVecLin_apply, tetrahedronSpringMatrix_mulVec_modeBasis, map_smul,
    Module.Basis.repr_self]
  by_cases h : i = j <;> simp [h]

/-- The characteristic polynomial of the force matrix is $`X^6 (X + 2)^2 (X + 4)^3 (X + 8)`. -/
theorem charpoly_tetrahedronSpringMatrix :
    tetrahedronSpringMatrix.charpoly =
      Polynomial.X ^ 6 * (Polynomial.X + 2) ^ 2 * (Polynomial.X + 4) ^ 3 *
        (Polynomial.X + 8) := by
  rw [← charpoly_mulVecLin, ← LinearMap.charpoly_toMatrix _ tetrahedronModeBasis,
    toMatrix_tetrahedronModeBasis, charpoly_diagonal]
  simp [Fin.prod_univ_succ, tetrahedronModeEigenvalue, map_ofNat Polynomial.C]
  ring

/-- The eigenspaces of the force matrix have dimensions $`6`, $`2`, $`3` and $`1` for the
eigenvalues $`0`, $`-2`, $`-4` and $`-8`, and every other eigenspace is zero. -/
theorem finrank_eigenspace_tetrahedronSpringMatrix (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin μ) =
      (if μ = 0 then 6 else 0) + (if μ = -2 then 2 else 0) + (if μ = -4 then 3 else 0) +
        (if μ = -8 then 1 else 0) := by
  -- In the eigenbasis the eigenspaces are the maximal generalized eigenspaces, whose dimensions
  -- are the multiplicities of the roots of the characteristic polynomial.
  rw [← Matrix.toLin_toMatrix tetrahedronModeBasis tetrahedronModeBasis
      tetrahedronSpringMatrix.mulVecLin, toMatrix_tetrahedronModeBasis,
    ← maxGenEigenspace_toLin_diagonal_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq,
    ← toMatrix_tetrahedronModeBasis, Matrix.toLin_toMatrix, charpoly_mulVecLin,
    charpoly_tetrahedronSpringMatrix, ← Polynomial.count_roots]
  have hX : (Polynomial.X ^ 6 * (Polynomial.X + 2) ^ 2 * (Polynomial.X + 4) ^ 3 *
      (Polynomial.X + 8) : Polynomial ℝ) = (Polynomial.X - Polynomial.C 0) ^ 6 *
      (Polynomial.X - Polynomial.C (-2)) ^ 2 * (Polynomial.X - Polynomial.C (-4)) ^ 3 *
      (Polynomial.X - Polynomial.C (-8)) := by
    simp [map_ofNat Polynomial.C]
  have hm (a : ℝ) (n : ℕ) := (Polynomial.monic_X_sub_C a).pow n
  rw [hX, Polynomial.roots_mul (((hm _ _).mul (hm _ _)).mul (hm _ _) |>.mul
      (Polynomial.monic_X_sub_C _)).ne_zero,
    Polynomial.roots_mul (((hm _ _).mul (hm _ _)).mul (hm _ _)).ne_zero,
    Polynomial.roots_mul ((hm _ _).mul (hm _ _)).ne_zero]
  simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.count_add,
    Multiset.count_nsmul, Multiset.count_singleton]
  split_ifs <;> simp_all

private theorem mem_eigenspace_iff_affineFieldEquiv (μ : ℝ) (t : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    tetrahedronAffineFieldEquiv (t, A) ∈
        Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin μ ↔
      μ • t = 0 ∧
        (-2 : ℝ) • (A + Aᵀ) + (2 : ℝ) • diagonal A.diag - (2 * A.trace) • 1 = μ • A := by
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply,
    tetrahedronSpringMatrix_mulVec_affineFieldEquiv, ← map_smul,
    tetrahedronAffineFieldEquiv.injective.eq_iff, Prod.smul_mk, Prod.mk.injEq, eq_comm (a := 0)]

/-- The kernel of the force matrix consists of the translations plus the infinitesimal
rotations $`u_i = t + A q_i`, $`A^T = -A`. -/
theorem tetrahedronAffineFieldEquiv_mem_eigenspace_zero_iff (t : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    tetrahedronAffineFieldEquiv (t, A) ∈
        Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin 0 ↔
      Aᵀ = -A := by
  rw [mem_eigenspace_iff_affineFieldEquiv, ← Matrix.ext_iff.eq, ← Matrix.ext_iff.eq]
  constructor <;> intro h <;>
    simp [Fin.forall_fin_succ, Matrix.trace, Fin.sum_univ_three] at h ⊢ <;> grind

/-- The eigenspace of the force matrix for $`-2` consists of the fields $`u_i = A q_i` with
{lean}`A` diagonal of trace zero. -/
theorem tetrahedronAffineFieldEquiv_mem_eigenspace_neg_two_iff (t : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    tetrahedronAffineFieldEquiv (t, A) ∈
        Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-2) ↔
      t = 0 ∧ A.IsDiag ∧ A.trace = 0 := by
  rw [mem_eigenspace_iff_affineFieldEquiv, ← Matrix.ext_iff.eq, Matrix.isDiag_iff_diagonal_diag,
    ← Matrix.ext_iff.eq]
  refine and_congr (by simp) ?_
  constructor <;> intro h <;>
    simp [Fin.forall_fin_succ, Matrix.trace, Fin.sum_univ_three] at h ⊢ <;> grind

/-- The eigenspace of the force matrix for $`-4` consists of the fields $`u_i = A q_i` with
{lean}`A` symmetric with zero diagonal. -/
theorem tetrahedronAffineFieldEquiv_mem_eigenspace_neg_four_iff (t : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    tetrahedronAffineFieldEquiv (t, A) ∈
        Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-4) ↔
      t = 0 ∧ A.IsSymm ∧ A.diag = 0 := by
  rw [mem_eigenspace_iff_affineFieldEquiv, ← Matrix.ext_iff.eq, Matrix.IsSymm,
    ← Matrix.ext_iff.eq]
  refine and_congr (by simp) ?_
  constructor <;> intro h <;>
    simp [Fin.forall_fin_succ, Matrix.trace, Fin.sum_univ_three, funext_iff] at h ⊢ <;> grind

/-- The eigenspace of the force matrix for $`-8` is the breathing line $`u_i = a q_i`. -/
theorem tetrahedronAffineFieldEquiv_mem_eigenspace_neg_eight_iff (t : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    tetrahedronAffineFieldEquiv (t, A) ∈
        Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-8) ↔
      t = 0 ∧ ∃ a : ℝ, A = a • 1 := by
  rw [mem_eigenspace_iff_affineFieldEquiv]
  refine and_congr (by simp) ⟨fun h ↦ ⟨A 0 0, ?_⟩, ?_⟩
  · rw [← Matrix.ext_iff] at h ⊢
    simp [Fin.forall_fin_succ, Matrix.trace, Fin.sum_univ_three] at h ⊢
    grind
  · rintro ⟨a, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.trace] <;> ring

/-- The eigenspaces of the force matrix for $`0`, $`-2`, $`-4` and $`-8` span $`\mathbb{R}^{12}`:
every displacement is a sum of eigenvectors for these eigenvalues. -/
theorem sup_eigenspace_tetrahedronSpringMatrix_eq_top :
    Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin 0 ⊔
        Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-2) ⊔
        Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-4) ⊔
        Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-8) = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← tetrahedronModeBasis.span_eq, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  have hm : tetrahedronModeBasis m ∈
      Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (tetrahedronModeEigenvalue m) := by
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, tetrahedronSpringMatrix_mulVec_modeBasis]
  obtain h | h | h | h : tetrahedronModeEigenvalue m = 0 ∨ tetrahedronModeEigenvalue m = -2 ∨
      tetrahedronModeEigenvalue m = -4 ∨ tetrahedronModeEigenvalue m = -8 := by
    fin_cases m <;> simp [tetrahedronModeEigenvalue]
  all_goals rw [h] at hm
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hm))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hm))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right hm)
  · exact Submodule.mem_sup_right hm

/-- *Distinct eigenspaces of the force matrix are orthogonal*, since $`H` is symmetric
({name}`Matrix.IsSymm.dotProduct_eq_zero_of_mem_eigenspace`). -/
theorem dotProduct_eq_zero_of_mem_eigenspace_tetrahedronSpringMatrix {μ ν : ℝ} (h : μ ≠ ν)
    {u v : Fin 4 × Fin 3 → ℝ} (hu : u ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin μ)
    (hv : v ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin ν) : u ⬝ᵥ v = 0 :=
  isSymm_tetrahedronSpringMatrix.dotProduct_eq_zero_of_mem_eigenspace h hu hv

/-! ### Frequencies and normal-mode motions

A spring of stiffness $`\kappa` along an edge of squared length $`2` between particles of mass $`m`
gives the equation of motion $`u'' = (\kappa / (2m)) H u`. -/

/-- The squared vibrational angular frequencies $`\sqrt{\kappa/m}`, $`\sqrt{2\kappa/m}` and
$`2\sqrt{\kappa/m}` are $`-(\kappa / (2m)) \mu` for the eigenvalues $`\mu = -2`, $`-4` and $`-8` of
the force matrix. -/
private theorem sq_frequencies_tetrahedron {κ m : ℝ} (hκm : 0 ≤ κ / m) :
    √(κ / m) ^ 2 = -(κ / (2 * m) * -2) ∧ √(2 * κ / m) ^ 2 = -(κ / (2 * m) * -4) ∧
      (2 * √(κ / m)) ^ 2 = -(κ / (2 * m) * -8) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sq_sqrt hκm]; field_simp
  · rw [Real.sq_sqrt (by rw [mul_div_assoc]; positivity)]; field_simp; ring
  · rw [mul_pow, Real.sq_sqrt hκm]; field_simp; ring

/-- For stiffness {lean}`κ` and mass {lean}`m` with $`\kappa / m > 0`, the acceleration operator
$`(\kappa / (2m)) H` has the eigenvalue $`-\omega^2`, $`\omega \ge 0`, exactly for the zero modes
$`\omega = 0`, with multiplicity $`6`, and for the vibrational angular frequencies
$`\sqrt{\kappa/m}`, $`\sqrt{2\kappa/m}` and $`2\sqrt{\kappa/m}`, with multiplicities $`2`, $`3` and
$`1`. -/
theorem finrank_eigenspace_smul_tetrahedronSpringMatrix {κ m ω : ℝ} (hκm : 0 < κ / m)
    (hω : 0 ≤ ω) :
    Module.finrank ℝ (Module.End.eigenspace
        (((κ / (2 * m)) • tetrahedronSpringMatrix).mulVecLin) (-(ω ^ 2))) =
      (if ω = 0 then 6 else 0) + (if ω = √(κ / m) then 2 else 0) +
        (if ω = √(2 * κ / m) then 3 else 0) + (if ω = 2 * √(κ / m) then 1 else 0) := by
  have hc : κ / (2 * m) ≠ 0 := by
    rw [mul_comm, ← div_div]
    positivity
  obtain ⟨h₂, h₄, h₈⟩ := sq_frequencies_tetrahedron hκm.le
  -- `-ω² / (κ / (2m)) = μ` exactly when `ω` is the frequency `s ≥ 0` with `s² = -(κ / (2m)) μ`.
  have hev {μ s : ℝ} (hs : 0 ≤ s) (h : s ^ 2 = -(κ / (2 * m) * μ)) :
      -(ω ^ 2) / (κ / (2 * m)) = μ ↔ ω = s := by
    rw [← sq_eq_sq₀ hω hs, h, div_eq_iff hc, mul_comm μ, neg_eq_iff_eq_neg]
  rw [← Matrix.toLin'_apply', map_smul, Matrix.toLin'_apply',
    Module.End.eigenspace_smul_eq_div _ hc, finrank_eigenspace_tetrahedronSpringMatrix]
  simp only [hev (μ := 0) le_rfl (by simp), hev (Real.sqrt_nonneg _) h₂,
    hev (Real.sqrt_nonneg _) h₄, hev (by positivity) h₈]

/-- *The motions of the spring tetrahedron.* Let {lean}`u` solve the linearized equation of motion
$`u'' = (\kappa / (2m)) H u`, $`\kappa / m \ge 0`, with initial position $`x_0 + x_2 + x_4 + x_8`
and initial velocity $`y_0 + y_2 + y_4 + y_8`, where $`x_k` and $`y_k` are eigenvectors of $`H` for
$`-k` (such decompositions exist by {name}`TauCeti.sup_eigenspace_tetrahedronSpringMatrix_eq_top`).
Then {lean}`u` is the uniform motion $`x_0 + t y_0` of the zero modes plus the normal-mode
oscillations of angular frequencies $`\sqrt{\kappa/m}`, $`\sqrt{2\kappa/m}` and $`2\sqrt{\kappa/m}`.
-/
theorem eq_normalModeMotion_tetrahedronSpringMatrix {κ m : ℝ} (hκm : 0 ≤ κ / m)
    {u u' : ℝ → Fin 4 × Fin 3 → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' ((κ / (2 * m)) • (tetrahedronSpringMatrix *ᵥ u t)) t)
    {x₀ x₂ x₄ x₈ y₀ y₂ y₄ y₈ : Fin 4 × Fin 3 → ℝ}
    (hx₀ : x₀ ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin 0)
    (hy₀ : y₀ ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin 0)
    (hx₂ : x₂ ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-2))
    (hy₂ : y₂ ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-2))
    (hx₄ : x₄ ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-4))
    (hy₄ : y₄ ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-4))
    (hx₈ : x₈ ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-8))
    (hy₈ : y₈ ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-8))
    (h₀ : u 0 = x₀ + x₂ + x₄ + x₈) (h₀' : u' 0 = y₀ + y₂ + y₄ + y₈) (t : ℝ) :
    u t = x₀ + t • y₀ + normalModeMotion √(κ / m) x₂ y₂ t +
      normalModeMotion √(2 * κ / m) x₄ y₄ t + normalModeMotion (2 * √(κ / m)) x₈ y₈ t := by
  let A : (Fin 4 × Fin 3 → ℝ) →L[ℝ] Fin 4 × Fin 3 → ℝ :=
    LinearMap.toContinuousLinearMap (((κ / (2 * m)) • tetrahedronSpringMatrix).mulVecLin)
  have hA (v : Fin 4 × Fin 3 → ℝ) : A v = (κ / (2 * m)) • (tetrahedronSpringMatrix *ᵥ v) := by
    simp [A]
  -- An eigenvector of `H` for `μ` is an eigenvector of `A` for `-ω²` when `ω² = -(κ / (2m)) μ`.
  have key {μ ω : ℝ} {v : Fin 4 × Fin 3 → ℝ}
      (hv : v ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin μ)
      (hω : ω ^ 2 = -(κ / (2 * m) * μ)) : A v = -(ω ^ 2) • v := by
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hv
    rw [hA, hv, smul_smul, hω, neg_neg]
  obtain ⟨h₁, h₂, h₃⟩ := sq_frequencies_tetrahedron hκm
  have h := eq_sum_normalModeMotion (A := A) (ω := ![0, √(κ / m), √(2 * κ / m), 2 * √(κ / m)])
    (x := ![x₀, x₂, x₄, x₈]) (y := ![y₀, y₂, y₄, y₈])
    (fun i ↦ by fin_cases i; exacts [key hx₀ (by simp), key hx₂ h₁, key hx₄ h₂, key hx₈ h₃])
    (fun i ↦ by fin_cases i; exacts [key hy₀ (by simp), key hy₂ h₁, key hy₄ h₂, key hy₈ h₃])
    hu (fun t ↦ by simpa [hA] using hu' t) (by simp [h₀, Fin.sum_univ_four])
    (by simp [h₀', Fin.sum_univ_four])
  rw [h]
  simp [Fin.sum_univ_four]

end TauCeti
