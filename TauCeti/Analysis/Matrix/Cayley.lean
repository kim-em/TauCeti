/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.CayleyChart
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Cayley
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.Topology.Algebra.Ring.CayleyChart
import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cayley transform of a Hermitian matrix

The *Cayley transform* of a square complex matrix $`A` is $`(1 + i A) (1 - i A)^{-1}`
({forward}`Matrix.cayley`). For a Hermitian matrix $`A` both factors are invertible, since the
eigenvalues of $`A` are real ({forward}`Matrix.IsHermitian.isUnit_det_one_add_I_smul`), and the
Cayley transform is unitary ({forward}`Matrix.IsHermitian.cayley_mem_unitaryGroup`). It commutes
with conjugation by an invertible matrix ({forward}`Matrix.cayley_conj`), and on a real diagonal
matrix it is the diagonal matrix of the Cayley transforms of the entries; for a real number $`x`,
$`(1 + i x) / (1 - i x) = e^{2 i \arctan x}`
({name}`Complex.one_add_mul_I_div_one_sub_mul_I_eq_exp`).

For a real symmetric matrix $`A`, the Cayley transform is the Souriau map $`U U^T` of any unitary
frame $`U` of the Lagrangian graph $`\{x + i A x\}` of $`A` in $`\mathbb{C}^n`, which is how the
Maslov index of paths of graphs is computed
({module -checked}`TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Localization`). Its determinant is
$`z / \operatorname{conj}(z)` for $`z = \det(1 + i(A))` ({forward}`Matrix.IsHermitian.det_cayley`).

The *inverse Cayley transform* $`i (1 - W) (1 + W)^{-1}` ({forward}`Matrix.inverseCayley`) inverts
the Cayley transform on the matrices $`W` with $`1 + W` invertible, which include every Cayley
transform. It sends unitary matrices to Hermitian matrices and symmetric matrices to symmetric
matrices, so a unitary symmetric matrix without the eigenvalue $`-1` is the Cayley transform of
exactly one real symmetric matrix. This is the graph chart of the Lagrangian Grassmannian
({module -checked}`TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.GraphChart`).

## Main definitions

* {forward}`Matrix.cayley`: the Cayley transform $`(1 + i A) (1 - i A)^{-1}`.
* {forward}`Matrix.inverseCayley`: the inverse Cayley transform $`i (1 - W) (1 + W)^{-1}`.

## Main results

* {forward}`Matrix.IsHermitian.isUnit_det_one_add_I_smul`,
  {forward}`Matrix.IsHermitian.isUnit_det_one_sub_I_smul`: $`1 \pm i A` is invertible for Hermitian
  $`A`.
* {forward}`Matrix.IsHermitian.cayley_mul_one_sub_I_smul`: the characterization
  $`\operatorname{cayley}(A) (1 - i A) = 1 + i A`.
* {forward}`Matrix.cayley_eq_inv_mul`: the factors may be taken in either order.
* {forward}`Matrix.IsHermitian.cayley_mem_unitaryGroup`: the Cayley transform of a Hermitian matrix
  is unitary.
* {forward}`Matrix.cayley_conj`: naturality under conjugation.
* {forward}`Matrix.cayley_diagonal_ofReal`: the Cayley transform of a real diagonal matrix.
* {forward}`Matrix.IsHermitian.det_cayley`: the determinant of the Cayley transform.
* {forward}`Matrix.cayley_inverseCayley`, {forward}`Matrix.inverseCayley_cayley`: the two transforms
  are mutually inverse where $`1 + W` and $`1 - i A` are invertible;
  {forward}`Matrix.isUnit_det_one_add_cayley`: every Cayley transform lies in the first of these
  sets.
* {forward}`Matrix.isHermitian_inverseCayley`, {forward}`Matrix.transpose_inverseCayley`: the
  inverse Cayley transform of a unitary matrix is Hermitian, that of a symmetric matrix symmetric.
* {forward}`Matrix.continuousOn_inverseCayley`: continuity where $`1 + W` is invertible.
* {forward}`Matrix.IsHermitian.det_one_add_I_smul_map_ofReal`: for real symmetric $`A` with
  eigenvalues $`\lambda_j`, $`\det(1 + i A) = \prod_j (1 + i \lambda_j)`, and its polar form
  {forward}`Matrix.IsHermitian.det_one_add_I_smul_map_ofReal_eq_mul_exp`:
  $`\det(1 + i A) = \left(\prod_j \sqrt{1 + \lambda_j^2}\right) e^{i \sum_j \arctan \lambda_j}`.
* {forward}`Matrix.IsSymm.inv_one_add_I_smul_map_ofReal`:
  $`(1 + i A)^{-1} = (1 - i A) (1 + A^2)^{-1}` for real symmetric $`A`.
* {forward}`Matrix.IsSymm.trace_inv_one_add_mul_self_mul_vecMulVec_pos`:
  $`tr ((1 + A^2)^{-1} \xi \xi^T) > 0` for real symmetric $`A` and nonzero $`\xi`.

## References

* A. Cayley, _Sur quelques propriétés des déterminants gauches_, J. Reine Angew. Math. *32*
  (1846), 119–123.
* J.-M. Souriau, _Construction explicite de l'indice de Maslov. Applications_, Group theoretical
  methods in physics, Lecture Notes in Physics *50* (1976), 117–148.
-/

public section

open Complex

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The *Cayley transform* $`(1 + i A) (1 - i A)^{-1}` of a square complex matrix. For a Hermitian
matrix it is unitary ({forward}`Matrix.IsHermitian.cayley_mem_unitaryGroup`). -/
noncomputable def cayley (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 + I • A) * (1 - I • A)⁻¹

theorem cayley_def (A : Matrix n n ℂ) : cayley A = (1 + I • A) * (1 - I • A)⁻¹ :=
  (rfl)

@[simp]
theorem cayley_zero : cayley (0 : Matrix n n ℂ) = 1 := by
  simp [cayley]

/-- The Hermitian Cayley transform is the ring Cayley coordinate of $`-i H` relative to $`1`. -/
theorem cayley_eq_cayleyCoord_one (H : Matrix n n ℂ) :
    cayley H = TauCeti.cayleyCoord 1 (-(I • H)) := by
  rw [cayley_def, TauCeti.cayleyCoord_neg, ← nonsing_inv_eq_ringInverse]

/-- *Naturality of the Cayley transform.* Conjugating by an invertible matrix {lean}`P`, with
inverse {lean}`Q`, commutes with the Cayley transform. -/
theorem cayley_conj {P Q : Matrix n n ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (A : Matrix n n ℂ) : cayley (P * A * Q) = P * cayley A * Q := by
  have hconj (s : ℂ) : 1 + s • (P * A * Q) = P * (1 + s • A) * Q := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hPQ, Matrix.mul_smul, Matrix.smul_mul]
  have hinv (B : Matrix n n ℂ) : (P * B * Q)⁻¹ = P * B⁻¹ * Q := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hPQ, inv_eq_left_inv hQP,
      Matrix.mul_assoc]
  have hneg : 1 - I • (P * A * Q) = 1 + (-I) • (P * A * Q) := by rw [neg_smul, sub_eq_add_neg]
  rw [cayley, cayley, hconj, hneg, hconj, hinv, neg_smul, ← sub_eq_add_neg]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]

/-- The Cayley transform of a real diagonal matrix is the diagonal matrix of the points
$`e^{2 i \arctan d_j}` of the circle. -/
theorem cayley_diagonal_ofReal (d : n → ℝ) :
    cayley (diagonal fun j => (d j : ℂ)) =
      diagonal fun j => exp (↑(2 * Real.arctan (d j)) * I) := by
  have hdiag (s : ℂ) : 1 + s • diagonal (fun j => (d j : ℂ)) = diagonal fun j => 1 + s * d j := by
    simp [← diagonal_one, ← diagonal_add, ← diagonal_smul, Pi.smul_def]
  have hneg : 1 - I • diagonal (fun j => (d j : ℂ)) = 1 + (-I) • diagonal fun j => (d j : ℂ) := by
    rw [neg_smul, sub_eq_add_neg]
  have hne (j : n) : 1 + -I * (d j : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  have hinv : (diagonal fun j => 1 + -I * (d j : ℂ))⁻¹ =
      diagonal fun j => (1 + -I * (d j : ℂ))⁻¹ :=
    inv_eq_right_inv <| by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      simp_rw [mul_inv_cancel₀ (hne _)]
  rw [cayley, hneg, hdiag, hdiag, hinv, diagonal_mul_diagonal]
  congr 1
  funext j
  rw [← div_eq_mul_inv, neg_mul, ← sub_eq_add_neg, mul_comm I,
    Complex.one_add_mul_I_div_one_sub_mul_I_eq_exp]

/-- The factors $`1 + i A` and $`1 - i A` of the Cayley transform commute. -/
theorem commute_one_add_I_smul_one_sub_I_smul (A : Matrix n n ℂ) :
    Commute (1 + I • A) (1 - I • A) :=
  ((Commute.one_left _).add_left ((Commute.one_right _).smul_left I)).sub_right
    (((Commute.one_left _).smul_right I).add_left ((Commute.refl A).smul_left I |>.smul_right I))

/-- The two factors of the Cayley transform may be taken in either order:
$`(1 + i A) (1 - i A)^{-1} = (1 - i A)^{-1} (1 + i A)`. -/
theorem cayley_eq_inv_mul (A : Matrix n n ℂ) : cayley A = (1 - I • A)⁻¹ * (1 + I • A) := by
  by_cases hY : IsUnit (1 - I • A).det
  · calc cayley A = (1 - I • A)⁻¹ * ((1 - I • A) * (1 + I • A)) * (1 - I • A)⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hY, Matrix.one_mul, cayley]
      _ = (1 - I • A)⁻¹ * (1 + I • A) := by
          rw [← (commute_one_add_I_smul_one_sub_I_smul A).eq, Matrix.mul_assoc, Matrix.mul_assoc,
            mul_nonsing_inv _ hY, Matrix.mul_one]
  · rw [cayley, nonsing_inv_apply_not_isUnit _ hY, Matrix.mul_zero, Matrix.zero_mul]

namespace IsHermitian

variable {A : Matrix n n ℂ}

/-- For a Hermitian matrix {lean}`A`, the matrix $`1 - i A` is invertible: its eigenvalues
$`1 - i \lambda` have real part $`1`. -/
theorem isUnit_det_one_sub_I_smul (hA : A.IsHermitian) : IsUnit (det (1 - I • A)) := by
  rw [hA.det_one_sub_smul, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro j _ h
  simpa using congrArg re h

/-- For a Hermitian matrix {lean}`A`, the matrix $`1 + i A` is invertible. -/
theorem isUnit_det_one_add_I_smul (hA : A.IsHermitian) : IsUnit (det (1 + I • A)) := by
  rw [← sub_neg_eq_add, ← smul_neg]
  exact hA.neg.isUnit_det_one_sub_I_smul

/-- For a Hermitian matrix {lean}`A`, $`\det(1 - i(A))` is the complex conjugate of
$`\det(1 + i(A))`. -/
theorem det_one_sub_I_smul (hA : A.IsHermitian) :
    det (1 - I • A) = (starRingEnd ℂ) (det (1 + I • A)) := by
  rw [← sub_neg_eq_add, ← neg_smul, hA.det_one_sub_smul, hA.det_one_sub_smul, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [sub_eq_add_neg]

/-- *The Cayley transform of a Hermitian matrix* {lean}`A` is characterized by
$`\operatorname{cayley}(A) (1 - i A) = 1 + i A`. -/
theorem cayley_mul_one_sub_I_smul (hA : A.IsHermitian) : cayley A * (1 - I • A) = 1 + I • A := by
  rw [cayley, Matrix.mul_assoc, nonsing_inv_mul _ hA.isUnit_det_one_sub_I_smul, Matrix.mul_one]

/-- *The Cayley transform of a Hermitian matrix is unitary.* -/
theorem cayley_mem_unitaryGroup (hA : A.IsHermitian) : cayley A ∈ unitaryGroup n ℂ := by
  have hstar : star (1 + I • A) = 1 - I • A := by
    rw [star_add, star_one, star_smul, hA.star_eq, star_def, conj_I, neg_smul, sub_eq_add_neg]
  have hstarInv : star (1 - I • A)⁻¹ = (1 + I • A)⁻¹ := by
    rw [star_eq_conjTranspose, conjTranspose_nonsing_inv, ← star_eq_conjTranspose,
      ← star_star (1 + I • A), hstar]
  rw [mem_unitaryGroup_iff']
  calc star (cayley A) * cayley A
      = star (cayley A) * ((1 - I • A)⁻¹ * (1 + I • A)) :=
        congrArg (star (cayley A) * ·) (cayley_eq_inv_mul A)
    _ = (1 + I • A)⁻¹ * ((1 - I • A) * ((1 - I • A)⁻¹ * (1 + I • A))) := by
        rw [cayley_def, star_mul, hstarInv, hstar, Matrix.mul_assoc]
    _ = 1 := by
        rw [mul_nonsing_inv_cancel_left _ _ hA.isUnit_det_one_sub_I_smul,
          nonsing_inv_mul _ hA.isUnit_det_one_add_I_smul]

/-- *The determinant of the Cayley transform* of a Hermitian matrix is $`z / \operatorname{conj}(z)`
for $`z = \det(1 + i(A))`. -/
theorem det_cayley (hA : A.IsHermitian) :
    det (cayley A) = det (1 + I • A) / (starRingEnd ℂ) (det (1 + I • A)) := by
  rw [cayley, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', hA.det_one_sub_I_smul,
    div_eq_mul_inv]

end IsHermitian

/-! ### The inverse Cayley transform

On the matrices $`W` with $`1 + W` invertible, the Cayley transform is inverted by
$`W \mapsto i (1 - W) (1 + W)^{-1}`. Both maps are read through the ring-level Cayley coordinate
{lean}`TauCeti.cayleyCoord (1 : Matrix n n ℂ)`, which is an involution. -/

/-- The *inverse Cayley transform* $`i (1 - W) (1 + W)^{-1}` of a square complex matrix. Where
$`1 + W` is invertible it inverts {name}`Matrix.cayley` ({forward}`Matrix.cayley_inverseCayley`),
and it sends unitary matrices to Hermitian matrices ({forward}`Matrix.isHermitian_inverseCayley`).
Where $`1 + W` is not invertible its value is $`0`. -/
noncomputable def inverseCayley (W : Matrix n n ℂ) : Matrix n n ℂ :=
  I • ((1 - W) * (1 + W)⁻¹)

theorem inverseCayley_def (W : Matrix n n ℂ) : inverseCayley W = I • ((1 - W) * (1 + W)⁻¹) :=
  (rfl)

/-- The inverse Cayley transform is $`i` times the ring Cayley coordinate of {lean}`W` relative to
$`1`. -/
theorem inverseCayley_eq_smul_cayleyCoord_one (W : Matrix n n ℂ) :
    inverseCayley W = I • TauCeti.cayleyCoord 1 W := by
  rw [inverseCayley_def, TauCeti.cayleyCoord_def, ← nonsing_inv_eq_ringInverse]

/-- The two factors of the inverse Cayley transform may be taken in either order:
$`i (1 - W) (1 + W)^{-1} = i (1 + W)^{-1} (1 - W)`. -/
theorem inverseCayley_eq_smul_inv_mul (W : Matrix n n ℂ) :
    inverseCayley W = I • ((1 + W)⁻¹ * (1 - W)) := by
  rw [inverseCayley_eq_smul_cayleyCoord_one, TauCeti.cayleyCoord_one_eq_ringInverse_mul,
    ← nonsing_inv_eq_ringInverse]

@[simp]
theorem inverseCayley_one : inverseCayley (1 : Matrix n n ℂ) = 0 := by
  simp [inverseCayley_def]

/-- The inverse Cayley transform vanishes where $`1 + W` is not invertible. -/
theorem inverseCayley_of_not_isUnit {W : Matrix n n ℂ} (hW : ¬IsUnit (1 + W).det) :
    inverseCayley W = 0 := by
  rw [inverseCayley_def, nonsing_inv_apply_not_isUnit _ hW, Matrix.mul_zero, smul_zero]

/-- *The inverse Cayley transform* of {lean}`W`, with $`1 + W` invertible, is characterized by
$`(1 + W) \cdot \operatorname{inverseCayley}(W) = i(1 - W)`. -/
theorem one_add_mul_inverseCayley {W : Matrix n n ℂ} (hW : IsUnit (1 + W).det) :
    (1 + W) * inverseCayley W = I • (1 - W) := by
  rw [inverseCayley_eq_smul_inv_mul, Matrix.mul_smul, mul_nonsing_inv_cancel_left _ _ hW]

/-- The right multiplication form $`\operatorname{inverseCayley}(W) (1 + W) = i (1 - W)` of the
defining equation of the inverse Cayley transform. -/
theorem inverseCayley_mul_one_add {W : Matrix n n ℂ} (hW : IsUnit (1 + W).det) :
    inverseCayley W * (1 + W) = I • (1 - W) := by
  rw [inverseCayley_def, Matrix.smul_mul, nonsing_inv_mul_cancel_right _ _ hW]

/-- $`2` is invertible in the ring of complex matrices. -/
private theorem isUnit_two_matrix : IsUnit (2 : Matrix n n ℂ) :=
  (isUnit_iff_ne_zero.2 (two_ne_zero : (2 : ℂ) ≠ 0)).ofNat_of_algebra

/-- {lean}`1 + cayley A` is invertible for every matrix {lean}`A`: where $`1 - i A` is invertible it
is $`2 (1 - i A)^{-1}`, and otherwise the Cayley transform is $`0`. -/
theorem isUnit_det_one_add_cayley (A : Matrix n n ℂ) : IsUnit (1 + cayley A).det := by
  rw [← isUnit_iff_isUnit_det, cayley_eq_cayleyCoord_one]
  exact TauCeti.isUnit_one_add_cayleyCoord_one (isUnit_two_matrix) _

/-- *The inverse Cayley transform inverts the Cayley transform* on the matrices {lean}`W` with
$`1 + W` invertible. -/
theorem cayley_inverseCayley {W : Matrix n n ℂ} (hW : IsUnit (1 + W).det) :
    cayley (inverseCayley W) = W := by
  rw [cayley_eq_cayleyCoord_one, inverseCayley_eq_smul_cayleyCoord_one, smul_smul, I_mul_I,
    neg_one_smul, neg_neg]
  exact TauCeti.cayleyCoord_one_cayleyCoord_one (isUnit_two_matrix)
    ((isUnit_iff_isUnit_det _).2 hW)

/-- *The Cayley transform is inverted by the inverse Cayley transform* on the matrices {lean}`A`
with $`1 - i A` invertible, in particular on Hermitian matrices
({forward}`Matrix.IsHermitian.inverseCayley_cayley`). -/
theorem inverseCayley_cayley {A : Matrix n n ℂ} (hA : IsUnit (1 - I • A).det) :
    inverseCayley (cayley A) = A := by
  rw [inverseCayley_eq_smul_cayleyCoord_one, cayley_eq_cayleyCoord_one,
    TauCeti.cayleyCoord_one_cayleyCoord_one (isUnit_two_matrix)
      (by rwa [← sub_eq_add_neg, isUnit_iff_isUnit_det]),
    smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]

/-- The inverse Cayley transform recovers a Hermitian matrix from its Cayley transform. -/
@[simp]
theorem IsHermitian.inverseCayley_cayley {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    inverseCayley (cayley A) = A :=
  Matrix.inverseCayley_cayley hA.isUnit_det_one_sub_I_smul

/-- *The inverse Cayley transform of a unitary matrix is Hermitian.* -/
theorem isHermitian_inverseCayley {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) :
    (inverseCayley W).IsHermitian := by
  -- The Cayley coordinate of a unitary matrix is skew-Hermitian.
  have h := star_cayleyCoord_one_mul_add_mul_cayleyCoord_one (A := 1) (g := W)
    (by rw [Matrix.mul_one]; exact mem_unitaryGroup_iff'.1 hW)
  rw [mul_one, one_mul] at h
  simp [IsHermitian, inverseCayley_eq_smul_cayleyCoord_one, ← star_eq_conjTranspose,
    eq_neg_of_add_eq_zero_left h]

/-- The inverse Cayley transform of a symmetric matrix is symmetric. -/
theorem transpose_inverseCayley {W : Matrix n n ℂ} (hW : Wᵀ = W) :
    (inverseCayley W)ᵀ = inverseCayley W := by
  conv_rhs => rw [inverseCayley_eq_smul_inv_mul]
  simp [inverseCayley_def, transpose_nonsing_inv, hW]

/-- The inverse Cayley transform is continuous on the matrices $`W` with $`1 + W` invertible. -/
theorem continuousOn_inverseCayley :
    ContinuousOn inverseCayley {W : Matrix n n ℂ | IsUnit (1 + W).det} :=
  ((TauCeti.continuousOn_cayleyCoord.const_smul I).mono
    fun _ hW ↦ (isUnit_iff_isUnit_det _).2 hW).congr
    fun W _ ↦ inverseCayley_eq_smul_cayleyCoord_one W

/-! ### Real symmetric matrices

For a real symmetric matrix $`A`, viewed as a complex matrix, the factor $`1 + i A` of the Cayley
transform has determinant $`\prod_j (1 + i \lambda_j)` over the eigenvalues $`\lambda_j` of $`A`,
and inverse $`(1 - i A) (1 + A^2)^{-1}`. -/

section Real

/-- For a real symmetric matrix {lean}`A` with eigenvalues $`\lambda_j`,
$`\det(1 + i A) = \prod_j (1 + i \lambda_j)`. -/
theorem IsHermitian.det_one_add_I_smul_map_ofReal {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (1 + I • A.map ((↑) : ℝ → ℂ)).det = ∏ j, (1 + (hA.eigenvalues j : ℂ) * I) := by
  have hchar : (A.map ((↑) : ℝ → ℂ)).charpoly =
      ∏ j, (Polynomial.X - Polynomial.C (hA.eigenvalues j : ℂ)) := by
    have hmap : A.map ((↑) : ℝ → ℂ) = A.map Complex.ofRealHom := by
      ext i j
      simp only [map_apply, Complex.ofRealHom_eq_coe]
    rw [hmap, charpoly_map, hA.charpoly_eq, Polynomial.map_prod]
    simp
  have heval := eval_charpoly (A.map ((↑) : ℝ → ℂ)) I
  rw [hchar, Polynomial.eval_prod] at heval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
  have hmat : (1 + I • A.map ((↑) : ℝ → ℂ)) = (-I) • (scalar n I - A.map ((↑) : ℝ → ℂ)) := by
    rw [scalar_apply, ← smul_one_eq_diagonal]
    simp [smul_sub, smul_smul]
  rw [hmat, det_smul, ← heval, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  linear_combination (-1 : ℂ) * I_sq

/-- *Polar form of $`\det(1 + i(A))`.* For a real symmetric matrix {lean}`A` with eigenvalues
$`\lambda_j`,
$`\det(1 + i A) = \left(\prod_j \sqrt{1 + \lambda_j^2}\right) e^{i \sum_j \arctan \lambda_j}`, so
the phase of $`\det(1 + i(A))` is $`\sum_j \arctan \lambda_j`. -/
theorem IsHermitian.det_one_add_I_smul_map_ofReal_eq_mul_exp {A : Matrix n n ℝ}
    (hA : A.IsHermitian) :
    (1 + I • A.map ((↑) : ℝ → ℂ)).det =
      ((∏ j, √(1 + hA.eigenvalues j ^ 2) : ℝ) : ℂ) *
        Complex.exp ((∑ j, Real.arctan (hA.eigenvalues j) : ℝ) * I) := by
  simp_rw [hA.det_one_add_I_smul_map_ofReal, Complex.one_add_mul_I_eq_sqrt_mul_exp,
    Finset.prod_mul_distrib, Complex.ofReal_prod, Complex.ofReal_sum, Finset.sum_mul,
    Complex.exp_sum]

/-- For a real symmetric matrix {lean}`A`, $`(1 + i A)^{-1} = (1 - i A) (1 + A^2)^{-1}`. -/
theorem IsSymm.inv_one_add_I_smul_map_ofReal {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (1 + I • A.map ((↑) : ℝ → ℂ))⁻¹ =
      (1 - I • A.map ((↑) : ℝ → ℂ)) * ((1 + A * A)⁻¹).map ((↑) : ℝ → ℂ) := by
  have h1 : (1 + I • A.map ((↑) : ℝ → ℂ)) * (1 - I • A.map ((↑) : ℝ → ℂ)) =
      (1 + A * A).map ((↑) : ℝ → ℂ) := by
    rw [Matrix.map_add _ Complex.ofReal_add, map_ofReal_mul, map_ofReal_one]
    simp [add_mul, mul_sub, smul_smul]
    abel
  have hpos : (1 + A * A).PosDef := (isHermitian_iff_isSymm.mpr hA).posDef_one_add_mul_self
  refine inv_eq_right_inv ?_
  rw [← Matrix.mul_assoc, h1, ← map_ofReal_mul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hpos.isUnit),
    map_ofReal_one]

/-- For a real symmetric matrix {lean}`A`, the linear functional $`B \mapsto tr ((1 + A^2)^{-1} B)`
is positive on the rank-one matrices $`\xi \xi^T`: $`tr ((1 + A^2)^{-1} \xi \xi^T) > 0` for every
nonzero {lean}`ξ`. -/
theorem IsSymm.trace_inv_one_add_mul_self_mul_vecMulVec_pos {A : Matrix n n ℝ}
    (hA : A.IsSymm) {ξ : n → ℝ} (hξ : ξ ≠ 0) :
    0 < trace ((1 + A * A)⁻¹ * vecMulVec ξ ξ) := by
  have hpos : (1 + A * A).PosDef := (isHermitian_iff_isSymm.mpr hA).posDef_one_add_mul_self
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  simpa using hpos.inv.dotProduct_mulVec_pos hξ

end Real

end Matrix
