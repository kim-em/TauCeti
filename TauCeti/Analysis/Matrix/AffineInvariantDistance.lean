/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.OperatorMonotone.DaleckiiKrein
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Exp.DividedDifference
import scripts.DocRoles

set_option doc.verso true

/-!
# The affine-invariant distance on positive definite matrices

For positive definite matrices $`A` and $`B`, the *affine-invariant distance* is

$`\delta(A, B) = \|\log (A^{-1/2} B A^{-1/2})\|_F`,

the Frobenius norm of the logarithm of the congruence of $`B` by the inverse square root of $`A`
({forward}`Matrix.riemDist`). It is the distance of the invariant Riemannian metric
$`\langle X, Y\rangle_P = tr (P^{-1} X P^{-1} Y)` on the cone of positive definite matrices, and the
geometric means $`A \#_t B` are the geodesics of that metric.

The eigenvalues of $`A^{-1/2} B A^{-1/2}` are those of $`A^{-1} \cdot B`, so
$`\delta(A, B)^2 = \sum_i (\log \lambda_i)^2` over the eigenvalues $`\lambda_i` of $`A^{-1} \cdot B`
({forward}`Matrix.riemDist_sq_eq_sum_roots`). More generally $`\delta(A, B) = \|\log Y\|_F` for
every Hermitian $`Y` with the characteristic polynomial of $`A^{-1} \cdot B`
({forward}`Matrix.riemDist_eq_norm_cfc_log_of_charpoly_eq`). This gives the invariance of $`\delta`:

* under congruence, $`\delta(X^H A X, X^H B X) = \delta(A, B)` for invertible $`X`, since
  $`(X^H A X)^{-1} (X^H B X) = X^{-1} (A^{-1} B) X`
  ({forward}`Matrix.riemDist_conjTranspose_mul_mul`);
* under inversion, $`\delta(A^{-1}, B^{-1}) = \delta(A, B)` ({forward}`Matrix.riemDist_inv`), and
  under exchange, $`\delta(B, A) = \delta(A, B)` ({forward}`Matrix.riemDist_comm`): both
  $`A \cdot B^{-1}` and $`B^{-1} \cdot A` have the eigenvalues of the inverse of
  $`A^{-1/2} B A^{-1/2}`, and $`\log C^{-1} = -\log C`.

The infinitesimal form of the comparison between $`\delta` and the Frobenius distance of logarithms
is {forward}`Matrix.IsHermitian.frobenius_norm_le_frobenius_norm_cfc_mul_deriv_cfc_exp_mul`: for
Hermitian $`H` and $`K`,

$`\|K\|_F \le \|e^{-H/2} (D \exp(H)(K)) e^{-H/2}\|_F`,

where $`D \exp(H)(K)` is the derivative of $`t \mapsto \exp (H + t \cdot K)` at $`0`. By the
Daleckii–Krein formula, in the eigenbasis of $`H` with eigenvalues $`h_i` the left side has entries
$`K_{ij}` and the right side $`K_{ij} \operatorname{sinh}(u_{ij}) / u_{ij}` with
$`u_{ij} = (h_j - h_i) / 2` (the factor $`1` where $`h_i = h_j`), and
$`\operatorname{sinh}(u) / u \ge 1` ({name}`TauCeti.one_le_exp_mul_dslope_exp_mul_exp`). Along a
path $`\gamma = \exp \eta` of positive definite matrices it bounds the invariant speed
$`\|\gamma^{-1/2} \gamma' \gamma^{-1/2}\|_F` below by $`\|\eta'\|_F`, which, integrated along a
geodesic, is the input to the exponential metric increasing property
$`\|\log A - \log B\|_F \le \delta(A, B)`.

The square root is {name}`CFC.sqrt` and the logarithm {name}`cfc` applied to {name}`Real.log`; the
Frobenius norm is Mathlib's {name}`Matrix.frobeniusNormedAddCommGroup`, available through
{syntax command}`open scoped Matrix.Norms.Frobenius`.

## References

* A. Terras, *Harmonic Analysis on Symmetric Spaces — Higher Rank Spaces, Positive Definite
  Matrices and Generalizations*, 2nd ed., Springer (2016), Section 1.1, (1.11).
* R. Bhatia, _Positive Definite Matrices_, Princeton University Press (2007), Chapter 6
  (Sections 6.1 and 6.2: the Riemannian metric, the infinitesimal exponential metric increasing
  property and the invariance of the distance).
-/

public section

noncomputable section

open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The *affine-invariant distance* $`\delta(A, B) = \|\log (A^{-1/2} B A^{-1/2})\|_F` between
positive definite matrices {lean}`A` and {lean}`B`: the Frobenius norm of the logarithm of the
congruence of {lean}`B` by the inverse square root of {lean}`A`. It is the distance of the invariant
Riemannian metric on the cone of positive definite matrices. -/
def riemDist (A B : Matrix n n 𝕜) : ℝ :=
  ‖cfc Real.log ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)‖

theorem riemDist_def (A B : Matrix n n 𝕜) :
    riemDist A B = ‖cfc Real.log ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)‖ :=
  (rfl)

theorem riemDist_nonneg (A B : Matrix n n 𝕜) : 0 ≤ riemDist A B :=
  norm_nonneg _

/-- The distance from the identity is the Frobenius norm of the logarithm. -/
@[simp]
theorem riemDist_one_left (B : Matrix n n 𝕜) : riemDist 1 B = ‖cfc Real.log B‖ := by
  rw [riemDist_def, CFC.sqrt_one, inv_one, Matrix.one_mul, Matrix.mul_one]

/-- The distance $`\delta(A, B)` is $`\|\log Y\|_F` for every Hermitian matrix {lean}`Y` with the
characteristic polynomial of $`A^{-1} \cdot B`. -/
theorem riemDist_eq_norm_cfc_log_of_charpoly_eq {A B Y : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.IsHermitian) (hY : Y.IsHermitian) (h : Y.charpoly = (A⁻¹ * B).charpoly) :
    riemDist A B = ‖cfc Real.log Y‖ := by
  rw [riemDist_def]
  exact (isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB).frobenius_norm_cfc_eq_of_charpoly_eq hY
    ((hA.charpoly_inv_sqrt_mul_mul_inv_sqrt B).trans h.symm) Real.log

/-- *The eigenvalue formula*: $`\delta(A, B)^2 = \sum_i (\log \lambda_i)^2` over the eigenvalues
$`\lambda_i` of $`A^{-1} \cdot B`, the roots of its characteristic polynomial counted with
multiplicity. -/
theorem riemDist_sq_eq_sum_roots {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    riemDist A B ^ 2 =
      ((A⁻¹ * B).charpoly.roots.map fun z ↦ Real.log (RCLike.re z) ^ 2).sum := by
  rw [riemDist_def,
    (isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB).frobenius_norm_cfc_sq_eq_sum_roots,
    hA.charpoly_inv_sqrt_mul_mul_inv_sqrt B]

/-- The distance from a positive definite matrix to itself is $`0`. -/
theorem riemDist_self {A : Matrix n n 𝕜} (hA : A.PosDef) : riemDist A A = 0 := by
  have h : (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
    simpa only [(isHermitian_inv_sqrt A).eq] using hA.inv_sqrt_mul_mul_conjTranspose_inv_sqrt
  rw [riemDist_def, h, cfc_apply_one, Real.log_one, map_zero, norm_zero]

/-- *Congruence invariance*: $`\delta(X^H A X, X^H B X) = \delta(A, B)` for invertible {lean}`X`. -/
theorem riemDist_conjTranspose_mul_mul {A B X : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.IsHermitian) (hX : IsUnit X) :
    riemDist (Xᴴ * A * X) (Xᴴ * B * X) = riemDist A B := by
  rw [riemDist_def A B]
  refine riemDist_eq_norm_cfc_log_of_charpoly_eq (hA.conjTranspose_mul_mul_same X)
    (isHermitian_conjTranspose_mul_mul X hB) (isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB) ?_
  have hXh : IsUnit Xᴴ.det := (isUnit_iff_isUnit_det _).1 ((isUnit_conjTranspose X).2 hX)
  -- `(Xᴴ A X)⁻¹ (Xᴴ B X) = X⁻¹ (A⁻¹ B) X` is similar to `A⁻¹ B`
  have hsim : (Xᴴ * A * X)⁻¹ * (Xᴴ * B * X) = X⁻¹ * (A⁻¹ * B) * X := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xᴴ⁻¹, nonsing_inv_mul _ hXh, Matrix.one_mul]
  rw [hA.charpoly_inv_sqrt_mul_mul_inv_sqrt B, hsim]
  simpa using (charpoly_units_conj' hX.unit (A⁻¹ * B)).symm

/-- $`\delta(A, B)` is also the Frobenius norm of the logarithm of the inverse of
$`A^{-1/2} B A^{-1/2}`, since $`\log C^{-1} = -\log C`. -/
private theorem riemDist_eq_norm_cfc_log_inv {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    riemDist A B = ‖cfc Real.log ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)⁻¹‖ := by
  rw [riemDist_def, (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).cfc_log_inv, norm_neg]

/-- *Inversion invariance*: $`\delta(A^{-1}, B^{-1}) = \delta(A, B)`. -/
theorem riemDist_inv {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    riemDist A⁻¹ B⁻¹ = riemDist A B := by
  rw [riemDist_eq_norm_cfc_log_inv hA hB]
  refine riemDist_eq_norm_cfc_log_of_charpoly_eq hA.inv.posSemidef hB.inv.isHermitian
    (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).inv.isHermitian ?_
  rw [hA.charpoly_inv_inv_sqrt_mul_mul_inv_sqrt B,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit), charpoly_mul_comm]

/-- *Symmetry*: $`\delta(A, B) = \delta(B, A)`. -/
theorem riemDist_comm {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    riemDist A B = riemDist B A := by
  rw [riemDist_eq_norm_cfc_log_inv hA hB]
  exact (riemDist_eq_norm_cfc_log_of_charpoly_eq hB.posSemidef hA.isHermitian
    (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).inv.isHermitian
    (hA.charpoly_inv_inv_sqrt_mul_mul_inv_sqrt B)).symm

/-- *The infinitesimal bound* behind the exponential metric increasing property: for Hermitian
{lean}`H` and {lean}`K`, $`\|K\|_F \le \|e^{-H/2} (D \exp(H)(K)) e^{-H/2}\|_F`, where
$`D \exp(H)(K)` is the derivative of $`t \mapsto \exp (H + t \cdot K)` at $`0`. -/
theorem IsHermitian.frobenius_norm_le_frobenius_norm_cfc_mul_deriv_cfc_exp_mul
    {H K : Matrix n n 𝕜} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ‖K‖ ≤ ‖cfc (fun x ↦ Real.exp (-x / 2)) H * deriv (fun t : ℝ ↦ cfc Real.exp (H + t • K)) 0 *
      cfc (fun x ↦ Real.exp (-x / 2)) H‖ := by
  set U : Matrix n n 𝕜 := (hH.eigenvectorUnitary : Matrix n n 𝕜)
  set E : Matrix n n 𝕜 := diagonal fun i ↦ ((Real.exp (-hH.eigenvalues i / 2) : ℝ) : 𝕜)
  set L : Matrix n n 𝕜 := TauCeti.loewnerMatrix Real.exp hH.eigenvalues
  set K' : Matrix n n 𝕜 := star U * K * U
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hE : cfc (fun x ↦ Real.exp (-x / 2)) H = U * E * star U := by
    rw [hH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [U, E, Function.comp_def]
  -- By the Daleckii–Krein formula the derivative is `U (L ⊙ K') Uᴴ`, so in the eigenbasis of `H`
  -- the matrix on the right is `E (L ⊙ K') E`.
  have hprod : cfc (fun x ↦ Real.exp (-x / 2)) H *
      deriv (fun t : ℝ ↦ cfc Real.exp (H + t • K)) 0 * cfc (fun x ↦ Real.exp (-x / 2)) H =
      U * (E * (L ⊙ K') * E) * star U := by
    have hD : deriv (fun t : ℝ ↦ cfc Real.exp (H + t • K)) 0 = U * (L ⊙ K') * star U :=
      (hH.hasDerivAt_cfc_add_smul hK fun x _ ↦ Real.differentiableAt_exp).deriv
    rw [hD, hE]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
  have hnormK : ‖K'‖ = ‖K‖ := by
    rw [UnitaryGroup.frobenius_norm_mul_right, ← Unitary.coe_star,
      UnitaryGroup.frobenius_norm_mul_left]
  have hnormP : ‖U * (E * (L ⊙ K') * E) * star U‖ = ‖E * (L ⊙ K') * E‖ := by
    rw [← Unitary.coe_star, UnitaryGroup.frobenius_norm_mul_right,
      UnitaryGroup.frobenius_norm_mul_left]
  rw [hprod, hnormP, ← hnormK, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    frobenius_norm_sq_eq_sum_norm_sq, frobenius_norm_sq_eq_sum_norm_sq]
  -- Entrywise, `E (L ⊙ K') E` multiplies `K'` by the factors `e^(-hᵢ/2) [hᵢ, hⱼ; exp] e^(-hⱼ/2)`.
  gcongr with i _ j _
  have hc := TauCeti.one_le_exp_mul_dslope_exp_mul_exp (hH.eigenvalues i) (hH.eigenvalues j)
  have hentry : (E * (L ⊙ K') * E) i j = ((Real.exp (-hH.eigenvalues i / 2) *
      dslope Real.exp (hH.eigenvalues i) (hH.eigenvalues j) *
      Real.exp (-hH.eigenvalues j / 2) : ℝ) : 𝕜) * K' i j := by
    simp only [E, L, diagonal_mul, mul_diagonal, hadamard_apply, TauCeti.loewnerMatrix_apply]
    push_cast
    ring
  rw [hentry, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (zero_le_one.trans hc)]
  exact le_mul_of_one_le_left (norm_nonneg _) hc

end Matrix
