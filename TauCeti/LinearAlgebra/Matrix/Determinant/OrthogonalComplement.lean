/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobi's identity for the orthogonal complement of a frame

Let $`A` be a commutative ring with a ring endomorphism $`\sigma` (of any type $`S` of ring
homomorphisms), and write $`M^{\mathsf H} = (\operatorname{map}(M, \sigma))^{\mathsf T}`. Let $`J`
be a square matrix indexed by $`\nu` and $`g` a square matrix such that $`G = g^{\mathsf H} J g` has
a left inverse $`H`. Split the columns of $`g` along an equivalence
$`e : \beta \oplus \alpha \simeq \nu` into a frame $`n = g_{\cdot, \beta}` and the rest, and put
$`k = g H_{\cdot, \alpha}`; its columns are a basis of the $`J`-orthogonal complement of the columns
of $`n` ({module -checked}`TauCeti.LinearAlgebra.Matrix.OrthogonalComplement`). Then

* *Jacobi's identity*: $`\det(k^{\mathsf H} J k) = \sigma(\det H \cdot \det(n^{\mathsf H} J n))`
  ({forward}`Matrix.det_transpose_map_mul_mul_eq_map_det_mul_det`). Indeed
  $`k^{\mathsf H} J k = (H^{\mathsf H})_{\alpha, \alpha}`, and Jacobi's complementary-minor identity
  gives $`\det H_{\alpha, \alpha} = \det H \cdot \det G_{\beta, \beta}` with
  $`G_{\beta, \beta} = n^{\mathsf H} J n`. If $`\sigma` is an involution and $`J` is
  $`\sigma`-hermitian, $`J^{\mathsf H} = J`, both determinants are fixed by $`\sigma`, and
  $`\det(k^{\mathsf H} J k) = \det H \cdot \det(n^{\mathsf H} J n)`
  ({forward}`Matrix.det_transpose_map_mul_mul_eq_det_mul_det`).

Over a ring whose unimodular frames complete to invertible matrices, this applies to every frame
$`n` with a left inverse when $`J` is invertible: completing $`n` to an invertible $`g` makes
$`g^{\mathsf H} J g` invertible, which supplies $`H`. Together with the change of basis
$`\det((k C)^{\mathsf H} J (k C)) = \sigma(\det C) \cdot \det(k^{\mathsf H} J k) \cdot \det C`
({name}`Matrix.det_transpose_map_mul_mul_mul`) it compares the Gram determinant of a matrix $`F`
whose columns are $`J`-orthogonal to $`n` with that of $`n`.

For a frame given together with its annihilator, rather than by a completion to a square matrix, the
identity reads
$`\det(L(S, N)) \cdot \det(Y(X)) = \det S \cdot (\det(L(N)) \cdot \det(Y(S^{-1}, X)))` for
$`L X = 0` and $`Y N = 0`, over any commutative ring.

Over a commutative star ring, the same frames give Jacobi's identity with an added block. For $`J`
hermitian with $`J J' = 1`, $`k` with a left inverse $`L`, $`n` with $`n^{\mathsf H} J k = 0`, a
$`\nu \times \rho` matrix $`p` and a unit $`c`, put $`Q = J' L^{\mathsf H}`,
$`X = (k - Q | c^{-1} p)`, $`Y = (k^{\mathsf H} J ; p^{\mathsf H} J (1 - Q k^{\mathsf H} J))` and
$`H = J (1 + X Y)`. Conjugating $`H` by $`B = (Q \mid n)` gives
$`\det(n^{\mathsf H} (J + c^{-1} J p p^{\mathsf H} J) n)`, since $`B^{\mathsf H} H B` is block upper
triangular with diagonal blocks $`1` and $`n^{\mathsf H} (J + c^{-1} J p p^{\mathsf H} J) n`, while
$`\det H \cdot c^{|\rho|} = \det J \cdot \det N_0` for the Gram matrix
$`N_0 = (k \mid p)^{\mathsf H} J (k \mid p)` with $`c` added on the diagonal of the block of $`p`,
by $`\det(1 + X(Y)) = \det(1 + Y(X))`. Here $`k^{\mathsf H} J` is a left inverse of $`Q`.

## Main results

* {forward}`Matrix.det_transpose_map_mul_mul_eq_map_det_mul_det`,
  {forward}`Matrix.det_transpose_map_mul_mul_eq_det_mul_det`: Jacobi's identity between the Gram
  determinants of $`n` and of $`k`, in twisted form and for a hermitian $`J`.
* {forward}`Matrix.det_mul_mul_mul_det_mul_eq`: the identity for a frame and its annihilator.
* {forward}`Matrix.det_conjTranspose_fromCols_mul_mul_one_add_mul_mul_fromCols`,
  {forward}`Matrix.det_mul_one_add_fromCols_mul_fromRows_mul_pow`: Jacobi's identity with an added
  block, in matrix form: the two determinant identities for $`H = J (1 + X Y)`.

## References

* C. G. J. Jacobi, _De formatione et proprietatibus determinantium_, Journal fuer die reine und
  angewandte Mathematik 22 (1841), 285-318.
* The added-block identity is adapted from the source's lemma on the genus index, the orthogonal
  determinant and the squared submodule index in
  [src/Lib/General/NumberTheory/LatticeCovolumes.lean][LatticeCovolumes] of
  https://github.com/leanprover-community/riemann-hypothesis at commit
  [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean).

[LatticeCovolumes]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/General/NumberTheory/LatticeCovolumes.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Equiv

namespace Matrix

variable {A : Type*} [CommRing A] {S : Type*} [FunLike S A A] {σ : S}
  {ν β α : Type*} [Fintype ν] [DecidableEq ν] {J g H : Matrix ν ν A}

/-- *Jacobi's identity for the orthogonal complement of a frame, twisted form.* Let $`H \cdot G = 1`
for $`G = g^{\mathsf H} J g`, where $`M^{\mathsf H} = (\operatorname{map}(M, \sigma))^{\mathsf T}`,
and split the columns along $`e : \beta \oplus \alpha \simeq \nu` into the frame
$`n = g_{\cdot, \beta}` and the basis $`k = g H_{\cdot, \alpha}` of its {lean}`J`-orthogonal
complement. Then $`\det(k^{\mathsf H} J k) = \sigma(\det H \cdot \det(n^{\mathsf H} J n))`:
$`k^{\mathsf H} J k` is the block $`(H^{\mathsf H})_{\alpha, \alpha}`, and Jacobi's
complementary-minor identity gives $`\det H_{\alpha, \alpha} = \det H \cdot \det G_{\beta, \beta}`.
-/
theorem det_transpose_map_mul_mul_eq_map_det_mul_det [RingHomClass S A A] [Fintype β]
    [DecidableEq β] [Fintype α] [DecidableEq α] (hH : H * ((g.map σ)ᵀ * J * g) = 1)
    (e : β ⊕ α ≃ ν) :
    det (((g * H.submatrix id (e ∘ Sum.inr)).map σ)ᵀ * J * (g * H.submatrix id (e ∘ Sum.inr))) =
      σ (H.det *
        det (((g.submatrix id (e ∘ Sum.inl)).map σ)ᵀ * J * g.submatrix id (e ∘ Sum.inl))) := by
  set G := (g.map σ)ᵀ * J * g with hG_def
  -- `kᴴ J k` is the block `(Hᴴ G H)_{α, α} = (Hᴴ)_{α, α}`, since `G H = 1`.
  have hk : ((g * H.submatrix id (e ∘ Sum.inr)).map σ)ᵀ * J * (g * H.submatrix id (e ∘ Sum.inr)) =
      ((H.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).map σ)ᵀ := by
    have h := transpose_map_mul_mul_mul (σ : A →+* A) J g H
    simp only [RingHom.coe_coe] at h
    -- `k` is the block of columns `e (α)` of `g H`
    rw [show g * H.submatrix id (e ∘ Sum.inr) = (g * H).submatrix id (e ∘ Sum.inr) by
        simpa only [Equiv.coe_refl, submatrix_id_id] using
          submatrix_mul_equiv g H id (Equiv.refl ν) (e ∘ Sum.inr),
      transpose_map_submatrix_mul_mul_submatrix, h, ← hG_def,
      Matrix.mul_assoc, mul_eq_one_comm.1 hH, Matrix.mul_one, ← submatrix_map, transpose_submatrix]
  have hJac := det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl H G hH e 1 1
  simp only [Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Perm.coe_one,
    Function.id_comp] at hJac
  have hdet := RingHom.map_det (σ : A →+* A) (H.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))
  simp only [RingHom.coe_coe, RingHom.mapMatrix_apply] at hdet
  -- the block `G_{β, β}` is `nᴴ J n`
  rw [hk, det_transpose, ← hdet, hJac, transpose_map_submatrix_mul_mul_submatrix]

/-- *Jacobi's identity for the orthogonal complement of a frame.* Let {lean}`σ` be an involution and
{lean}`J` be {lean}`σ`-hermitian, $`J^{\mathsf H} = J` for
$`M^{\mathsf H} = (\operatorname{map}(M, \sigma))^{\mathsf T}`; let $`H \cdot G = 1` for
$`G = g^{\mathsf H} J g`, and split the columns along $`e : \beta \oplus \alpha \simeq \nu` into the
frame $`n = g_{\cdot, \beta}` and the basis $`k = g H_{\cdot, \alpha}` of its {lean}`J`-orthogonal
complement. Then $`\det(k^{\mathsf H} J k) = \det H \cdot \det(n^{\mathsf H} J n)`: the twisted form
{name}`Matrix.det_transpose_map_mul_mul_eq_map_det_mul_det`, where both determinants are fixed by
{lean}`σ`. -/
theorem det_transpose_map_mul_mul_eq_det_mul_det [RingHomClass S A A] [Fintype β] [DecidableEq β]
    [Fintype α] [DecidableEq α]
    (hσ : Function.Involutive σ) (hJ : (J.map σ)ᵀ = J) (hH : H * ((g.map σ)ᵀ * J * g) = 1)
    (e : β ⊕ α ≃ ν) :
    det (((g * H.submatrix id (e ∘ Sum.inr)).map σ)ᵀ * J * (g * H.submatrix id (e ∘ Sum.inr))) =
      H.det * det (((g.submatrix id (e ∘ Sum.inl)).map σ)ᵀ * J * g.submatrix id (e ∘ Sum.inl)) := by
  -- `H` is hermitian: `Hᴴ` is a second left inverse of the hermitian `gᴴ J g`
  have hHh : (H.map σ)ᵀ = H := by
    have hG := transpose_map_transpose_map_mul_mul hσ J g g
    rw [hJ] at hG
    refine left_inv_eq_left_inv ?_ hH
    simpa only [transpose_map, RingHom.coe_coe, hG] using
      transpose_map_mul_transpose_map_eq_one_of_mul_eq_one (σ : A →+* A) (mul_eq_one_comm.1 hH)
  rw [det_transpose_map_mul_mul_eq_map_det_mul_det hH e, map_mul,
    map_det_eq_det_of_transpose_map_eq hHh,
    map_det_eq_det_of_transpose_map_eq (by rw [transpose_map_transpose_map_mul_mul hσ, hJ])]

section Frame

variable {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

/-- *Jacobi's identity for a frame and its annihilator.* Let {lean}`S * W = 1`, let the number of
columns of {lean}`N` (and of rows of {lean}`L`) be complementary to that of {lean}`X` (and of
{lean}`Y`), along $`e : m \oplus p \simeq \nu`, and let $`L X = 0` and $`Y N = 0`. Then
$`\det(L(S, N)) \cdot \det(Y(X)) = \det S \cdot (\det(L(N)) \cdot \det(Y(W, X)))`. The matrix
{lean}`S` need not be symmetric, and the products {lean}`L * N`, {lean}`Y * X` need be neither
symmetric nor invertible. -/
theorem det_mul_mul_mul_det_mul_eq {S W : Matrix ν ν A} (hSW : S * W = 1) (e : m ⊕ p ≃ ν)
    {L : Matrix m ν A} {N : Matrix ν m A} {Y : Matrix p ν A} {X : Matrix ν p A}
    (hLX : L * X = 0) (hYN : Y * N = 0) :
    (L * S * N).det * (Y * X).det = S.det * ((L * N).det * (Y * W * X).det) := by
  -- with `V = (L; Y)` and `U = (N | W X)`, the matrices `V S U` and `V U` are block triangular
  set V := fromRows L Y
  set U := fromCols N (W * X)
  -- determinants of the square reindexings of `V` and `U`
  have hV (T : Matrix ν ν A) : (V * T * U).det =
      (V.submatrix id e).det * T.det * (U.submatrix e id).det := by
    rw [← det_submatrix_equiv_self e T, ← det_mul, ← det_mul, submatrix_mul_equiv,
      submatrix_mul_equiv, submatrix_id_id]
  have h1 : (V * S * U).det = (L * S * N).det * (Y * X).det := by
    have h : V * S * U = fromBlocks (L * S * N) 0 (Y * S * N) (Y * X) := by
      rw [fromRows_mul, fromRows_mul_fromCols]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc S W, hSW, Matrix.one_mul, hLX]
    rw [h, det_fromBlocks_zero₁₂]
  have h2 : (V * (1 : Matrix ν ν A) * U).det = (L * N).det * (Y * W * X).det := by
    have h : V * (1 : Matrix ν ν A) * U = fromBlocks (L * N) (L * (W * X)) 0 (Y * W * X) := by
      rw [Matrix.mul_one, fromRows_mul_fromCols, hYN, Matrix.mul_assoc Y]
    rw [h, det_fromBlocks_zero₂₁]
  rw [← h1, ← h2, hV, hV, det_one]
  ring

end Frame

section Star

variable [StarRing A] {ρ : Type*} [Fintype β] [DecidableEq β] [Fintype α] [DecidableEq α]
  [Fintype ρ] [DecidableEq ρ]

omit [DecidableEq ρ] in
/-- *Jacobi's identity with an added block, the form on {lean}`n`.* Let {lean}`J` be hermitian with
$`J J' = 1`; let $`k : \nu \times \alpha` have a left inverse {lean}`L`, and $`n : \nu \times \beta`
satisfy {forward_lean}`nᴴ J k = 0`. For a $`\nu \times \rho` matrix {lean}`p` and a scalar
{lean}`a`, put $`Q = J' L^{\mathsf H}`, $`X = (k - Q \mid a p)` and
$`Y = (k^{\mathsf H} J ; p^{\mathsf H} J (1 - Q k^{\mathsf H} J))`. Then conjugating
$`H = J (1 + X Y)` by $`B = (Q \mid n)` gives
$`\det(B^{\mathsf H} H B) = \det(n^{\mathsf H} (J + a J p p^{\mathsf H} J) n)`: $`B^{\mathsf H} H B`
is block upper triangular with diagonal blocks $`1` and
$`n^{\mathsf H} (J + a J p p^{\mathsf H} J) n`. -/
theorem det_conjTranspose_fromCols_mul_mul_one_add_mul_mul_fromCols {J J' : Matrix ν ν A}
    {k : Matrix ν α A} {L : Matrix α ν A} {n : Matrix ν β A} (hJ : J.IsHermitian)
    (hJJ' : J * J' = 1) (hLk : L * k = 1) (hnk : nᴴ * J * k = 0) (p : Matrix ν ρ A) (a : A) :
    det ((fromCols (J' * Lᴴ) n)ᴴ * (J * (1 + fromCols (k - J' * Lᴴ) (a • p) *
        fromRows (kᴴ * J) (pᴴ * J * (1 - J' * Lᴴ * (kᴴ * J))))) * fromCols (J' * Lᴴ) n) =
      det (nᴴ * (J + a • (J * p * pᴴ * J)) * n) := by
  set P := kᴴ * J
  set Q := J' * Lᴴ
  set X := fromCols (k - Q) (a • p)
  set Y := fromRows P (pᴴ * J * (1 - Q * P))
  have hPQ : P * Q = 1 := conjTranspose_mul_mul_mul_conjTranspose_eq_one hJJ' hLk
  have hPn : P * n = 0 := hJ.conjTranspose_mul_mul_eq_zero_of_eq_zero hnk
  have hQk : Qᴴ * J * k = 1 := hJ.conjTranspose_mul_mul_eq_one_of_eq_one hPQ
  -- `H Q = J k` and `H n = (J + a J p pᴴ J) n`
  have hHQ : J * (1 + X * Y) * Q = J * k := by
    simp [X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub,
      hPQ, fromCols_mul_fromRows]
  have hHn : J * (1 + X * Y) * n = (J + a • (J * p * pᴴ * J)) * n := by
    simp [X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub,
      hPn, fromCols_mul_fromRows]
  have hB : (fromCols Q n)ᴴ * (J * (1 + X * Y)) * fromCols Q n =
      fromBlocks 1 (Qᴴ * ((J + a • (J * p * pᴴ * J)) * n)) 0
        (nᴴ * ((J + a • (J * p * pᴴ * J)) * n)) := by
    rw [Matrix.mul_assoc, mul_fromCols, hHQ, hHn]
    simp [conjTranspose_fromCols_eq_fromRows_conjTranspose, ← Matrix.mul_assoc, hQk, hnk]
  rw [hB, det_fromBlocks_zero₂₁, det_one, one_mul]
  simp only [Matrix.mul_assoc]

/-- *Jacobi's identity with an added block, the Gram matrix.* Let $`J J' = 1` and let
$`k : \nu \times \alpha` have a left inverse {lean}`L`. For a $`\nu \times \rho` matrix {lean}`p`
and a unit {lean}`c`, put $`Q = J' L^{\mathsf H}`, $`X = (k - Q | c^{-1} p)` and
$`Y = (k^{\mathsf H} J ; p^{\mathsf H} J (1 - Q k^{\mathsf H} J))`. Then $`H = J (1 + X Y)`
satisfies $`\det H \cdot c^{|\rho|} = \det J \cdot \det N_0`, where $`N_0` is the Gram matrix
$`(k \mid p)^{\mathsf H} J (k \mid p)` with {lean}`c` added on the diagonal of the block of
{lean}`p`: $`\det(1 + X(Y)) = \det(1 + Y(X))`, and $`1 + Y X` is $`N_0` up to block triangular
factors of determinants $`1` and $`(c^{-1})^{|\rho|}`. -/
theorem det_mul_one_add_fromCols_mul_fromRows_mul_pow {J J' : Matrix ν ν A} {k : Matrix ν α A}
    {L : Matrix α ν A} (hJJ' : J * J' = 1) (hLk : L * k = 1) (p : Matrix ν ρ A) (c : Aˣ) :
    det (J * (1 + fromCols (k - J' * Lᴴ) (((c⁻¹ : Aˣ) : A) • p) *
        fromRows (kᴴ * J) (pᴴ * J * (1 - J' * Lᴴ * (kᴴ * J))))) * (c : A) ^ Fintype.card ρ =
      det J * det ((fromCols k p)ᴴ * J * fromCols k p + fromBlocks 0 0 0 ((c : A) • 1)) := by
  set P := kᴴ * J
  set Q := J' * Lᴴ
  have hPQ : P * Q = 1 := conjTranspose_mul_mul_mul_conjTranspose_eq_one hJJ' hLk
  have hN₀ : (fromCols k p)ᴴ * J * fromCols k p + fromBlocks 0 0 0 ((c : A) • 1) =
      fromBlocks (P * k) (P * p) (pᴴ * J * k) (pᴴ * J * p + (c : A) • 1) := by
    simp only [P, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, mul_fromCols,
      fromCols_fromRows_eq_fromBlocks, fromBlocks_add, add_zero]
  have hYX : 1 + fromRows P (pᴴ * J * (1 - Q * P)) * fromCols (k - Q) (((c⁻¹ : Aˣ) : A) • p) =
      fromBlocks 1 0 (-(pᴴ * J * Q)) 1 *
        ((fromCols k p)ᴴ * J * fromCols k p + fromBlocks 0 0 0 ((c : A) • 1)) *
        fromBlocks 1 0 0 (((c⁻¹ : Aˣ) : A) • 1) := by
    simp only [hN₀, fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_add, fromBlocks_multiply,
      fromBlocks_inj]
    refine ⟨by simp [Matrix.mul_sub, hPQ], by simp, ?_, ?_⟩
    · simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hPQ]
      abel
    · simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, smul_smul, smul_sub]
      abel
  rw [det_mul, det_one_add_mul_comm, hYX, det_mul, det_mul, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₁₂]
  simp [mul_assoc, ← mul_pow]

end Star

end Matrix
