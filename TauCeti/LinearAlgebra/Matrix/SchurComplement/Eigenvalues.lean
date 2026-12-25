/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.Order
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvalues of a generalized Schur complement

Let $`M = \begin{pmatrix} A & B \\ B^H & D \end{pmatrix}` be a positive-semidefinite block matrix
over $`\mathbb{R}` or $`\mathbb{C}`, and let $`S = D - B^H G B` be a generalized Schur complement of
$`A`, formed with any generalized inverse $`G` of $`A` (any $`G` with $`A G A = A`). With the
eigenvalues $`\lambda_0 \ge \lambda_1 \ge \cdots` sorted decreasingly and repeated by multiplicity,
the eigenvalues of $`S` are squeezed between those of $`M`:

$`\lambda_{i + \operatorname{rank} A}(M) \le \lambda_i(S) \le \lambda_i(M)` for every
$`i < \operatorname{card} n`,

the left inequality whenever
$`i + \operatorname{rank} A < \operatorname{card} m + \operatorname{card} n`. For a
positive-definite $`A` and $`G = A^{-1}` the shift $`\operatorname{rank} A` is
$`\operatorname{card} m`, and these are interlacing inequalities for the Schur complement $`M / A`
in the sense of Smith.

Both bounds compare $`M` with the padded matrix $`Z = [[0, 0], [0, S]]`, whose sorted eigenvalues
are those of $`S` followed by zeros
({name}`Matrix.PosSemidef.eigenvalues₀_fromBlocks_zero₁₁_zero₁₂_zero₂₁`). Since $`S` is the shorted
matrix of $`M`, $`Z \le M` in the Loewner order, which gives the upper bound. The difference
$`M - Z = \begin{pmatrix} A & B \\ B^H & B^H G B \end{pmatrix}` has rank $`\operatorname{rank} A` by
Guttman's rank formula, so rank interlacing gives the lower bound.

As elsewhere in the Schur-complement API, the results are first stated for any $`U` with
$`A U = B` and the complement $`D - B^H U`; a generalized inverse $`G` gives $`U = G B`.

## Main results

* {forward}`Matrix.IsHermitian.eigenvalues₀_schur_le_of_mul_eq`,
  {forward}`Matrix.PosSemidef.eigenvalues₀_schur_le`: $`\lambda_i(S) \le \lambda_j(M)` for
  $`j \le i`. With $`U`, this needs only a Hermitian $`M` whose block $`A` is positive semidefinite.
* {forward}`Matrix.IsHermitian.eigenvalues₀_le_eigenvalues₀_schur_of_mul_eq`,
  {forward}`Matrix.PosSemidef.eigenvalues₀_le_eigenvalues₀_schur`: $`\lambda_j(M) \le \lambda_i(S)`
  for $`i + \operatorname{rank} A \le j`. With $`U`, this needs only a Hermitian $`M` whose
  complement $`D - B^H U` is positive semidefinite.

## References

* R. L. Smith, _Some interlacing properties of the Schur complement of a Hermitian matrix_,
  Linear Algebra Appl. 177 (1992), 137–144.
* G. P. H. Styan, _Schur complements and linear statistical models_, in Proceedings of the First
  International Tampere Seminar on Linear Statistical Models and their Applications (1983),
  University of Tampere (1985), 37–75.
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜} {U : Matrix m n 𝕜}

/-- *Upper bound for the eigenvalues of a generalized Schur complement.* If
$`M = \begin{pmatrix} A & B \\ B^H & D \end{pmatrix}` is Hermitian, {lean}`A` is positive
semidefinite and $`A \cdot U = B`, then each sorted eigenvalue of {lean}`D - Bᴴ * U` is at most the
sorted eigenvalue of $`M` of the same index: $`\lambda_i(D - B^H U) \le \lambda_j(M)` whenever
$`j \le i`. -/
theorem IsHermitian.eigenvalues₀_schur_le_of_mul_eq (hM : (Matrix.fromBlocks A B Bᴴ D).IsHermitian)
    (hA : A.PosSemidef) (hU : A * U = B) (hS : (D - Bᴴ * U).IsHermitian)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card (m ⊕ n))} (hji : (j : ℕ) ≤ i) :
    hS.eigenvalues₀ i ≤ hM.eigenvalues₀ j := by
  -- Compare with `Z = [[0, 0], [0, D - Bᴴ U]]`: its trailing block is `D - Bᴴ U`, and `Z ≤ M`.
  have hZ : (Matrix.fromBlocks 0 0 0 (D - Bᴴ * U) : Matrix (m ⊕ n) (m ⊕ n) 𝕜).IsHermitian :=
    isHermitian_zero.fromBlocks (by simp) hS
  have hZM : Matrix.fromBlocks 0 0 0 (D - Bᴴ * U) ≤ Matrix.fromBlocks A B Bᴴ D := by
    have h : D - Bᴴ * U ∈ Set.Iic (D - Bᴴ * U) := Set.mem_Iic.2 le_rfl
    rw [← setOf_posSemidef_fromBlocks_sub_eq_Iic hA hU] at h
    exact le_iff.2 h
  let k := Fin.castLE (Fintype.card_le_of_embedding (Function.Embedding.inr (α := m))) i
  calc hS.eigenvalues₀ i = (hZ.submatrix (Function.Embedding.inr (α := m))).eigenvalues₀ i :=
        congrFun (hS.eigenvalues₀_congr (by ext; simp) _) i
    _ ≤ hZ.eigenvalues₀ k := hZ.eigenvalues₀_submatrix_le _ i
    _ ≤ hM.eigenvalues₀ k := hZ.eigenvalues₀_le_eigenvalues₀_of_le hZM k
    _ ≤ hM.eigenvalues₀ j := hM.eigenvalues₀_antitone (Fin.le_def.2 hji)

/-- *Lower bound for the eigenvalues of a generalized Schur complement.* If
$`M = \begin{pmatrix} A & B \\ B^H & D \end{pmatrix}` is Hermitian, $`A \cdot U = B` and
{lean}`D - Bᴴ * U` is positive semidefinite, then the sorted eigenvalues of {lean}`D - Bᴴ * U` are
bounded below by those of $`M` shifted by {lean}`rank A`: $`\lambda_j(M) \le \lambda_i(D - B^H U)`
whenever {lean}`i + rank A ≤ j`. -/
theorem IsHermitian.eigenvalues₀_le_eigenvalues₀_schur_of_mul_eq
    (hM : (Matrix.fromBlocks A B Bᴴ D).IsHermitian) (hU : A * U = B)
    (hS : (D - Bᴴ * U).PosSemidef)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card (m ⊕ n))} (hij : (i : ℕ) + A.rank ≤ j) :
    hM.eigenvalues₀ j ≤ hS.isHermitian.eigenvalues₀ i := by
  have hA : A.IsHermitian := (isHermitian_fromBlocks_iff.1 hM).1
  -- Compare with `Z = [[0, 0], [0, D - Bᴴ U]]`: its leading sorted eigenvalues are those of
  -- `D - Bᴴ U`, and `M - Z = [[A, B], [Bᴴ, Bᴴ U]]` has rank `rank A` by Guttman's formula.
  have hZ : (Matrix.fromBlocks 0 0 0 (D - Bᴴ * U) : Matrix (m ⊕ n) (m ⊕ n) 𝕜).IsHermitian :=
    isHermitian_zero.fromBlocks (by simp) hS.isHermitian
  have hrank :
      (Matrix.fromBlocks A B Bᴴ D - Matrix.fromBlocks 0 0 0 (D - Bᴴ * U)).rank ≤ A.rank := by
    have hsub : Matrix.fromBlocks A B Bᴴ D - Matrix.fromBlocks 0 0 0 (D - Bᴴ * U) =
        Matrix.fromBlocks A B Bᴴ (Bᴴ * U) := by
      simp [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    have hL : Uᴴ * A = Bᴴ := by rw [← hU, conjTranspose_mul, hA.eq]
    rw [hsub, rank_fromBlocks_eq_add_rank_sub_of_mul_eq A hU hL, sub_self, rank_zero, add_zero]
  let k : Fin (Fintype.card (m ⊕ n)) := ⟨i, by rw [Fintype.card_sum]; omega⟩
  calc hM.eigenvalues₀ j ≤ hZ.eigenvalues₀ k := hM.eigenvalues₀_le_of_rank_sub_le hZ hrank hij
    _ = hS.isHermitian.eigenvalues₀ i := by
        rw [hS.eigenvalues₀_fromBlocks_zero₁₁_zero₁₂_zero₂₁ hZ k]
        simp [k]

/-- *Upper bound for the eigenvalues of a generalized Schur complement.* If
$`M = \begin{pmatrix} A & B \\ B^H & D \end{pmatrix}` is positive semidefinite and {lean}`G` is a
generalized inverse of {lean}`A`, that is $`A \cdot G \cdot A = A`, then
$`\lambda_i(D - B^H G B) \le \lambda_j(M)` whenever $`j \le i`. -/
theorem PosSemidef.eigenvalues₀_schur_le {G : Matrix m m 𝕜}
    (hM : (fromBlocks A B Bᴴ D).PosSemidef) (hG : A * G * A = A)
    (hS : (D - Bᴴ * G * B).IsHermitian) {i : Fin (Fintype.card n)}
    {j : Fin (Fintype.card (m ⊕ n))} (hji : (j : ℕ) ≤ i) :
    hS.eigenvalues₀ i ≤ hM.isHermitian.eigenvalues₀ j := by
  have hU : A * (G * B) = B := by rw [← Matrix.mul_assoc, hM.mul_mul_eq_of_fromBlocks hG]
  have hS' : (D - Bᴴ * (G * B)).IsHermitian := by rwa [← Matrix.mul_assoc]
  rw [hS.eigenvalues₀_congr (by rw [Matrix.mul_assoc]) hS']
  exact hM.isHermitian.eigenvalues₀_schur_le_of_mul_eq (by simpa using hM.toBlocks₁₁) hU hS' hji

/-- *Lower bound for the eigenvalues of a generalized Schur complement.* If
$`M = \begin{pmatrix} A & B \\ B^H & D \end{pmatrix}` is positive semidefinite and {lean}`G` is a
generalized inverse of {lean}`A`, that is $`A \cdot G \cdot A = A`, then
$`\lambda_j(M) \le \lambda_i(D - B^H G B)` whenever {lean}`i + rank A ≤ j`. -/
theorem PosSemidef.eigenvalues₀_le_eigenvalues₀_schur {G : Matrix m m 𝕜}
    (hM : (fromBlocks A B Bᴴ D).PosSemidef) (hG : A * G * A = A)
    (hS : (D - Bᴴ * G * B).IsHermitian) {i : Fin (Fintype.card n)}
    {j : Fin (Fintype.card (m ⊕ n))} (hij : (i : ℕ) + A.rank ≤ j) :
    hM.isHermitian.eigenvalues₀ j ≤ hS.eigenvalues₀ i := by
  have hU : A * (G * B) = B := by rw [← Matrix.mul_assoc, hM.mul_mul_eq_of_fromBlocks hG]
  have hS' := ((posSemidef_fromBlocks_iff_of_mul_eq hU).1 hM).2
  rw [hS.eigenvalues₀_congr (by rw [Matrix.mul_assoc]) hS'.isHermitian]
  exact hM.isHermitian.eigenvalues₀_le_eigenvalues₀_schur_of_mul_eq hU hS' hij

end Matrix
