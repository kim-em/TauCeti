/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Congruence
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix adjugation

This file records dimension-independent consequences of the standard matrix adjugate identities.

The adjugate identity $`\operatorname{adj}(A) \cdot A = \det A \cdot 1` also acts on vectors with
entries in a module: if a family $`v` of elements of an $`R`-module satisfies the linear relations
$`\sum_j A(i, j) \cdot v(j) = 0`, then $`\det A` kills every $`v(k)`
({forward}`Matrix.det_smul_eq_zero_of_sum_smul_eq_zero`). This is the determinant trick behind the
Cayley–Hamilton and Nakayama arguments for finitely generated modules.

It also identifies the adjugate of a matrix $`A` with a right inverse $`B` as $`\det A \cdot B`
({forward}`Matrix.adjugate_eq_det_smul_of_mul_eq_one`); for a unitary matrix, $`B` is the conjugate
transpose. Consequently the adjugate commutes with conjugation by an invertible matrix:
$`\operatorname{adj}(P \cdot A \cdot Q) = P \cdot \operatorname{adj}(A) \cdot Q` when
$`P \cdot Q = 1` ({forward}`Matrix.adjugate_mul_mul_of_mul_eq_one`).

Taking determinants shows that if $`A \cdot B = c \cdot M` for a left-regular scalar $`c` and a
matrix $`M` with left-regular determinant, then $`\det A` and $`\det B` are left-regular
({forward}`Matrix.isLeftRegular_det_left_of_mul_eq_smul`,
{forward}`Matrix.isLeftRegular_det_right_of_mul_eq_smul`). For $`M = 1`
({forward}`Matrix.isLeftRegular_det_left_of_mul_eq_smul_one`,
{forward}`Matrix.isLeftRegular_det_right_of_mul_eq_smul_one`), $`A` and $`B` are then regular
({forward}`Matrix.isRegular_left_of_mul_eq_smul_one`,
{forward}`Matrix.isRegular_right_of_mul_eq_smul_one`). In particular, such scalar quasi-inverses
commute: $`A \cdot B = c \cdot 1 \leftrightarrow B \cdot A = c \cdot 1`
({forward}`Matrix.mul_eq_smul_one_comm`). For $`c = 1` this is {name}`mul_eq_one_comm`; for general
$`c` it compares a form with its $`c`-scaled dual, whose Gram matrix is $`c` times the inverse Gram
matrix. Such inverses up to $`c` are transported by congruence: if $`B_1 = P^T \cdot B_2 \cdot P`
where $`P` has a right inverse $`P'`, and $`B_1 \cdot D_1 = B_2 \cdot D_2 = c \cdot 1`, then
$`D_1 = P' \cdot D_2 \cdot P'^T` ({forward}`Matrix.mul_mul_transpose_eq_of_mul_eq_smul_one`), and
they transport along ring homomorphisms ({forward}`Matrix.map_mul_eq_smul_one`,
{forward}`Matrix.map_mul_eq_smul_one_iff`).

Cramer's rule expresses the determinant of $`A` with one row replaced by $`x` as the dot product of
the corresponding column of $`\operatorname{adj}(A)` with $`x`
({forward}`Matrix.det_updateRow_eq_dotProduct_adjugate`). Summing over the replaced row, or over the
replaced column, gives in both cases {tactic}`trace (adj A * B)`
({forward}`Matrix.sum_det_updateRow_eq_trace_adjugate_mul` and
{forward}`Matrix.sum_det_updateCol_eq_trace_adjugate_mul`): Jacobi's formula for the derivative of
$`\det` at $`A` in the direction $`B`, read row by row or column by column. Replacing a single
column of the identity matrix by $`a` has determinant $`a(i)` ({forward}`Matrix.det_one_updateCol`);
combined with multiplicativity of the determinant, a column relation $`W \cdot a = c \cdot v`
(matrix–vector product) yields
$`\det(W) \cdot a(i) = c \cdot \det(\operatorname{updateCol}(W, i, v))`
({forward}`Matrix.det_mul_apply_eq_mul_det_updateCol_of_mulVec_eq_smul`).

For a matrix indexed by {forward_lean}`Fin (n + 1)`, the corner entry of the adjugate is the leading
principal minor of order $`n` ({forward}`Matrix.adjugate_last_last_eq_det_submatrix_castSucc`). Over
any finite index type, a diagonal entry $`\operatorname{adj}(A, i, i)` is the principal minor of
$`A` away from $`i` ({forward}`Matrix.adjugate_apply_self_eq_det_submatrix`). When the rows of $`A`
other than row $`j` sum to $`0`, column $`j` of the adjugate is constant
({forward}`Matrix.adjugate_apply_eq_adjugate_apply_self_of_sum_eq_zero`); this is how the adjugate
of a Laplacian is computed from its principal minors.

For a singular matrix, $`A \cdot \operatorname{adj}(A) = 0` says that the image of
$`\operatorname{adj}(A)` lies in the kernel of $`A`
({forward}`Matrix.range_adjugate_mulVecLin_le_ker`).

Transporting the determinant trick along a ring homomorphism $`\psi` from $`S` to $`T` shows that if
$`\psi` kills every entry of $`M \cdot s` and maps some coordinate $`s \nu` into
$`\operatorname{nonZeroDivisors}(T)`, then $`\psi(\det M) = 0`
({forward}`RingHom.map_det_eq_zero_of_map_mulVec_eq_zero`). Cramer's rule itself commutes with ring
homomorphisms applied to the entries ({forward}`RingHom.map_cramer`,
{forward}`RingHom.map_cramer_apply`).

When $`\det Q` is a non-zero-divisor, $`Q \cdot L = X` has a solution
$`L \in \operatorname{Matrix}(d, n, R)` if and only if $`\det Q` divides every entry of
$`\operatorname{adj}(Q) \cdot X` ({forward}`Matrix.exists_mul_eq_iff_forall_det_dvd_adjugate_mul`),
equivalently if and only if every left relation $`l \cdot Q = \det Q \cdot g` forces $`\det Q` to
divide $`l \cdot \operatorname{col}_j(X)`
({forward}`Matrix.exists_mul_eq_iff_forall_vecMul_eq_smul_dvd`).

For an $`A`-algebra homomorphism $`O` from $`S` to $`B`, if $`U \cdot U' = e \cdot 1` and
$`U \cdot O(y)` semiconjugates a matrix $`P \in \operatorname{Matrix}(\iota, \iota, A)` to $`Q`,
then {name}`AlgHom.mapMatrix` of $`O` sends
$`U \cdot y \cdot P \cdot \operatorname{adj}(y) \cdot U'` to $`\det(O(y)) \cdot e \cdot Q`
({forward}`AlgHom.mapMatrix_mul_adjugate_mul_eq_smul`).

## Provenance

- {forward}`RingHom.map_det_eq_zero_of_map_mulVec_eq_zero` is adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe, Apache
  2.0, Copyright 2026 Anthropic, PBC), file
  [src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean][PeriodMatrixFrame], generalized to arbitrary
  non-zero-divisor coordinates.
- {forward}`Matrix.exists_mul_eq_iff_forall_det_dvd_adjugate_mul` and
  {forward}`Matrix.exists_mul_eq_iff_forall_vecMul_eq_smul_dvd` are adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean][PeriodMatrixFrame]
  (the source's auxiliary lemma).
- {forward}`AlgHom.mapMatrix_mul_adjugate_mul_eq_smul` is adapted and generalized from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [src/Lib/PadicHodge/Limit/TraceLimit.lean][TraceLimit]
  (the source's auxiliary lemma on Hodge frames).
- {forward}`Matrix.det_mul_apply_eq_mul_det_updateCol_of_mulVec_eq_smul` is adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  [src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean][HodgeTateJumps].

[PeriodMatrixFrame]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[TraceLimit]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Limit/TraceLimit.lean
[HodgeTateJumps]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The adjugate of a square matrix {lean}`A` is a left inverse of {lean}`A` exactly when
{lean}`det A = 1`. -/
@[simp]
theorem adjugate_mul_self_eq_one_iff_det_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    Matrix.adjugate A * A = 1 ↔ A.det = 1 := by
  rw [adjugate_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_smul]⟩
  cases isEmpty_or_nonempty n
  · simp
  · inhabit n
    simpa using congr($h default default)

/-- The adjugate of a square matrix with a right inverse {lean}`B` is its determinant times
{lean}`B`. -/
theorem adjugate_eq_det_smul_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} (h : A * B = 1) : A.adjugate = A.det • B := by
  rw [← Matrix.mul_one A.adjugate, ← h, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul]

/-- *The adjugate commutes with conjugation.* If $`P \cdot Q = 1`, then the adjugate of
$`P \cdot A \cdot Q` is $`P \cdot \operatorname{adj}(A) \cdot Q`. For a unitary {lean}`P`, {lean}`Q`
is the conjugate transpose. -/
theorem adjugate_mul_mul_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n R} (h : P * Q = 1) (A : Matrix n n R) :
    (P * A * Q).adjugate = P * A.adjugate * Q := by
  have h' : Q * P = 1 := mul_eq_one_comm.1 h
  -- `adj Q = det Q • P` and `adj P = det P • Q`, and `det Q * det P = det (Q * P) = 1`.
  rw [adjugate_mul_distrib, adjugate_mul_distrib, adjugate_eq_det_smul_of_mul_eq_one h,
    adjugate_eq_det_smul_of_mul_eq_one h', Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    smul_smul, ← det_mul, h', det_one, one_smul, Matrix.mul_assoc]

/-- *The determinant trick.* If a family {lean}`v` of elements of a module satisfies the linear
relations $`\sum_j A(i, j) \cdot v(j) = 0` for every $`i`, then {lean}`det A` kills every member of
the family.
-/
theorem det_smul_eq_zero_of_sum_smul_eq_zero {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [Module R M] (A : Matrix ι ι R) {v : ι → M}
    (hv : ∀ i, ∑ j, A i j • v j = 0) (k : ι) : A.det • v k = 0 := by
  calc A.det • v k = ∑ j, (A.adjugate * A) k j • v j := by
        simp [adjugate_mul, Matrix.smul_apply, Matrix.one_apply, ite_smul]
    _ = ∑ i, A.adjugate k i • ∑ j, A i j • v j := Matrix.sum_mul_apply_smul A.adjugate A v k
    _ = 0 := by simp [hv]

/-- If $`A \cdot B = c \cdot M` over a commutative ring with {lean}`c` and {lean}`det M`
left-regular, then {lean}`det A` is left-regular. -/
theorem isLeftRegular_det_left_of_mul_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A B M : Matrix n n R} {c : R} (hc : IsLeftRegular c) (hM : IsLeftRegular M.det)
    (h : A * B = c • M) : IsLeftRegular A.det := by
  have hBA : B.det * A.det = c ^ Fintype.card n * M.det := by
    rw [mul_comm, ← det_mul, h, det_smul]
  exact .of_mul (hBA ▸ (hc.pow _).mul hM)

/-- If $`A \cdot B = c \cdot M` over a commutative ring with {lean}`c` and {lean}`det M`
left-regular, then {lean}`det B` is left-regular. -/
theorem isLeftRegular_det_right_of_mul_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A B M : Matrix n n R} {c : R} (hc : IsLeftRegular c) (hM : IsLeftRegular M.det)
    (h : A * B = c • M) : IsLeftRegular B.det := by
  have hAB : A.det * B.det = c ^ Fintype.card n * M.det := by
    rw [← det_mul, h, det_smul]
  exact .of_mul (hAB ▸ (hc.pow _).mul hM)

/-- If $`A \cdot B = c \cdot 1` over a commutative ring with {lean}`c` left-regular, then
{lean}`det A` is left-regular. -/
theorem isLeftRegular_det_left_of_mul_eq_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} {c : R} (hc : IsLeftRegular c) (h : A * B = c • 1) :
    IsLeftRegular A.det :=
  isLeftRegular_det_left_of_mul_eq_smul hc (by rw [det_one]; exact isRegular_one.left) h

/-- If $`A \cdot B = c \cdot 1` over a commutative ring with {lean}`c` left-regular, then
{lean}`det B` is left-regular. -/
theorem isLeftRegular_det_right_of_mul_eq_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} {c : R} (hc : IsLeftRegular c) (h : A * B = c • 1) :
    IsLeftRegular B.det :=
  isLeftRegular_det_right_of_mul_eq_smul hc (by rw [det_one]; exact isRegular_one.left) h

/-- If $`A \cdot B = c \cdot 1` over a commutative ring with {lean}`c` left-regular, then {lean}`A`
is regular. -/
theorem isRegular_left_of_mul_eq_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} {c : R} (hc : IsLeftRegular c) (h : A * B = c • 1) :
    IsRegular A :=
  isRegular_of_isLeftRegular_det (isLeftRegular_det_left_of_mul_eq_smul_one hc h)

/-- If $`A \cdot B = c \cdot 1` over a commutative ring with {lean}`c` left-regular, then {lean}`B`
is regular. -/
theorem isRegular_right_of_mul_eq_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} {c : R} (hc : IsLeftRegular c) (h : A * B = c • 1) :
    IsRegular B :=
  isRegular_of_isLeftRegular_det (isLeftRegular_det_right_of_mul_eq_smul_one hc h)

/-- *Inverses up to a scalar commute.* If $`A \cdot B = c \cdot 1` for square matrices over a
commutative ring and a non-zero-divisor {lean}`c`, then $`B \cdot A = c \cdot 1`. -/
theorem mul_eq_smul_one_comm {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n R} {c : R}
    (hc : c ∈ nonZeroDivisors R) : A * B = c • 1 ↔ B * A = c • 1 := by
  suffices key : ∀ A B : Matrix n n R, A * B = c • 1 → B * A = c • 1 from ⟨key A B, key B A⟩
  intro A B h
  apply (isRegular_left_of_mul_eq_smul_one (isRegular_iff_mem_nonZeroDivisors.mpr hc).left h).left
  simp only [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

/-- *Congruence transports inverses up to a scalar.* If {lean}`P` has a right inverse {lean}`P'` and
$`B_1 = P^T \cdot B_2 \cdot P`, and both $`B_1 \cdot D_1` and $`B_2 \cdot D_2` are the scalar matrix
$`c \cdot 1` for a non-zero-divisor {lean}`c`, then $`P' \cdot D_2 \cdot P'^T = D_1`. The right
inverse {lean}`P'` is then also a left inverse of {lean}`P`, since $`D_1 \cdot P^T \cdot B_2` is a
left inverse of {lean}`P` up to {lean}`c`. -/
theorem mul_mul_transpose_eq_of_mul_eq_smul_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {c : R} (hc : c ∈ nonZeroDivisors R) {P : Matrix κ ι R}
    {P' : Matrix ι κ R} {B₁ D₁ : Matrix ι ι R} {B₂ D₂ : Matrix κ κ R} (hPP' : P * P' = 1)
    (hG : B₁ = Pᵀ * B₂ * P) (h₁ : B₁ * D₁ = c • 1) (h₂ : B₂ * D₂ = c • 1) :
    P' * D₂ * P'ᵀ = D₁ := by
  have hHG := (mul_eq_smul_one_comm hc).mp h₁
  have hcancel {X Y : Matrix ι ι R} (h : c • X = c • Y) : X = Y :=
    (isRegular_iff_mem_nonZeroDivisors.mpr hc).left.matrix h
  -- `D₁ * Pᵀ * B₂` is `c • P'`, and it is a left inverse of `P` up to `c`, so `P' * P = 1`.
  have hQ : D₁ * Pᵀ * B₂ = c • P' := by
    calc D₁ * Pᵀ * B₂ = D₁ * Pᵀ * B₂ * (P * P') := by rw [hPP', Matrix.mul_one]
      _ = D₁ * B₁ * P' := by rw [hG]; simp only [Matrix.mul_assoc]
      _ = c • P' := by rw [hHG, Matrix.smul_mul, Matrix.one_mul]
  have hP'P : P' * P = 1 := hcancel <| by
    rw [← Matrix.smul_mul, ← hQ, ← hHG, hG]
    simp only [Matrix.mul_assoc]
  refine hcancel ?_
  calc c • (P' * D₂ * P'ᵀ)
      = D₁ * Pᵀ * (B₂ * D₂) * P'ᵀ := by
        rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← hQ]
        simp only [Matrix.mul_assoc]
    _ = c • D₁ := by
        rw [h₂, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc,
          ← Matrix.transpose_mul, hP'P, Matrix.transpose_one, Matrix.mul_one]

/-- Replacing row {lean}`k` of a square matrix {lean}`A` with {lean}`x` has determinant equal to the
dot product of the {lean}`k`-th column of {lean}`A.adjugate` with {lean}`x`. -/
theorem det_updateRow_eq_dotProduct_adjugate {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (k : n) (x : n → R) :
    (A.updateRow k x).det = (A.adjugate · k) ⬝ᵥ x := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    mulVec_transpose, vecMul, dotProduct_comm]

/-- *Jacobi's formula, by rows.* Replacing the $`i`-th row of {lean}`A` by the $`i`-th row of
{lean}`B` and summing the determinants over $`i` gives {tactic}`trace (adj A * B)`, the derivative
of {name}`det` at {lean}`A` in the direction {lean}`B`. -/
theorem sum_det_updateRow_eq_trace_adjugate_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) : ∑ i, (A.updateRow i (B i)).det = (adjugate A * B).trace := by
  simp only [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, trace,
    diag_apply, Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_comm

/-- *Jacobi's formula, by columns.* Replacing the $`j`-th column of {lean}`A` by the $`j`-th column
of {lean}`B` and summing the determinants over $`j` gives {tactic}`trace (adj A * B)`, the
derivative of {name}`det` at {lean}`A` in the direction {lean}`B`. -/
theorem sum_det_updateCol_eq_trace_adjugate_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) : ∑ j, (A.updateCol j fun i ↦ B i j).det = (adjugate A * B).trace := by
  simp only [← cramer_apply, cramer_eq_adjugate_mulVec, trace, diag_apply, Matrix.mul_apply, mulVec,
    dotProduct]

/-- Replacing column {lean}`i` of the identity matrix by {lean}`a` has determinant {lean}`a i`. -/
@[simp]
theorem det_one_updateCol {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (a : ι → R) :
    ((1 : Matrix ι ι R).updateCol i a).det = a i := by
  simp [← cramer_apply]

/-- Cramer's rule for one column: if {lean}`W *ᵥ a = c • v`, then replacing column {lean}`i` of
{lean}`W` by {lean}`v` yields a matrix whose determinant times {lean}`c` equals {lean}`W.det * a i`.
-/
theorem det_mul_apply_eq_mul_det_updateCol_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι R} {a v : ι → R} {c : R} {i : ι} (h : W *ᵥ a = c • v) :
    W.det * a i = c * (W.updateCol i v).det := by
  calc W.det * a i = (W * (1 : Matrix ι ι R).updateCol i a).det := by
        rw [Matrix.det_mul, Matrix.det_one_updateCol]
    _ = c * (W.updateCol i v).det := by
        rw [Matrix.mul_updateCol, Matrix.mul_one, h, Matrix.det_updateCol_smul]

/-- The corner entry of the adjugate of a matrix indexed by {lean}`Fin (n + 1)` is its leading
principal minor of order {lean}`n`. -/
theorem adjugate_last_last_eq_det_submatrix_castSucc {n : ℕ}
    (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Z.adjugate (Fin.last n) (Fin.last n) = (Z.submatrix Fin.castSucc Fin.castSucc).det := by
  simp [adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul]

/-- Expansion of the $`2 \times 2` minor of {lean}`adjugate A` on rows {lean}`![j, j']` and columns
{lean}`![i, i']` in terms of $`n \times n` minors of {lean}`A`. -/
theorem det_submatrix_adjugate_vecCons {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i i' j j' : Fin (n + 1)) :
    ((adjugate A).submatrix ![j, j'] ![i, i']).det =
      (-1 : R) ^ ((i : ℕ) + i' + j + j') *
        ((A.submatrix i.succAbove j.succAbove).det *
            (A.submatrix i'.succAbove j'.succAbove).det -
          (A.submatrix i.succAbove j'.succAbove).det *
            (A.submatrix i'.succAbove j.succAbove).det) := by
  rw [det_fin_two]
  simp only [submatrix_apply, cons_val_zero, cons_val_one, adjugate_fin_succ_eq_det_submatrix]
  have hs1 : (-1 : R) ^ ((i : ℕ) + j) * (-1) ^ ((i' : ℕ) + j') =
      (-1 : R) ^ ((i : ℕ) + i' + j + j') := by rw [← pow_add]; congr 1; omega
  have hs2 : (-1 : R) ^ ((i' : ℕ) + j) * (-1) ^ ((i : ℕ) + j') =
      (-1 : R) ^ ((i : ℕ) + i' + j + j') := by rw [← pow_add]; congr 1; omega
  set X := (A.submatrix i.succAbove j.succAbove).det
  set Y := (A.submatrix i'.succAbove j'.succAbove).det
  set Z := (A.submatrix i.succAbove j'.succAbove).det
  set W := (A.submatrix i'.succAbove j.succAbove).det
  linear_combination (X * Y) * hs1 - (Z * W) * hs2

/-- A diagonal entry $`\operatorname{adj}(A, i, i)` of the adjugate is the principal minor of
{lean}`A` obtained by deleting the row and the column of {lean}`i`. -/
theorem adjugate_apply_self_eq_det_submatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (i : n) :
    A.adjugate i i = (A.submatrix ((↑) : {j // j ≠ i} → n) (↑)).det := by
  rw [adjugate_apply, twoBlockTriangular_det _ (· ≠ i) fun k hk j hj ↦ by
    simp [not_not.1 hk, hj]]
  have hblock : toBlock (A.updateRow i (Pi.single i 1)) (fun k ↦ ¬k ≠ i) (fun k ↦ ¬k ≠ i) = 1 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    obtain rfl := not_not.1 ha
    obtain rfl := not_not.1 hb
    simp
  rw [hblock, det_one, mul_one]
  congr 1
  ext a b
  simp [updateRow_ne a.property]

/-- If every row of {lean}`A` other than row {lean}`j` sums to $`0`, then column {lean}`j` of the
adjugate is constant: $`\operatorname{adj}(A, i, j) = \operatorname{adj}(A, j, j)` for every
{lean}`i`. -/
theorem adjugate_apply_eq_adjugate_apply_self_of_sum_eq_zero {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n R) {j : n} (hA : ∀ k, k ≠ j → ∑ l, A k l = 0) (i : n) :
    A.adjugate i j = A.adjugate j j := by
  set B := A.updateRow j (Pi.single i 1)
  -- `B` sends the all-ones vector to `Pi.single j 1`.
  have hB : B *ᵥ 1 = Pi.single j 1 := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp [B, mulVec, dotProduct]
    · simp [B, mulVec, dotProduct, hk, hA k hk]
  -- Hence `det B = adj B j j`, from `adj B * B = det B • 1`.
  have hdet : B.det = B.adjugate j j := by
    simpa [mulVec_mulVec, adjugate_mul, smul_mulVec, mulVec_single] using
      congr_fun (congr_arg (B.adjugate *ᵥ ·) hB) j
  rw [adjugate_apply, hdet, adjugate_apply, updateRow_idem, ← adjugate_apply]

/-- Over a commutative ring {lean}`R`, if {lean}`Q.det` is a non-zero-divisor, then $`Q \cdot L = X`
for some $`L \in \operatorname{Matrix}(d, n, R)` if and only if {lean}`Q.det` divides every entry of
{lean}`Q.adjugate * X`. -/
theorem exists_mul_eq_iff_forall_det_dvd_adjugate_mul {d n : Type*} [Fintype d] [DecidableEq d]
    {Q : Matrix d d R} {X : Matrix d n R} (hQ : Q.det ∈ nonZeroDivisors R) :
    (∃ L : Matrix d n R, Q * L = X) ↔ ∀ (i : d) (j : n), Q.det ∣ (Q.adjugate * X) i j := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨L, rfl⟩ i j
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      smul_eq_mul]
    exact dvd_mul_right _ _
  · choose L hL using h
    have hadj : Q.adjugate * X = Q.det • of L :=
      Matrix.ext fun i j ↦ by rw [Matrix.smul_apply, of_apply, smul_eq_mul, hL]
    have hmul : Q.det • (Q * of L) = Q.det • X := by
      rw [← Matrix.mul_smul, ← hadj, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul,
        Matrix.one_mul]
    refine ⟨of L, Matrix.ext fun i j ↦ ?_⟩
    have hij : Q.det * (Q * of L) i j = Q.det * X i j := by
      simpa only [Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun M : Matrix d n R ↦ M i j) hmul
    exact (mul_cancel_left_mem_nonZeroDivisors hQ).mp hij

/-- If {lean}`Q.det` is a non-zero-divisor, then $`Q \cdot L = X` for some
$`L \in \operatorname{Matrix}(d, n, R)` if and only if every left relation
$`l \cdot Q = \det Q \cdot g` forces {lean}`Q.det` to divide $`l \cdot \operatorname{col}_j(X)`. -/
theorem exists_mul_eq_iff_forall_vecMul_eq_smul_dvd {d n : Type*} [Fintype d] [DecidableEq d]
    {Q : Matrix d d R} {X : Matrix d n R} (hQ : Q.det ∈ nonZeroDivisors R) :
    (∃ L : Matrix d n R, Q * L = X) ↔
      ∀ (l g : d → R), l ᵥ* Q = Q.det • g → ∀ j : n, Q.det ∣ l ⬝ᵥ fun k ↦ X k j := by
  refine ⟨?_, fun hdvd ↦ ?_⟩
  · rintro ⟨L, rfl⟩ l g hlg j
    refine ⟨g ⬝ᵥ fun k ↦ L k j, ?_⟩
    calc l ⬝ᵥ (fun k ↦ (Q * L) k j)
        = l ⬝ᵥ (Q *ᵥ fun k ↦ L k j) :=
          congrArg (l ⬝ᵥ ·) (Matrix.col_mul_eq_mulVec_col (M := Q) (N := L) (i := j))
      _ = (l ᵥ* Q) ⬝ᵥ fun k ↦ L k j := Matrix.dotProduct_mulVec l Q (fun k ↦ L k j)
      _ = (Q.det • g) ⬝ᵥ fun k ↦ L k j := by rw [hlg]
      _ = Q.det * (g ⬝ᵥ fun k ↦ L k j) := by rw [smul_dotProduct, smul_eq_mul]
  · exact (exists_mul_eq_iff_forall_det_dvd_adjugate_mul hQ).mpr fun i j ↦
      hdvd (Q.adjugate i) ((1 : Matrix d d R) i)
        (funext fun k ↦ by
          rw [← Matrix.mul_apply_eq_vecMul, adjugate_mul, Matrix.smul_apply, Pi.smul_apply]) j

/-- The image of the adjugate of a singular matrix lies in its kernel, since
$`A \cdot \operatorname{adj}(A) = \det A \cdot 1 = 0`. -/
theorem range_adjugate_mulVecLin_le_ker {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hdet : A.det = 0) :
    LinearMap.range (adjugate A).mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, mul_adjugate, hdet, zero_smul, mulVecLin_zero]

end Matrix

namespace Matrix

/-- Mapping a scalar multiple of the identity matrix along a ring homomorphism {lean}`f : R →+* S`
gives $`(f a) \cdot 1`. -/
theorem map_smul_one {n R S : Type*} [DecidableEq n]
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S) (a : R) :
    (a • (1 : Matrix n n R)).map f = f a • (1 : Matrix n n S) := by
  rw [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_one _ (map_zero f) (map_one f)]

/-- Mapping both factors of $`M \cdot J = a \cdot 1` along a ring homomorphism {lean}`f : R →+* S`
gives {lean}`M.map f * J.map f = f a • 1`, including for rectangular factors. -/
theorem map_mul_eq_smul_one {m n R S : Type*} [Fintype m] [DecidableEq n]
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S) {M : Matrix n m R} {J : Matrix m n R}
    {a : R}
    (h : M * J = a • 1) : M.map f * J.map f = f a • 1 := by
  rw [← Matrix.map_mul, h, Matrix.map_smul_one]

/-- Along an injective ring homomorphism {lean}`f : R →+* S`, $`M \cdot J = a \cdot 1` is equivalent
to {lean}`M.map f * J.map f = f a • 1`. -/
theorem map_mul_eq_smul_one_iff {n R S : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] [NonAssocSemiring S] {f : R →+* S} (hf : Function.Injective f)
    (M J : Matrix n n R) (a : R) :
    M.map f * J.map f = f a • 1 ↔ M * J = a • 1 :=
  ⟨fun h ↦ Matrix.map_injective hf <| by dsimp only; rw [Matrix.map_mul, h, Matrix.map_smul_one],
   map_mul_eq_smul_one f⟩

end Matrix

namespace RingHom

open scoped Matrix

/-- If a ring homomorphism {lean}`ψ : S →+* T` kills every entry of {lean}`M *ᵥ s` and maps some
coordinate {lean}`s ν` into {lean}`nonZeroDivisors T`, then {lean}`ψ M.det = 0`. -/
theorem map_det_eq_zero_of_map_mulVec_eq_zero {d S T : Type*} [CommRing S] [CommRing T]
    [Fintype d] [DecidableEq d] (ψ : S →+* T) {M : Matrix d d S} {s : d → S}
    (hMs : ∀ k : d, ψ ((M *ᵥ s) k) = 0) {ν : d} (hν : ψ (s ν) ∈ nonZeroDivisors T) :
    ψ M.det = 0 := by
  have hmul : M.map ψ *ᵥ (ψ ∘ s) = 0 :=
    funext fun k ↦ (ψ.map_mulVec M s k).symm.trans (hMs k)
  exact (ψ.map_det M).trans (Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmul hν)

/-- Cramer's rule is compatible with ring homomorphisms applied to the entries, coordinatewise. -/
theorem map_cramer_apply {k R S : Type*} [Fintype k] [DecidableEq k] [CommRing R] [CommRing S]
    (f : R →+* S) (B : Matrix k k R) (b : k → R) (a : k) :
    f (B.cramer b a) = (B.map f).cramer (f ∘ b) a := by
  rw [Matrix.cramer_apply, Matrix.cramer_apply, f.map_det, f.mapMatrix_apply,
    Matrix.map_updateCol]

/-- Cramer's rule is compatible with ring homomorphisms applied to the entries. -/
theorem map_cramer {k R S : Type*} [Fintype k] [DecidableEq k] [CommRing R] [CommRing S]
    (f : R →+* S) (B : Matrix k k R) (b : k → R) :
    f ∘ B.cramer b = (B.map f).cramer (f ∘ b) :=
  funext (f.map_cramer_apply B b)

end RingHom

namespace AlgHom

open Matrix

/-- Integral lift of a semiconjugated matrix: if $`U \cdot U' = e \cdot 1` and $`U \cdot O(y)`
semiconjugates {lean}`P` (mapped from {lean}`A` to {lean}`B`) to {lean}`Q`, then
{name}`AlgHom.mapMatrix` of $`O` sends $`U \cdot y \cdot P \cdot \operatorname{adj}(y) \cdot U'` to
{lean}`(O.mapMatrix y).det • e • Q`. -/
theorem mapMatrix_mul_adjugate_mul_eq_smul
    {A S B ι : Type*} [CommSemiring A] [CommRing S] [CommRing B] [Algebra A S] [Algebra A B]
    [Fintype ι] [DecidableEq ι] (O : S →ₐ[A] B) {e : A} {U U' P : Matrix ι ι A}
    (hUU' : U * U' = e • (1 : Matrix ι ι A)) {y : Matrix ι ι S}
    {Q : Matrix ι ι B}
    (hconj : SemiconjBy ((algebraMap A B).mapMatrix U * O.mapMatrix y)
      ((algebraMap A B).mapMatrix P) Q) :
    O.mapMatrix ((algebraMap A S).mapMatrix U * y * (algebraMap A S).mapMatrix P * y.adjugate *
      (algebraMap A S).mapMatrix U') = (O.mapMatrix y).det • e • Q := by
  have hmap (X : Matrix ι ι A) :
      O.mapMatrix ((algebraMap A S).mapMatrix X) = (algebraMap A B).mapMatrix X := by
    simpa only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply] using
      Matrix.map_map_algebraMap O X
  have h1 : O.mapMatrix ((algebraMap A S).mapMatrix U * y * (algebraMap A S).mapMatrix P *
        y.adjugate * (algebraMap A S).mapMatrix U') =
      ((algebraMap A B).mapMatrix U * O.mapMatrix y) *
        (algebraMap A B).mapMatrix P * (O.mapMatrix y).adjugate *
        (algebraMap A B).mapMatrix U' := by
    simp only [map_mul, O.map_adjugate, hmap]
  have hUU'_B : (algebraMap A B).mapMatrix U * (algebraMap A B).mapMatrix U' =
      e • (1 : Matrix ι ι B) := by
    simpa only [RingHom.mapMatrix_apply, algebraMap_smul] using
      Matrix.map_mul_eq_smul_one (algebraMap A B) hUU'
  calc
    O.mapMatrix ((algebraMap A S).mapMatrix U * y * (algebraMap A S).mapMatrix P * y.adjugate *
        (algebraMap A S).mapMatrix U')
        = Q * ((algebraMap A B).mapMatrix U * (O.mapMatrix y * (O.mapMatrix y).adjugate)) *
            (algebraMap A B).mapMatrix U' := by
          rw [h1, hconj.eq]; simp only [mul_assoc]
    _ = (O.mapMatrix y).det •
          (Q * ((algebraMap A B).mapMatrix U * (algebraMap A B).mapMatrix U')) := by
          simp only [Matrix.mul_adjugate, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
    _ = (O.mapMatrix y).det • e • Q := by
          rw [hUU'_B, mul_smul_comm, mul_one]

end AlgHom
