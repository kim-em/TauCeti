/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.IdealEntries

-- Non-public: `noncomm_ring` normalises the conjugation identities below, `Nondegenerate` proves
-- `nondegenerate_toBilin'_J`, `Gram.Basic` supplies `det_one_add_mul_transpose_ne_zero`, and
-- `Matrix.Symmetric` supplies `subTransposeEqEquiv` and
-- `isSymm_mul_nonsing_inv_of_transpose_mul_eq`, none of which appear in any statement.
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.Gram.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical skew-symmetric matrix as a unit, and block matrices in the symplectic group

Mathlib's {name}`Matrix.J` satisfies $`J \cdot J = -1`, so it is a unit with inverse $`-J`, and its
determinant is $`1`. This file records that unit and the conjugation cancellation it supports —
$`X = J \cdot Y \cdot J^{-1}` iff $`X \cdot J = J \cdot Y` — and solves the symplectic inverse
formula {name}`SymplecticGroup.inv_eq_symplectic_inv` for the transpose,
$`A^T = J \cdot A^{-1} \cdot J^{-1}`. Conjugation by $`J` is the shape the matrix exponential
consumes: the exponential does not interact with $`A^T \cdot J = J \cdot (-A)`, but it does turn
$`A^T = J \cdot (-A) \cdot J^{-1}` into $`(\exp A)^T = J \cdot (\exp A)^{-1} \cdot J^{-1}`.

Read entrywise, $`J^T = -J` and $`J \cdot J^T = 1` become the antisymmetry of the entries and the
pairing of a row of $`J` with itself; summing the latter over all rows contracts $`J` against itself
to $`2 \cdot \operatorname{card} l`, the loop value of the symplectic Brauer diagrams up to sign.
Read entrywise in the same way, $`J^T \cdot J = 1` is the orthonormality of the columns of $`J`.

It also records membership in {name}`Matrix.symplecticGroup` of block matrices, each a
specialisation of {name}`SymplecticGroup.fromBlocks_mem_iff`, together with the block Gaussian
relations when the upper-left block is invertible, the symplectic defect modulo an ideal, the
symmetric matrix $`\Psi^T \cdot J - J \cdot \Psi`, and the symplectic shear.

## Main definitions

* {forward}`TauCeti.Symplectic.coordSign`: the sign of a native coordinate, $`-1` on the
  $`e`-coordinates and $`1` on the $`f`-coordinates.
* {forward}`Matrix.symplecticShear`: the shear
  $`1 + (\Psi - 1) \cdot (1 - b \cdot (J \cdot (\Psi - 1)))^{-1}` of a matrix $`\Psi`.

## Main results

* {forward}`Matrix.J_mul_neg_J`, {forward}`Matrix.neg_J_mul_J` and {forward}`Matrix.isUnit_J`: the
  canonical skew-symmetric matrix is a unit, with inverse $`-J`.
* {forward}`Matrix.J_mul_fromBlocks`: left multiplication by $`J` sends a block matrix
  $`[[A, B], [C, D]]` to $`[[-C, -D], [A, B]]`.
* {forward}`Matrix.det_J`: its determinant is $`1`.
* {forward}`Matrix.star_J` and {forward}`Matrix.J_mem_unitaryGroup`: over any star ring its adjoint
  is $`-J`, so it is unitary (orthogonal over $`\mathbb{R}`).
* {forward}`Matrix.submatrix_sumMap_J` and {forward}`Matrix.reindex_sumCongr_J`: pulling back both
  halves of $`J` along an injection (or reindexing along an equivalence) preserves $`J`.
* {forward}`Matrix.isAlt_toBilin'_J`: the standard symplectic form $`(v, w) \mapsto v \cdot (J w)`
  is alternating.
* {forward}`Matrix.nondegenerate_toBilin'_J`: the standard symplectic form
  $`(v, w) \mapsto v \cdot (J w)` is nondegenerate.
* {forward}`Matrix.mem_symplecticGroup_iff_forall_toBilin'_J`: a matrix is symplectic exactly when
  its rows have Gram matrix $`J` for the standard symplectic form.
* {forward}`Matrix.J_apply_swap` and {forward}`Matrix.sum_J_mul_J`: the two entrywise identities for
  $`J`, its antisymmetry and the pairing of a row with itself; {forward}`Matrix.sum_sum_J_mul_J` is
  the double sum of the latter, $`tr (J \cdot J^T) = 2 \cdot \operatorname{card} l`.
* {forward}`Matrix.J_apply_eq_zero_of_ne_swap`, {forward}`Matrix.J_apply_self` and
  {forward}`Matrix.J_apply_swap_ne_zero`: the nonzero entries of $`J` are exactly those at the pairs
  $`(x, \operatorname{swap}(x))`.
* {forward}`Matrix.J_apply_eq_ite`: the entry of $`J` at $`(a, \operatorname{swap}(a))` is the sign
  {forward_lean}`TauCeti.Symplectic.coordSign a` of the coordinate $`a`, $`-1` on
  $`\operatorname{inl}(i)` and $`1` on $`\operatorname{inr}(i)`.
* {forward}`Matrix.sum_J_apply`: the row sums of $`J` are its single nonzero entries.
* {forward}`Matrix.sum_J_mul_J_eq_ite`: the columns of $`J` are orthonormal, $`J^T \cdot J = 1` read
  entrywise.
* {forward}`Matrix.J_mulVec_apply_inl`, {forward}`Matrix.J_mulVec_apply_inr`: the entries of
  $`J v`; {forward}`Matrix.J_mulVec_single_inl`, {forward}`Matrix.J_mulVec_single_inr`: $`J` on
  the standard basis vectors.
* {forward}`Matrix.eq_J_conj_iff_mul_J_eq`: cancelling a conjugation by $`J`.
* {forward}`Matrix.J_mul_mul_J_mul_J`: sandwiching twice by $`J` is the identity.
* {forward}`Matrix.J_mul_transpose_single_mul_J`: the involution $`X \mapsto J X^T J` sends the
  matrix unit $`\operatorname{single}(a, b, r)` to
  $`-\operatorname{sgn}(a) \operatorname{sgn}(b) \cdot \operatorname{single}(\operatorname{swap}(b), \operatorname{swap}(a), r)`.
* {forward}`Matrix.transpose_mul_J_mul_transpose` and
  {forward}`Matrix.mul_J_mul_transpose_apply_self`: the congruence transform $`C \cdot J \cdot C^T`
  of $`J` by a rectangular matrix is alternating, that is antisymmetric with zero diagonal, in every
  characteristic; {forward}`Matrix.transpose_mul_J_mul_transpose_sub_J` and
  {forward}`Matrix.mul_J_mul_transpose_sub_J_apply_self` say the same of the defect
  $`M \cdot J \cdot M^T - J` of a square matrix $`M`.
* {forward}`Matrix.exists_entries_mem_add_mul_J_add_J_mul_transpose_eq_zero`: the linearized
  symplectic equation $`E + X \cdot J + J \cdot X^T = 0` is solvable with entries of $`X` in an
  ideal $`I` for every alternating $`E` with entries in $`I`, without dividing by two.
* {forward}`Matrix.one_add_mul_mul_J_mul_transpose_sub_J`: correcting $`M` by such an $`X` leaves
  the defect $`X \cdot E + E \cdot X^T + X \cdot J \cdot X^T + X \cdot E \cdot X^T`, quadratic in
  $`X` and $`E`.
* {forward}`Matrix.mul_J_mul_transpose_sub_J_mem_of_sub_mem`: a matrix congruent modulo an ideal
  $`\mathfrak{a}` to one whose defect has entries in $`\mathfrak{a}` has defect with entries in
  $`\mathfrak{a}`.
* {forward}`Matrix.one_add_mul_mem_symplecticGroup`: over a square-zero ideal $`I`, correcting $`M`
  by $`1 + X`, where $`X` has entries in $`I` and $`E + X \cdot J + J \cdot X^T = 0`, gives a
  symplectic matrix when $`M \cdot J \cdot M^T - J = E`.
* {forward}`Matrix.transpose_transpose_mul_J_sub_J_mul`: the matrix $`\Psi^T \cdot J - J \cdot \Psi`
  is symmetric, and {forward}`Matrix.transpose_J_mul_mul_J_sub_J_mul_J_mul` evaluates it on
  $`J \cdot S` for symmetric $`S` as $`2 \cdot S`. For symplectic $`\Psi` it factors as
  $`(\Psi + 1)^T \cdot -(J \cdot (\Psi - 1))`
  ({forward}`Matrix.transpose_mul_J_sub_J_mul_eq_transpose_mul_neg_J_mul`). More generally, for a
  scalar $`c`, the symmetric matrix
  $`\Psi^T \cdot J - J \cdot \Psi + c \cdot ((\Psi - 1)^T \cdot (\Psi - 1))` factors as
  $`(\Psi + 1 - c \cdot (J \cdot (\Psi - 1)))^T \cdot -(J \cdot (\Psi - 1))`
  ({forward}`Matrix.transpose_mul_J_sub_J_mul_add_smul_eq_transpose_mul_neg_J_mul`), with
  determinant $`\det (\Psi + 1 - c \cdot (J \cdot (\Psi - 1))) \cdot \det (\Psi - 1)`
  ({forward}`Matrix.det_transpose_mul_J_sub_J_mul_add_smul`); when the first determinant is a
  non-zero-divisor its kernel is the space of fixed vectors of $`\Psi`
  ({forward}`Matrix.ker_mulVecLin_transpose_mul_J_sub_J_mul_add_smul`), and its determinant vanishes
  exactly when $`\det(\Psi - 1) = 0`
  ({forward}`Matrix.det_transpose_mul_J_sub_J_mul_add_smul_eq_zero_iff`). On every vector the
  quadratic form of $`\Psi^T \cdot J - J \cdot \Psi` is twice that of $`-(J \cdot \Psi)`
  ({forward}`Matrix.dotProduct_transpose_mul_J_sub_J_mul_mulVec`).
* {forward}`Matrix.IsSymm.transpose_mul_mul_add_transpose_mul_J_mul`: if $`S` is symmetric and
  $`G'^T \cdot J \cdot G + G^T \cdot J \cdot G' = 0`, then
  $`G^T \cdot S \cdot G + G^T \cdot J \cdot G'` is symmetric.
* {forward}`Matrix.symplecticShear` preserves symplecticity
  ({forward}`Matrix.symplecticShear_mem_symplecticGroup`). Where
  $`N = 1 - b \cdot (J \cdot (\Psi - 1))` is invertible, the shear has the same fixed vectors as
  $`\Psi` ({forward}`Matrix.eigenspace_symplecticShear`), and congruence by $`N` takes its matrix
  $`\Phi^T \cdot J - J \cdot \Phi` to
  $`\Psi^T \cdot J - J \cdot \Psi + (2 \cdot b) \cdot ((\Psi - 1)^T \cdot (\Psi - 1))`
  ({forward}`Matrix.transpose_mul_transpose_mul_J_sub_J_mul_symplecticShear_mul`).
* {forward}`SymplecticGroup.nonsing_inv_mem_iff`: a matrix is symplectic if and only if its matrix
  inverse $`A^{-1}` is symplectic.
* {forward}`SymplecticGroup.transpose_eq_J_conj_inv`: the transpose of a symplectic matrix is the
  $`J`-conjugate of its inverse; {forward}`SymplecticGroup.mem_of_J_conj_eq_transpose` is its
  converse, a matrix whose $`J`-conjugate is its inverse transpose is symplectic.
* {forward}`SymplecticGroup.mem_iff_neg_J_mul_transpose_mul_J_mul_eq_one`: the symplectic matrices
  are the unitary elements for the symplectic adjoint $`A \mapsto -(J \cdot A^T \cdot J)`.
* {forward}`SymplecticGroup.mem_iff_mem_orthogonalGroup_of_commute` and
  {forward}`SymplecticGroup.commute_J_of_mem_orthogonalGroup`: among the matrices commuting with
  $`J`, the symplectic ones are exactly the orthogonal ones, and an orthogonal symplectic matrix
  commutes with $`J`. Any two of the three conditions symplectic, orthogonal and commuting with $`J`
  imply the third.
* {forward}`SymplecticGroup.mem_iff_toBlocks`: a matrix is symplectic exactly when its blocks
  satisfy the relations $`A^T C = C^T A`, $`B^T D = D^T B` and $`A^T D - C^T B = 1`.
* {forward}`SymplecticGroup.fromBlocks_upper_mem_iff`: $`\operatorname{fromBlocks}(1, B, 0, 1)` is
  symplectic iff $`B^T = B`.
* {forward}`SymplecticGroup.fromBlocks_lower_mem_iff`: $`\operatorname{fromBlocks}(1, 0, C, 1)` is
  symplectic iff $`C^T = C`.
* {forward}`SymplecticGroup.fromBlocks_diagonal_mem_iff`: $`\operatorname{fromBlocks}(A, 0, 0, D)`
  is symplectic iff $`A^T \cdot D = 1`.
* {forward}`SymplecticGroup.fromBlocks_zero₁₂_mem_iff` and
  {forward}`SymplecticGroup.fromBlocks_zero₂₁_mem_iff`: block triangular symplectic matrices;
  scaling the off-diagonal block keeps a block lower triangular matrix symplectic
  ({forward}`SymplecticGroup.fromBlocks_zero₁₂_smul_mem`).
* {forward}`SymplecticGroup.det_mul_J_add_J_mul_ne_zero` and
  {forward}`SymplecticGroup.isUnit_det_mul_J_add_J_mul`: over a linearly ordered commutative ring
  (respectively field), $`A J + J A` has nonzero determinant (respectively is invertible) for every
  symplectic matrix $`A`.
* {forward}`SymplecticGroup.isSymm_toBlocks₂₁_mul`,
  {forward}`SymplecticGroup.isSymm_mul_toBlocks₁₂`, and
  {forward}`SymplecticGroup.toBlocks₂₂_eq_add_transpose`: for a symplectic matrix whose upper-left
  block $`A` has right inverse $`\mathit{Ainv}`, the blocks $`C \cdot \mathit{Ainv}` and
  $`\mathit{Ainv} \cdot B` are symmetric and $`D = C \cdot \mathit{Ainv} \cdot B + \mathit{Ainv}^T`.
-/

public section

open Matrix

namespace TauCeti.Symplectic

/-! ### Coordinate signs -/

variable {l : Type*}

/-- *The sign of a native coordinate* of the standard symplectic space $`(l \oplus l) \to R`: $`-1`
on the $`e`-coordinates $`\operatorname{inl}(i)` and $`1` on the $`f`-coordinates
$`\operatorname{inr}(i)`. It is the sign of the nonzero entry of {name}`Matrix.J` in the row of the
coordinate ({forward}`Matrix.J_apply_eq_ite`), and the sign of the signed index in Molev's signed
indexing of the coordinates. -/
def coordSign : l ⊕ l → ℤ :=
  Sum.elim (fun _ => -1) fun _ => 1

@[simp]
theorem coordSign_inl (i : l) : coordSign (Sum.inl i : l ⊕ l) = -1 :=
  (rfl)

@[simp]
theorem coordSign_inr (i : l) : coordSign (Sum.inr i : l ⊕ l) = 1 :=
  (rfl)

/-- Passing to the paired coordinate changes the sign. -/
@[simp]
theorem coordSign_swap (a : l ⊕ l) : coordSign a.swap = -coordSign a := by
  cases a <;> simp

/-- Every coordinate sign squares to $`1`. -/
@[simp]
theorem coordSign_mul_self (a : l ⊕ l) : coordSign a * coordSign a = 1 := by
  cases a <;> simp

end TauCeti.Symplectic

open TauCeti.Symplectic

namespace Matrix

/-! ### Algebraic, entrywise, and bilinear-form properties of {name}`Matrix.J` -/

section SubmatrixJ

variable (R : Type*) [CommRing R]

/-- Pulling back both halves of the canonical skew-symmetric matrix {name}`Matrix.J` along an
injective map $`f : l_1 \to l_2` gives {lean}`Matrix.J l₁ R`. -/
theorem submatrix_sumMap_J {l₁ l₂ : Type*} [DecidableEq l₁] [DecidableEq l₂] {f : l₁ → l₂}
    (hf : Function.Injective f) :
    (J l₂ R).submatrix (Sum.map f f) (Sum.map f f) = J l₁ R := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, hf.eq_iff]

/-- Reindexing both halves of the canonical skew-symmetric matrix {name}`Matrix.J` along an
equivalence $`e : l_1 \simeq l_2` gives {lean}`Matrix.J l₂ R`. -/
theorem reindex_sumCongr_J {l₁ l₂ : Type*} [DecidableEq l₁] [DecidableEq l₂] (e : l₁ ≃ l₂) :
    Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e) (J l₁ R) = J l₂ R :=
  submatrix_sumMap_J R e.symm.injective

end SubmatrixJ

variable (l : Type*) [DecidableEq l] [Fintype l] (R : Type*) [CommRing R]

/-- $`J \cdot (-J) = 1`: the companion of {name}`Matrix.J_squared` in the form the conjugation
arguments below use. -/
theorem J_mul_neg_J : J l R * (-J l R) = 1 := by
  rw [mul_neg, J_squared, neg_neg]

/-- $`(-J) \cdot J = 1`, the other one-sided inverse identity for {name}`Matrix.J`. -/
theorem neg_J_mul_J : (-J l R) * J l R = 1 := by
  rw [neg_mul, J_squared, neg_neg]

/-- The canonical skew-symmetric matrix is a unit, with inverse $`-J`, because $`J \cdot J = -1`. -/
theorem isUnit_J : IsUnit (J l R) :=
  ⟨⟨J l R, -J l R, J_mul_neg_J l R, neg_J_mul_J l R⟩, rfl⟩

/-- Left multiplication by {name}`J` sends a block matrix $`[[A, B], [C, D]]` to
$`[[-C, -D], [A, B]]`. -/
theorem J_mul_fromBlocks {m n : Type*} (A : Matrix l m R) (B : Matrix l n R)
    (C : Matrix l m R) (D : Matrix l n R) :
    J l R * fromBlocks A B C D = fromBlocks (-C) (-D) A B := by
  simp [J, fromBlocks_multiply]

/-- The canonical skew-symmetric matrix has determinant one. -/
@[simp]
theorem det_J : (J l R).det = 1 :=
  SymplecticGroup.det_eq_one (SymplecticGroup.J_mem l R)

omit [Fintype l] in
/-- The adjoint of the canonical skew-symmetric matrix is $`-J`: its entries are $`0` and $`\pm1`,
which every star ring fixes, so its adjoint is its transpose. -/
@[simp]
theorem star_J [StarRing R] : star (J l R) = -J l R := by
  simp [star_eq_conjTranspose, J, fromBlocks_conjTranspose, fromBlocks_neg]

/-- The canonical skew-symmetric matrix is unitary, orthogonal over $`\mathbb{R}`: its adjoint is
$`-J = J^{-1}`. -/
theorem J_mem_unitaryGroup [StarRing R] : J l R ∈ unitaryGroup (l ⊕ l) R := by
  rw [mem_unitaryGroup_iff', star_J]
  exact neg_J_mul_J l R

/-- The standard symplectic matrix on a doubled finite index represents an alternating form
over every commutative ring. -/
theorem isAlt_toBilin'_J : (toBilin' (J l R)).IsAlt := by
  intro v
  simp [toBilin'_apply', J, fromBlocks_mulVec, dotProduct, mul_comm, neg_mulVec]

/-- The standard symplectic form $`(v, w) \mapsto v \cdot (J w)` on $`R^{l \oplus l}` is
nondegenerate. -/
theorem nondegenerate_toBilin'_J : (toBilin' (J l R)).Nondegenerate := by
  rw [nondegenerate_toBilin'_iff]
  exact Nondegenerate.of_det_mem_nonZeroDivisors (isUnit_det_J l R).mem_nonZeroDivisors

omit [Fintype l] in
/-- {name}`J` is antisymmetric, entrywise: $`J^T = -J` read at a pair of indices. -/
theorem J_apply_swap (x y : l ⊕ l) : J l R y x = -J l R x y := by
  have h := congrFun (congrFun (J_transpose l R) x) y
  simpa only [transpose_apply, Matrix.neg_apply] using h

omit [Fintype l] in
/-- An entry of {name}`J` vanishes unless its two indices are the two members {lean}`x` and
{lean}`x.swap` of one pair. -/
theorem J_apply_eq_zero_of_ne_swap {x y : l ⊕ l} (h : y ≠ x.swap) : J l R x y = 0 := by
  rcases x with i | i <;> rcases y with j | j <;> simp_all [Matrix.J, eq_comm]

omit [Fintype l] in
/-- The diagonal entries of {name}`J` vanish. -/
@[simp]
theorem J_apply_self (x : l ⊕ l) : J l R x x = 0 := by
  rcases x with _ | _ <;> simp [Matrix.J]

omit [Fintype l] in
/-- The entries of {name}`J` at the two members {lean}`x` and {lean}`x.swap` of a pair are $`-1` or
$`1`, in particular nonzero. -/
theorem J_apply_swap_ne_zero [Nontrivial R] (x : l ⊕ l) : J l R x x.swap ≠ 0 := by
  rcases x with i | i <;> simp [Matrix.J]

omit [Fintype l] in
/-- *The standard form in signed terms*: {lean}`J l R a b` is the sign
{lean}`TauCeti.Symplectic.coordSign a` when {lean}`b` is the coordinate paired with {lean}`a`, and
vanishes otherwise. -/
theorem J_apply_eq_ite (a b : l ⊕ l) :
    J l R a b = if b = a.swap then (coordSign a : R) else 0 := by
  split_ifs with h
  · subst h
    cases a <;> simp [J]
  · exact J_apply_eq_zero_of_ne_swap l R h

/-- The row sums of {name}`J` are its single nonzero entries:
{lean}`∑ y, J l R x y = J l R x x.swap`. -/
theorem sum_J_apply (x : l ⊕ l) : ∑ y : l ⊕ l, J l R x y = J l R x x.swap :=
  Finset.sum_eq_single x.swap (fun _ _ hy ↦ J_apply_eq_zero_of_ne_swap l R hy) (by simp)

/-- Each row of {name}`J` pairs with itself to $`1`, because $`J \cdot J^T = 1`. -/
theorem sum_J_mul_J (x : l ⊕ l) : ∑ y : l ⊕ l, J l R x y * J l R x y = 1 := by
  have hJ : J l R * (J l R)ᵀ = 1 := by
    rw [J_transpose]
    exact J_mul_neg_J l R
  have h := congrFun (congrFun hJ x) x
  simpa only [Matrix.mul_apply, one_apply_eq, transpose_apply] using h

/-- The columns of {name}`J` are orthonormal for the standard coordinate dot product, because
$`J^T \cdot J = 1`. -/
theorem sum_J_mul_J_eq_ite (y p : l ⊕ l) :
    ∑ x : l ⊕ l, J l R x y * J l R x p = if y = p then 1 else 0 := by
  have hJ : (J l R)ᵀ * J l R = 1 := by
    rw [J_transpose]
    exact neg_J_mul_J l R
  have h := congrFun (congrFun hJ y) p
  simpa only [Matrix.mul_apply, Matrix.one_apply, transpose_apply] using h

/-- *{name}`J` contracted against itself* is
$`tr (J \cdot J^T) = tr 1 = 2 \cdot \operatorname{card} l`: the double sum of
{name}`Matrix.sum_J_mul_J` over the $`2 \cdot \operatorname{card} l` rows. -/
theorem sum_sum_J_mul_J :
    ∑ x : l ⊕ l, ∑ y : l ⊕ l, J l R x y * J l R x y = (2 * Fintype.card l : R) := by
  rw [Finset.sum_congr rfl fun x _ => sum_J_mul_J l R x, Finset.sum_const, Finset.card_univ,
    Fintype.card_sum, nsmul_eq_mul, mul_one, Nat.cast_add, two_mul]

variable {l R}

/-- *A matrix is symplectic exactly when its rows have Gram matrix {name}`J`* for the standard
symplectic form: the $`(a, b)` entry of $`M J M^T` is the pairing of the rows $`M(a)` and $`M(b)`.
-/
theorem mem_symplecticGroup_iff_forall_toBilin'_J {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    M ∈ symplecticGroup l R ↔ ∀ a b, toBilin' (J l R) (M a) (M b) = J l R a b := by
  have h (a b : l ⊕ l) : (M * J l R * Mᵀ) a b = toBilin' (J l R) (M a) (M b) := by
    rw [toBilin'_apply', mul_mul_apply, transpose_transpose]
  rw [SymplecticGroup.mem_iff, ← Matrix.ext_iff]
  simp only [h]

/-! ### {name}`J` on vectors -/

/-- The $`\operatorname{inl}(i)` entry of $`J v` is {lean}`-v (Sum.inr i)`. -/
@[simp]
theorem J_mulVec_apply_inl (v : l ⊕ l → R) (i : l) : (J l R *ᵥ v) (Sum.inl i) = -v (Sum.inr i) := by
  simp [J, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_apply, Matrix.one_apply]

/-- The $`\operatorname{inr}(i)` entry of $`J v` is {lean}`v (Sum.inl i)`. -/
@[simp]
theorem J_mulVec_apply_inr (v : l ⊕ l → R) (i : l) : (J l R *ᵥ v) (Sum.inr i) = v (Sum.inl i) := by
  simp [J, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- {name}`J` sends the basis vector $`e_{\operatorname{inl}(i)}` to $`e_{\operatorname{inr}(i)}`.
-/
theorem J_mulVec_single_inl (i : l) :
    J l R *ᵥ Pi.single (Sum.inl i) 1 = Pi.single (Sum.inr i) 1 := by
  ext (k | k) <;> simp [Pi.single_apply]

/-- {name}`J` sends the basis vector $`e_{\operatorname{inr}(i)}` to $`-e_{\operatorname{inl}(i)}`.
-/
theorem J_mulVec_single_inr (i : l) :
    J l R *ᵥ Pi.single (Sum.inr i) 1 = -Pi.single (Sum.inl i) 1 := by
  ext (k | k) <;> simp [Pi.single_apply]

/-- *Cancelling a conjugation by {name}`J`*: since {name}`J` is a unit, {lean}`X` is the
{name}`J`-conjugate of {lean}`Y` exactly when $`X \cdot J = J \cdot Y`. This is Mathlib's
{name}`Matrix.mul_inv_eq_iff_eq_mul_of_invertible` with the invertibility of {name}`J` supplied;
every identity below that moves a matrix past {name}`J` is an instance of it. -/
theorem eq_J_conj_iff_mul_J_eq (X Y : Matrix (l ⊕ l) (l ⊕ l) R) :
    X = J l R * Y * (J l R)⁻¹ ↔ X * J l R = J l R * Y := by
  have : Invertible (J l R) := (isUnit_J l R).invertible
  rw [eq_comm, mul_inv_eq_iff_eq_mul_of_invertible, eq_comm]

/-- Sandwiching twice by the standard symplectic matrix is the identity:
$`J \cdot (J \cdot M \cdot J) \cdot J = M`, since $`J \cdot J = -1`. -/
theorem J_mul_mul_J_mul_J (M : Matrix (l ⊕ l) (l ⊕ l) R) :
    J l R * (J l R * M * J l R) * J l R = M := by
  calc J l R * (J l R * M * J l R) * J l R = (J l R * J l R) * M * (J l R * J l R) := by
        noncomm_ring
    _ = M := by simp [J_squared]

/-- *The involution $`X \mapsto J X^T J` on a matrix unit*: it sends {lean}`single a b r` to
$`-\operatorname{sgn}(a) \operatorname{sgn}(b) \cdot \operatorname{single}(\operatorname{swap}(b), \operatorname{swap}(a), r)`,
where {lean}`b.swap` and {lean}`a.swap` are the coordinates paired with {lean}`b` and {lean}`a` and
the signs are those of {name}`TauCeti.Symplectic.coordSign`. -/
theorem J_mul_transpose_single_mul_J (a b : l ⊕ l) (r : R) :
    J l R * (single a b r)ᵀ * J l R =
      -(((coordSign a * coordSign b : ℤ) : R) • single b.swap a.swap r) := by
  ext x y
  have hcol (w : l ⊕ l) :
      (J l R * single b a r) x w = if w = a then J l R x b * r else 0 := by
    split_ifs with hw
    · rw [hw, mul_single_apply_same]
    · exact mul_single_apply_of_ne (hbj := hw) ..
  rw [transpose_single, Matrix.mul_apply,
    Fintype.sum_congr _ _ fun w => by rw [hcol, ite_mul, zero_mul],
    Fintype.sum_ite_eq' a, J_apply_eq_ite, J_apply_eq_ite,
    Matrix.neg_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
  by_cases hx : x = b.swap
  · subst hx
    by_cases hy : y = a.swap
    · subst hy
      simp [mul_comm, mul_left_comm]
    · simp [hy, Ne.symm hy]
  · have hxb : b ≠ x.swap := fun h => hx (by rw [h, Sum.swap_swap])
    simp [hxb, Ne.symm hx]

/-! ### Congruence transforms and symplectic defects modulo an ideal -/

/-- The congruence transform $`C \cdot J \cdot C^T` of {name}`J` by a rectangular matrix {lean}`C`
is antisymmetric. -/
theorem transpose_mul_J_mul_transpose {m : Type*} (C : Matrix m (l ⊕ l) R) :
    (C * J l R * Cᵀ)ᵀ = -(C * J l R * Cᵀ) := by
  simp [transpose_mul, Matrix.mul_assoc]

/-- The congruence transform $`C \cdot J \cdot C^T` of {name}`J` has zero diagonal, in every
characteristic: its entries are the values of the standard alternating form on pairs of rows of
{lean}`C`. -/
@[simp]
theorem mul_J_mul_transpose_apply_self {m : Type*} (C : Matrix m (l ⊕ l) R) (i : m) :
    (C * J l R * Cᵀ) i i = 0 := by
  simp [J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_comm]

/-- The defect $`M \cdot J \cdot M^T - J` of a matrix is antisymmetric. -/
theorem transpose_mul_J_mul_transpose_sub_J (M : Matrix (l ⊕ l) (l ⊕ l) R) :
    (M * J l R * Mᵀ - J l R)ᵀ = -(M * J l R * Mᵀ - J l R) := by
  rw [transpose_sub, transpose_mul_J_mul_transpose, J_transpose, neg_sub_neg, neg_sub]

/-- The defect $`M \cdot J \cdot M^T - J` of a matrix has zero diagonal. -/
theorem mul_J_mul_transpose_sub_J_apply_self (M : Matrix (l ⊕ l) (l ⊕ l) R) (i : l ⊕ l) :
    (M * J l R * Mᵀ - J l R) i i = 0 := by
  simp

/-- *The linearized symplectic equation is solvable over an ideal.* An alternating matrix {lean}`E`
with entries in an ideal {lean}`I` is minus the linearized symplectic defect
$`X \cdot J + J \cdot X^T` of a matrix $`X` with entries in {lean}`I`. No division by two is needed,
so this holds in every characteristic. -/
theorem exists_entries_mem_add_mul_J_add_J_mul_transpose_eq_zero (I : Ideal R)
    (E : Matrix (l ⊕ l) (l ⊕ l) R) (hE_mem : ∀ i j, E i j ∈ I) (hE_transpose : Eᵀ = -E)
    (hE_diag : ∀ i, E i i = 0) :
    ∃ X : Matrix (l ⊕ l) (l ⊕ l) R, (∀ i j, X i j ∈ I) ∧ E + X * J l R + J l R * Xᵀ = 0 := by
  -- The matrix `X` is built from `Matrix.subTransposeEqEquiv`, which avoids division by two.
  let _ : LinearOrder (l ⊕ l) := IsWellOrder.linearOrder WellOrderingRel
  have hQ : (-E)ᵀ = -(-E) := by rw [transpose_neg, hE_transpose]
  have hQd : ∀ i, (-E) i i = 0 := fun i => by simp [hE_diag]
  let Y : Matrix (l ⊕ l) (l ⊕ l) R := ((subTransposeEqEquiv hQ hQd).symm 0).val
  have hY_mem : ∀ i j, Y i j ∈ I := fun i j => by
    simp only [Y, coe_subTransposeEqEquiv_symm_apply, Pi.zero_apply, zero_add]
    split_ifs
    · exact I.neg_mem (hE_mem i j)
    · exact I.zero_mem
  have hY_sub : Y - Yᵀ = -E := ((subTransposeEqEquiv hQ hQd).symm 0).property
  have hX_mul_J : -(Y * J l R) * J l R = Y := by
    rw [Matrix.neg_mul, Matrix.mul_assoc, J_squared]
    simp
  have hJ_mul_Xt : J l R * (-(Y * J l R))ᵀ = -Yᵀ := by
    simp [transpose_mul, J_transpose, ← Matrix.mul_assoc, J_squared]
  refine ⟨-(Y * J l R), fun i j => I.neg_mem (mul_apply_mem_right hY_mem (J l R) i j), ?_⟩
  rw [hX_mul_J, hJ_mul_Xt]
  calc
    E + Y + -Yᵀ = E + (Y - Yᵀ) := by abel
    _ = 0 := by rw [hY_sub, add_neg_cancel]

/-- *The symplectic defect after a linearized correction.* If $`M \cdot J \cdot M^T - J = E` and
$`E + X \cdot J + J \cdot X^T = 0`, the defect of $`(1 + X) \cdot M` is the sum of the terms
quadratic in {lean}`X` and {lean}`E`. -/
theorem one_add_mul_mul_J_mul_transpose_sub_J {M E X : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : M * J l R * Mᵀ - J l R = E) (hX : E + X * J l R + J l R * Xᵀ = 0) :
    (1 + X) * M * J l R * ((1 + X) * M)ᵀ - J l R =
      X * E + E * Xᵀ + X * J l R * Xᵀ + X * E * Xᵀ := by
  calc
    (1 + X) * M * J l R * ((1 + X) * M)ᵀ - J l R =
        (1 + X) * (M * J l R * Mᵀ) * (1 + Xᵀ) - J l R := by
          rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one]
          noncomm_ring
    _ = (1 + X) * (J l R + E) * (1 + Xᵀ) - J l R := by rw [← hM, add_sub_cancel]
    _ = (E + X * J l R + J l R * Xᵀ) +
          (X * E + E * Xᵀ + X * J l R * Xᵀ + X * E * Xᵀ) := by
        noncomm_ring
    _ = _ := by rw [hX, zero_add]

/-- *The symplectic defect modulo an ideal.* If {lean}`L` is congruent entrywise to {lean}`M` modulo
{lean}`𝔞` and the defect $`M \cdot J \cdot M^T - J` has entries in {lean}`𝔞`, so does the defect of
{lean}`L`. -/
theorem mul_J_mul_transpose_sub_J_mem_of_sub_mem {𝔞 : Ideal R}
    {L M : Matrix (l ⊕ l) (l ⊕ l) R} (hLM : ∀ i j, (L - M) i j ∈ 𝔞)
    (hM : ∀ i j, (M * J l R * Mᵀ - J l R) i j ∈ 𝔞) (i j : l ⊕ l) :
    (L * J l R * Lᵀ - J l R) i j ∈ 𝔞 := by
  set D := L - M
  have hL : L = M + D := by simp [D]
  have hD : ∀ i j, (D * J l R) i j ∈ 𝔞 := mul_apply_mem_right hLM (J l R)
  have hDt : ∀ i j, Dᵀ i j ∈ 𝔞 := fun i j ↦ hLM j i
  have h : L * J l R * Lᵀ - J l R = (M * J l R * Mᵀ - J l R) + D * J l R * Mᵀ +
      M * J l R * Dᵀ + D * J l R * Dᵀ := by
    rw [hL, Matrix.transpose_add]
    noncomm_ring
  rw [h]
  simp only [Matrix.add_apply]
  exact 𝔞.add_mem (𝔞.add_mem (𝔞.add_mem (hM i j)
    (mul_apply_mem_right hD Mᵀ i j)) (mul_apply_mem_left hDt (M * J l R) i j))
    (mul_apply_mem_left hDt (D * J l R) i j)

/-- Correcting a matrix {lean}`M` with $`M \cdot J \cdot M^T - J = E` by $`1 + X`, where {lean}`X`
has entries in a square-zero ideal and $`E + X \cdot J + J \cdot X^T = 0`, gives a symplectic
matrix. -/
theorem one_add_mul_mem_symplecticGroup {I : Ideal R} (hI : I ^ 2 = (⊥ : Ideal R))
    {M E X : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : M * J l R * Mᵀ - J l R = E) (hX_mem : ∀ i j, X i j ∈ I)
    (hX : E + X * J l R + J l R * Xᵀ = 0) :
    (1 + X) * M ∈ symplecticGroup l R := by
  have hXt_mem : ∀ i j, Xᵀ i j ∈ I := fun i j => hX_mem j i
  have hXJ_mem : ∀ i j, (X * J l R) i j ∈ I := mul_apply_mem_right hX_mem (J l R)
  -- The entries of `E = -(X * J + J * Xᵀ)` lie in `I`.
  have hE_mem : ∀ i j, E i j ∈ I := fun i j => by
    have hE : E = -(X * J l R + J l R * Xᵀ) := by
      rw [eq_neg_iff_add_eq_zero, ← add_assoc]
      exact hX
    rw [hE, Matrix.neg_apply, Matrix.add_apply]
    exact I.neg_mem (I.add_mem (hXJ_mem i j) (mul_apply_mem_left hXt_mem (J l R) i j))
  have hX_mul_E : X * E = 0 := mul_eq_zero_of_mul_eq_bot (sq I ▸ hI) hX_mem hE_mem
  have hE_mul_Xt : E * Xᵀ = 0 := mul_eq_zero_of_mul_eq_bot (sq I ▸ hI) hE_mem hXt_mem
  have hXJ_mul_Xt : X * J l R * Xᵀ = 0 :=
    mul_eq_zero_of_mul_eq_bot (sq I ▸ hI) hXJ_mem hXt_mem
  rw [SymplecticGroup.mem_iff, ← sub_eq_zero, one_add_mul_mul_J_mul_transpose_sub_J hM hX,
    hX_mul_E, hE_mul_Xt, hXJ_mul_Xt]
  simp

/-! ### The symmetric matrix $`\Psi^T \cdot J - J \cdot \Psi` and frame changes -/

/-- For any square matrix {lean}`Ψ`, the matrix $`\Psi^T \cdot J - J \cdot \Psi` is symmetric. When
{lean}`Ψ` is symplectic it is $`(\Psi + 1)^T \cdot (-J \cdot (\Psi - 1))`, the numerator of the
Cayley transform of {lean}`Ψ`. -/
theorem transpose_transpose_mul_J_sub_J_mul (Ψ : Matrix (l ⊕ l) (l ⊕ l) R) :
    (Ψᵀ * J l R - J l R * Ψ)ᵀ = Ψᵀ * J l R - J l R * Ψ := by
  simp only [transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
    Matrix.mul_neg]
  abel

/-- For a symplectic matrix {lean}`Ψ`, the symmetric matrix $`\Psi^T \cdot J - J \cdot \Psi` factors
as $`(\Psi + 1)^T \cdot -(J \cdot (\Psi - 1))`, the numerator of the Cayley transform of {lean}`Ψ`.
-/
theorem transpose_mul_J_sub_J_mul_eq_transpose_mul_neg_J_mul {Ψ : Matrix (l ⊕ l) (l ⊕ l) R}
    (hΨ : Ψ ∈ symplecticGroup l R) :
    Ψᵀ * J l R - J l R * Ψ = (Ψ + 1)ᵀ * -(J l R * (Ψ - 1)) := by
  rw [transpose_add, transpose_one]
  simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, SymplecticGroup.mem_iff'.1 hΨ]
  abel

/-- For a symplectic matrix {lean}`Ψ` and a scalar {lean}`c`, the symmetric matrix
$`\Psi^T \cdot J - J \cdot \Psi + c \cdot ((\Psi - 1)^T \cdot (\Psi - 1))` factors as
$`(\Psi + 1 - c \cdot (J \cdot (\Psi - 1)))^T \cdot -(J \cdot (\Psi - 1))`. For $`c = 0` this is
{name}`Matrix.transpose_mul_J_sub_J_mul_eq_transpose_mul_neg_J_mul`. -/
theorem transpose_mul_J_sub_J_mul_add_smul_eq_transpose_mul_neg_J_mul
    {Ψ : Matrix (l ⊕ l) (l ⊕ l) R} (hΨ : Ψ ∈ symplecticGroup l R) (c : R) :
    Ψᵀ * J l R - J l R * Ψ + c • ((Ψ - 1)ᵀ * (Ψ - 1)) =
      (Ψ + 1 - c • (J l R * (Ψ - 1)))ᵀ * -(J l R * (Ψ - 1)) := by
  have hJJ : J l R * (J l R * (Ψ - 1)) = -(Ψ - 1) := by
    rw [← Matrix.mul_assoc, J_squared, neg_one_mul]
  rw [transpose_mul_J_sub_J_mul_eq_transpose_mul_neg_J_mul hΨ]
  conv_rhs => rw [transpose_sub, Matrix.sub_mul, transpose_smul, transpose_mul, J_transpose]
  simp only [Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hJJ, neg_neg,
    smul_neg, sub_neg_eq_add]

/-- *The determinant of $`\Psi^T \cdot J - J \cdot \Psi + c \cdot ((\Psi - 1)^T \cdot (\Psi - 1))`.*
For a symplectic matrix {lean}`Ψ` and any scalar {lean}`c`, this determinant factors as
$`\det (\Psi + 1 - c \cdot (J \cdot (\Psi - 1))) \cdot \det (\Psi - 1)`. -/
theorem det_transpose_mul_J_sub_J_mul_add_smul {Ψ : Matrix (l ⊕ l) (l ⊕ l) R}
    (hΨ : Ψ ∈ symplecticGroup l R) (c : R) :
    (Ψᵀ * J l R - J l R * Ψ + c • ((Ψ - 1)ᵀ * (Ψ - 1))).det =
      (Ψ + 1 - c • (J l R * (Ψ - 1))).det * (Ψ - 1).det := by
  rw [transpose_mul_J_sub_J_mul_add_smul_eq_transpose_mul_neg_J_mul hΨ, det_mul, det_transpose]
  simp [det_neg, Fintype.card_sum, (Even.add_self _).neg_one_pow]

/-- *The kernel of $`\Psi^T \cdot J - J \cdot \Psi + c \cdot ((\Psi - 1)^T \cdot (\Psi - 1))`.* For
a symplectic matrix {lean}`Ψ` such that $`\det (\Psi + 1 - c \cdot (J \cdot (\Psi - 1)))` is a
non-zero-divisor, the kernel of this symmetric matrix is the space of fixed vectors of {lean}`Ψ`.
For $`c = 0` over a field the condition is that {lean}`Ψ` does not have the eigenvalue $`-1`. -/
theorem ker_mulVecLin_transpose_mul_J_sub_J_mul_add_smul {Ψ : Matrix (l ⊕ l) (l ⊕ l) R}
    (hΨ : Ψ ∈ symplecticGroup l R) {c : R}
    (h : (Ψ + 1 - c • (J l R * (Ψ - 1))).det ∈ nonZeroDivisors R) :
    LinearMap.ker (Ψᵀ * J l R - J l R * Ψ + c • ((Ψ - 1)ᵀ * (Ψ - 1))).mulVecLin =
      LinearMap.ker (Ψ - 1).mulVecLin := by
  have hinj : Function.Injective ((Ψ + 1 - c • (J l R * (Ψ - 1)))ᵀ * J l R).mulVec := by
    refine mulVec_injective_of_det_mem_nonZeroDivisors ?_
    rw [det_mul, det_transpose, det_J, mul_one]
    exact h
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_apply, Matrix.mul_neg, ← Matrix.mul_assoc, neg_mulVec,
    neg_eq_zero, transpose_mul_J_sub_J_mul_add_smul_eq_transpose_mul_neg_J_mul hΨ]
  rw [← mulVec_mulVec]
  exact ⟨fun hv ↦ hinj (hv.trans (mulVec_zero _).symm), fun hv ↦ by rw [hv, mulVec_zero]⟩

/-- For a symplectic matrix {lean}`Ψ` such that $`\det (\Psi + 1 - c \cdot (J \cdot (\Psi - 1)))` is
a non-zero-divisor, the determinant of the symmetric matrix
$`\Psi^T \cdot J - J \cdot \Psi + c \cdot ((\Psi - 1)^T \cdot (\Psi - 1))` vanishes exactly when
{lean}`(Ψ - 1).det = 0`. -/
theorem det_transpose_mul_J_sub_J_mul_add_smul_eq_zero_iff {Ψ : Matrix (l ⊕ l) (l ⊕ l) R}
    (hΨ : Ψ ∈ symplecticGroup l R) {c : R}
    (h : (Ψ + 1 - c • (J l R * (Ψ - 1))).det ∈ nonZeroDivisors R) :
    (Ψᵀ * J l R - J l R * Ψ + c • ((Ψ - 1)ᵀ * (Ψ - 1))).det = 0 ↔ (Ψ - 1).det = 0 := by
  rw [det_transpose_mul_J_sub_J_mul_add_smul hΨ, mul_left_mem_nonZeroDivisors_eq_zero_iff h]

/-- On every vector, the quadratic form of $`B^T \cdot J - J \cdot B` is twice the quadratic form of
$`-(J \cdot B)`. -/
theorem dotProduct_transpose_mul_J_sub_J_mul_mulVec (B : Matrix (l ⊕ l) (l ⊕ l) R)
    (v : l ⊕ l → R) :
    v ⬝ᵥ (Bᵀ * J l R - J l R * B) *ᵥ v = 2 * (v ⬝ᵥ (-(J l R * B)) *ᵥ v) := by
  have h : v ⬝ᵥ (Bᵀ * J l R) *ᵥ v = -(v ⬝ᵥ (J l R * B) *ᵥ v) := by
    rw [← dotProduct_transpose_mulVec, transpose_mul, transpose_transpose, J_transpose,
      Matrix.neg_mul, neg_mulVec, dotProduct_neg]
  rw [sub_mulVec, dotProduct_sub, h, neg_mulVec, dotProduct_neg]
  ring

/-- For a symmetric {lean}`S` and $`K = J \cdot S`, the matrix $`K^T \cdot J - J \cdot K` is
$`2 \cdot S`. This is the linearization at $`\Psi = 1` of $`\Psi^T \cdot J - J \cdot \Psi` along
$`\Psi = 1 + K`. -/
theorem transpose_J_mul_mul_J_sub_J_mul_J_mul {S : Matrix (l ⊕ l) (l ⊕ l) R} (hS : S.IsSymm) :
    (J l R * S)ᵀ * J l R - J l R * (J l R * S) = (2 : R) • S := by
  rw [transpose_mul, J_transpose, hS.eq, ← Matrix.mul_assoc, Matrix.mul_assoc, Matrix.neg_mul,
    J_squared]
  simp only [Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul, neg_neg, two_smul, sub_neg_eq_add]

/-- If {lean}`S` is symmetric and $`G'^T \cdot J \cdot G + G^T \cdot J \cdot G' = 0`, as for the
derivative {lean}`G'` of a path {lean}`G` of symplectic matrices, then
$`G^T \cdot S \cdot G + G^T \cdot J \cdot G'` is symmetric. This is the matrix of the equation
$`\Psi' = J \cdot S \cdot \Psi` after a change of frame by {lean}`G`. -/
theorem IsSymm.transpose_mul_mul_add_transpose_mul_J_mul {S G G' : Matrix (l ⊕ l) (l ⊕ l) R}
    (hS : S.IsSymm) (h : G'ᵀ * J l R * G + Gᵀ * J l R * G' = 0) :
    (Gᵀ * S * G + Gᵀ * J l R * G').IsSymm := by
  simp only [IsSymm, transpose_add, transpose_mul, transpose_transpose, hS.eq, J_transpose,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_right_inj, neg_eq_iff_eq_neg]
  simpa only [Matrix.mul_assoc] using eq_neg_of_add_eq_zero_left h

/-! ### The symplectic shear -/

/-- The *symplectic shear* $`1 + (\Psi - 1) \cdot (1 - b \cdot (J \cdot (\Psi - 1)))^{-1}` of a
matrix {lean}`Ψ` by a scalar {lean}`b`. It preserves symplecticity
({forward}`Matrix.symplecticShear_mem_symplecticGroup`). When
$`N = 1 - b \cdot (J \cdot (\Psi - 1))` is singular, the shear is the identity matrix. When $`N` is
invertible, its fixed vectors are exactly those of {lean}`Ψ`
({forward}`Matrix.eigenspace_symplecticShear`),
$`(\operatorname{symplecticShear}(b, \Psi) + 1) \cdot N` is
$`\Psi + 1 - (2 \cdot b) \cdot (J \cdot (\Psi - 1))`
({forward}`Matrix.symplecticShear_add_one_mul`), and congruence by $`N` takes its matrix
$`\Phi^T \cdot J - J \cdot \Phi` to
$`\Psi^T \cdot J - J \cdot \Psi + (2 \cdot b) \cdot ((\Psi - 1)^T \cdot (\Psi - 1))`
({forward}`Matrix.transpose_mul_transpose_mul_J_sub_J_mul_symplecticShear_mul`). -/
noncomputable def symplecticShear (b : R) (Ψ : Matrix (l ⊕ l) (l ⊕ l) R) :
    Matrix (l ⊕ l) (l ⊕ l) R :=
  1 + (Ψ - 1) * (1 - b • (J l R * (Ψ - 1)))⁻¹

section SymplecticShear

variable {b : R} {Ψ : Matrix (l ⊕ l) (l ⊕ l) R}

/-- With $`N = 1 - b \cdot (J \cdot D)`, the product $`N^T \cdot J \cdot D` is
$`J \cdot D - b \cdot (D^T \cdot D)`. -/
private theorem transpose_one_sub_smul_J_mul_mul_J_mul (b : R) (D : Matrix (l ⊕ l) (l ⊕ l) R) :
    (1 - b • (J l R * D))ᵀ * J l R * D = J l R * D - b • (Dᵀ * D) := by
  simp only [transpose_sub, transpose_one, transpose_smul, transpose_mul, J_transpose,
    Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, J_squared, smul_neg, neg_neg]

/-- With $`N = 1 - b \cdot (J \cdot D)`, the product $`D^T \cdot J \cdot N` is
$`D^T \cdot J + b \cdot (D^T \cdot D)`. -/
private theorem transpose_mul_J_mul_one_sub_smul_J_mul (b : R) (D : Matrix (l ⊕ l) (l ⊕ l) R) :
    Dᵀ * J l R * (1 - b • (J l R * D)) = Dᵀ * J l R + b • (Dᵀ * D) := by
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (J l R) (J l R), J_squared, neg_one_mul, Matrix.mul_neg, smul_neg,
    sub_neg_eq_add]

/-- The defining formula of {name}`symplecticShear`, for unfolding it outside this file. -/
theorem symplecticShear_def (b : R) (Ψ : Matrix (l ⊕ l) (l ⊕ l) R) :
    symplecticShear b Ψ = 1 + (Ψ - 1) * (1 - b • (J l R * (Ψ - 1)))⁻¹ := (rfl)

/-- The shear by $`0` is the identity. -/
@[simp] theorem symplecticShear_zero (Ψ : Matrix (l ⊕ l) (l ⊕ l) R) : symplecticShear 0 Ψ = Ψ := by
  simp [symplecticShear]

/-- Where $`N = 1 - b \cdot (J \cdot (\Psi - 1))` is invertible,
$`\operatorname{symplecticShear}(b, \Psi) \cdot N` is $`\Psi - b \cdot (J \cdot (\Psi - 1))`. -/
theorem symplecticShear_mul (h : IsUnit (1 - b • (J l R * (Ψ - 1))).det) :
    symplecticShear b Ψ * (1 - b • (J l R * (Ψ - 1))) = Ψ - b • (J l R * (Ψ - 1)) := by
  rw [symplecticShear, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ h,
    Matrix.mul_one]
  abel

/-- Where $`N = 1 - b \cdot (J \cdot (\Psi - 1))` is invertible,
$`(\operatorname{symplecticShear}(b, \Psi) + 1) \cdot N` is
$`\Psi + 1 - (2 \cdot b) \cdot (J \cdot (\Psi - 1))`, so the shear does not have the eigenvalue
$`-1` exactly when this matrix is invertible. -/
theorem symplecticShear_add_one_mul (h : IsUnit (1 - b • (J l R * (Ψ - 1))).det) :
    (symplecticShear b Ψ + 1) * (1 - b • (J l R * (Ψ - 1))) =
      Ψ + 1 - (2 * b) • (J l R * (Ψ - 1)) := by
  rw [Matrix.add_mul, symplecticShear_mul h, Matrix.one_mul, two_mul, add_smul]
  abel

/-- Where $`N = 1 - b \cdot (J \cdot (\Psi - 1))` is invertible,
$`\operatorname{symplecticShear}(b, \Psi) \cdot N` is $`(\Psi - 1) + N`, the form in which the
congruences below expand. -/
private theorem symplecticShear_mul_eq_sub_one_add (h : IsUnit (1 - b • (J l R * (Ψ - 1))).det) :
    symplecticShear b Ψ * (1 - b • (J l R * (Ψ - 1))) = Ψ - 1 + (1 - b • (J l R * (Ψ - 1))) := by
  rw [symplecticShear_mul h]
  abel

/-- The shear of a symplectic matrix is symplectic for every scalar {lean}`b`. -/
theorem symplecticShear_mem_symplecticGroup (hΨ : Ψ ∈ symplecticGroup l R) (b : R) :
    symplecticShear b Ψ ∈ symplecticGroup l R := by
  set N := 1 - b • (J l R * (Ψ - 1)) with hN
  by_cases h : IsUnit N.det
  swap
  · rw [symplecticShear, ← hN, nonsing_inv_apply_not_isUnit N h, Matrix.mul_zero, add_zero]
    exact one_mem _
  have hX : symplecticShear b Ψ * N = Ψ - 1 + N := symplecticShear_mul_eq_sub_one_add h
  rw [SymplecticGroup.mem_iff'] at hΨ ⊢
  have hcong : Nᵀ * ((symplecticShear b Ψ)ᵀ * J l R * symplecticShear b Ψ) * N =
      Nᵀ * J l R * N := by
    calc Nᵀ * ((symplecticShear b Ψ)ᵀ * J l R * symplecticShear b Ψ) * N
        = (symplecticShear b Ψ * N)ᵀ * J l R * (symplecticShear b Ψ * N) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Ψᵀ * J l R * Ψ - J l R + Nᵀ * J l R * N := by
          rw [hX, transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
            hN, transpose_mul_J_mul_one_sub_smul_J_mul, transpose_one_sub_smul_J_mul_mul_J_mul]
          simp only [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one]
          abel
      _ = Nᵀ * J l R * N := by rw [hΨ, sub_self, zero_add]
  have hNu : IsUnit N := (isUnit_iff_isUnit_det N).2 h
  have hNTu : IsUnit Nᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact h)
  exact hNTu.mul_left_cancel (hNu.mul_right_cancel hcong)

/-- Congruence by $`N = 1 - b \cdot (J \cdot (\Psi - 1))` takes the matrix
$`\Phi^T \cdot J - J \cdot \Phi` of the shear $`\Phi = \operatorname{symplecticShear}(b, \Psi)` to
$`\Psi^T \cdot J - J \cdot \Psi + (2 \cdot b) \cdot ((\Psi - 1)^T \cdot (\Psi - 1))`. -/
theorem transpose_mul_transpose_mul_J_sub_J_mul_symplecticShear_mul
    (h : IsUnit (1 - b • (J l R * (Ψ - 1))).det) :
    (1 - b • (J l R * (Ψ - 1)))ᵀ *
        ((symplecticShear b Ψ)ᵀ * J l R - J l R * symplecticShear b Ψ) *
        (1 - b • (J l R * (Ψ - 1))) =
      Ψᵀ * J l R - J l R * Ψ + (2 * b) • ((Ψ - 1)ᵀ * (Ψ - 1)) := by
  set N := 1 - b • (J l R * (Ψ - 1)) with hN
  have hX : symplecticShear b Ψ * N = Ψ - 1 + N := symplecticShear_mul_eq_sub_one_add h
  calc Nᵀ * ((symplecticShear b Ψ)ᵀ * J l R - J l R * symplecticShear b Ψ) * N
      = (symplecticShear b Ψ * N)ᵀ * J l R * N - Nᵀ * J l R * (symplecticShear b Ψ * N) := by
        simp only [transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Ψᵀ * J l R - J l R * Ψ + (2 * b) • ((Ψ - 1)ᵀ * (Ψ - 1)) := by
        rw [hX, transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
          add_sub_add_right_eq_sub, hN,
          transpose_mul_J_mul_one_sub_smul_J_mul, transpose_one_sub_smul_J_mul_mul_J_mul]
        simp only [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, two_mul, add_smul]
        abel

/-- When $`1 - b \cdot (J \cdot (\Psi - 1))` is invertible, the shear has exactly the same fixed
vectors as {lean}`Ψ`. -/
theorem eigenspace_symplecticShear (h : IsUnit (1 - b • (J l R * (Ψ - 1))).det) :
    Module.End.eigenspace (toLin' (symplecticShear b Ψ)) 1 =
      Module.End.eigenspace (toLin' Ψ) 1 := by
  set N := 1 - b • (J l R * (Ψ - 1)) with hN
  -- On the kernel of Ψ - 1, the change of coordinates N acts as the identity.
  have hfix (v : l ⊕ l → R) (hv : (Ψ - 1) *ᵥ v = 0) : N *ᵥ v = v := by
    rw [hN, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, hv, mulVec_zero, smul_zero,
      sub_zero]
  ext w
  simp only [Module.End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply, one_smul]
  have hker : Ψ *ᵥ w = w ↔ (Ψ - 1) *ᵥ w = 0 := by rw [sub_mulVec, one_mulVec, sub_eq_zero]
  rw [hker, symplecticShear, ← hN, add_mulVec, one_mulVec, add_eq_left, ← mulVec_mulVec]
  constructor
  · intro hw
    have heq := hfix _ hw
    rw [mulVec_mulVec, mul_nonsing_inv N h, one_mulVec] at heq
    rwa [heq]
  · intro hw
    have heq : N⁻¹ *ᵥ w = w := by
      rw [← hfix w hw, mulVec_mulVec, nonsing_inv_mul N h, one_mulVec, hfix w hw]
    rwa [heq]

end SymplecticShear

end Matrix

namespace SymplecticGroup

/-! ### Conjugation, inverse, and orthogonality characterizations -/

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

/-- The matrix inverse $`A^{-1}` is symplectic if and only if {lean}`A` is symplectic. -/
@[simp]
theorem nonsing_inv_mem_iff {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    A⁻¹ ∈ symplecticGroup l R ↔ A ∈ symplecticGroup l R := by
  have hfwd : ∀ {B : Matrix (l ⊕ l) (l ⊕ l) R}, B ∈ symplecticGroup l R →
      B⁻¹ ∈ symplecticGroup l R := fun {B} hB ↦ by
    rw [← coe_inv' ⟨B, hB⟩]
    exact (⟨B, hB⟩⁻¹ : symplecticGroup l R).property
  refine ⟨fun h ↦ ?_, hfwd⟩
  have hA : IsUnit A.det := isUnit_nonsing_inv_det_iff.mp (symplectic_det h)
  simpa only [nonsing_inv_nonsing_inv A hA] using hfwd h

/-- *The transpose of a symplectic matrix is the {name}`J`-conjugate of its inverse.* Mathlib's
{name}`SymplecticGroup.inv_eq_symplectic_inv` computes the inverse as $`-J \cdot A^T \cdot J`;
cancelling the conjugation by {name}`J` solves that identity for $`A^T` instead. -/
theorem transpose_eq_J_conj_inv {A : Matrix (l ⊕ l) (l ⊕ l) R}
    (hA : A ∈ Matrix.symplecticGroup l R) : Aᵀ = J l R * A⁻¹ * (J l R)⁻¹ := by
  rw [eq_J_conj_iff_mul_J_eq, inv_eq_symplectic_inv A hA]
  calc Aᵀ * J l R = J l R * (-J l R) * (Aᵀ * J l R) := by rw [J_mul_neg_J, one_mul]
    _ = J l R * (-J l R * Aᵀ * J l R) := by noncomm_ring

/-- *A matrix whose {name}`J`-conjugate is its inverse transpose is symplectic.* If $`Y \cdot X = 1`
and $`J \cdot X \cdot J^{-1} = Y^T`, that is $`(X^{-1})^T = J \cdot X \cdot J^{-1}`, then {lean}`X`
is symplectic. This is a converse of {name}`SymplecticGroup.transpose_eq_J_conj_inv`, with the left
inverse {lean}`Y` supplied explicitly. -/
theorem mem_of_J_conj_eq_transpose {X Y : Matrix (l ⊕ l) (l ⊕ l) R} (hYX : Y * X = 1)
    (h : J l R * X * (J l R)⁻¹ = Yᵀ) : X ∈ symplecticGroup l R := by
  have hJ : Yᵀ * J l R = J l R * X := (eq_J_conj_iff_mul_J_eq _ _).1 h.symm
  rw [mem_iff', Matrix.mul_assoc, ← hJ, ← Matrix.mul_assoc, ← transpose_mul, hYX, transpose_one,
    Matrix.one_mul]

/-- *Symplectic matrices are the unitary elements for the symplectic adjoint*
$`A \mapsto J^{-1} \cdot A^T \cdot J = -(J \cdot A^T \cdot J)`: a matrix is symplectic exactly when
its adjoint is a left inverse. Mathlib's {name}`SymplecticGroup.inv_left_mul_aux` is the forward
direction. -/
theorem mem_iff_neg_J_mul_transpose_mul_J_mul_eq_one {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    A ∈ symplecticGroup l R ↔ -(J l R * Aᵀ * J l R * A) = 1 := by
  refine ⟨inv_left_mul_aux, fun h => mem_iff'.mpr ?_⟩
  calc Aᵀ * J l R * A = -J l R * J l R * (Aᵀ * J l R * A) := by rw [neg_J_mul_J, one_mul]
    _ = J l R * -(J l R * Aᵀ * J l R * A) := by noncomm_ring
    _ = J l R := by rw [h, mul_one]

/-- *For a matrix commuting with {name}`J`, symplectic means orthogonal*: if
$`A \cdot J = J \cdot A` then $`A \cdot J \cdot A^T = J \cdot (A \cdot A^T)`, which is {name}`J`
exactly when $`A \cdot A^T = 1`, since {name}`J` is a unit. -/
theorem mem_iff_mem_orthogonalGroup_of_commute {A : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : Commute (J l R) A) : A ∈ symplecticGroup l R ↔ A ∈ orthogonalGroup (l ⊕ l) R := by
  rw [mem_iff, mem_orthogonalGroup_iff, ← h.eq, Matrix.mul_assoc, (isUnit_J l R).mul_eq_left]

/-- *An orthogonal symplectic matrix commutes with {name}`J`*: from $`A \cdot J \cdot A^T = J` and
$`A^T \cdot A = 1`, multiplying on the right by {lean}`A` gives $`A \cdot J = J \cdot A`. -/
theorem commute_J_of_mem_orthogonalGroup {A : Matrix (l ⊕ l) (l ⊕ l) R}
    (hS : A ∈ symplecticGroup l R) (hO : A ∈ orthogonalGroup (l ⊕ l) R) :
    Commute (J l R) A := by
  rw [mem_iff] at hS
  rw [mem_orthogonalGroup_iff'] at hO
  calc J l R * A = A * J l R * Aᵀ * A := by rw [hS]
    _ = A * J l R := by rw [Matrix.mul_assoc, hO, Matrix.mul_one]

/-! ### Block matrix characterizations and block Gaussian relations -/

/-- *The block relations of a symplectic matrix.* A matrix $`M = [[A, B], [C, D]]` is symplectic
exactly when $`A^T C = C^T A`, $`B^T D = D^T B` and $`A^T D - C^T B = 1`; this is
{name}`SymplecticGroup.fromBlocks_mem_iff` stated for the blocks {name}`Matrix.toBlocks₁₁`,
{name}`Matrix.toBlocks₁₂`, {name}`Matrix.toBlocks₂₁` and {name}`Matrix.toBlocks₂₂` of an arbitrary
{lean}`M`. -/
theorem mem_iff_toBlocks {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    M ∈ symplecticGroup l R ↔
      M.toBlocks₁₁ᵀ * M.toBlocks₂₁ = M.toBlocks₂₁ᵀ * M.toBlocks₁₁ ∧
        M.toBlocks₁₂ᵀ * M.toBlocks₂₂ = M.toBlocks₂₂ᵀ * M.toBlocks₁₂ ∧
        M.toBlocks₁₁ᵀ * M.toBlocks₂₂ - M.toBlocks₂₁ᵀ * M.toBlocks₁₂ = 1 := by
  conv_lhs => rw [← M.fromBlocks_toBlocks]
  exact fromBlocks_mem_iff

/-- An upper unitriangular block matrix $`[[1, B], [0, 1]]` is symplectic if and only if {lean}`B`
is symmetric. -/
@[simp]
theorem fromBlocks_upper_mem_iff {B : Matrix l l R} :
    fromBlocks 1 B 0 1 ∈ symplecticGroup l R ↔ Bᵀ = B := by
  simp [fromBlocks_mem_iff]

/-- A lower unitriangular block matrix $`[[1, 0], [C, 1]]` is symplectic if and only if {lean}`C` is
symmetric. -/
@[simp]
theorem fromBlocks_lower_mem_iff {C : Matrix l l R} :
    fromBlocks 1 0 C 1 ∈ symplecticGroup l R ↔ Cᵀ = C := by
  simp [fromBlocks_mem_iff, eq_comm]

/-- A block-diagonal matrix $`[[A, 0], [0, D]]` is symplectic if and only if $`A^T \cdot D = 1`. -/
@[simp]
theorem fromBlocks_diagonal_mem_iff {A D : Matrix l l R} :
    fromBlocks A 0 0 D ∈ symplecticGroup l R ↔ Aᵀ * D = 1 := by
  simp [fromBlocks_mem_iff]

/-- *Block lower triangular symplectic matrices.* A matrix $`[[A, 0], [C, D]]` is symplectic
exactly when $`A^T C = C^T A` and $`A^T D = 1`. -/
theorem fromBlocks_zero₁₂_mem_iff {A C D : Matrix l l R} :
    fromBlocks A 0 C D ∈ symplecticGroup l R ↔ Aᵀ * C = Cᵀ * A ∧ Aᵀ * D = 1 := by
  simp [fromBlocks_mem_iff]

/-- *Block upper triangular symplectic matrices.* A matrix $`[[A, B], [0, D]]` is symplectic
exactly when $`B^T D = D^T B` and $`A^T D = 1`. -/
theorem fromBlocks_zero₂₁_mem_iff {A B D : Matrix l l R} :
    fromBlocks A B 0 D ∈ symplecticGroup l R ↔ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D = 1 := by
  simp [fromBlocks_mem_iff]

/-- Scaling the lower left block of a symplectic matrix $`[[A, 0], [C, D]]` keeps it symplectic. -/
theorem fromBlocks_zero₁₂_smul_mem {A C D : Matrix l l R}
    (h : fromBlocks A 0 C D ∈ symplecticGroup l R) (c : R) :
    fromBlocks A 0 (c • C) D ∈ symplecticGroup l R := by
  rw [fromBlocks_zero₁₂_mem_iff] at h ⊢
  rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, h.1]
  exact ⟨rfl, h.2⟩

/-- If a symplectic matrix {lean}`M` has upper-left block with right inverse {lean}`Ainv`, then
{lean}`M.toBlocks₂₁ * Ainv` is symmetric. -/
theorem isSymm_toBlocks₂₁_mul {M : Matrix (l ⊕ l) (l ⊕ l) R} (hM : M ∈ symplecticGroup l R)
    {Ainv : Matrix l l R} (hright : M.toBlocks₁₁ * Ainv = 1) :
    (M.toBlocks₂₁ * Ainv).IsSymm := by
  rw [← Matrix.inv_eq_right_inv hright]
  exact isSymm_mul_nonsing_inv_of_transpose_mul_eq (mem_iff_toBlocks.mp hM).1

/-- If a symplectic matrix {lean}`M` has upper-left block with right inverse {lean}`Ainv`, then
{lean}`Ainv * M.toBlocks₁₂` is symmetric. -/
theorem isSymm_mul_toBlocks₁₂ {M : Matrix (l ⊕ l) (l ⊕ l) R} (hM : M ∈ symplecticGroup l R)
    {Ainv : Matrix l l R} (hright : M.toBlocks₁₁ * Ainv = 1) :
    (Ainv * M.toBlocks₁₂).IsSymm := by
  -- Transpose and block extraction are defined entrywise, so the two index swaps below
  -- hold by definition.
  have h11 : Mᵀ.toBlocks₁₁ = M.toBlocks₁₁ᵀ := rfl
  have h21 : Mᵀ.toBlocks₂₁ = M.toBlocks₁₂ᵀ := rfl
  have hright' : Mᵀ.toBlocks₁₁ * Ainvᵀ = 1 := by
    rw [h11, ← transpose_mul, mul_eq_one_comm.mp hright, transpose_one]
  have h := isSymm_toBlocks₂₁_mul (transpose_mem hM) hright'
  rw [h21, ← transpose_mul] at h
  exact h.eq.symm

/-- If a symplectic matrix {lean}`M` has upper-left block with right inverse {lean}`Ainv`, then its
lower-right block is {lean}`M.toBlocks₂₂ = M.toBlocks₂₁ * Ainv * M.toBlocks₁₂ + Ainvᵀ`. -/
theorem toBlocks₂₂_eq_add_transpose {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : M ∈ symplecticGroup l R) {Ainv : Matrix l l R}
    (hright : M.toBlocks₁₁ * Ainv = 1) :
    M.toBlocks₂₂ = M.toBlocks₂₁ * Ainv * M.toBlocks₁₂ + Ainvᵀ := by
  have hAD : M.toBlocks₁₁ᵀ * M.toBlocks₂₂ = 1 + M.toBlocks₂₁ᵀ * M.toBlocks₁₂ :=
    sub_eq_iff_eq_add.mp (mem_iff_toBlocks.mp hM).2.2
  have hCA : Ainvᵀ * M.toBlocks₂₁ᵀ = M.toBlocks₂₁ * Ainv := by
    rw [← transpose_mul, (isSymm_toBlocks₂₁_mul hM hright).eq]
  calc M.toBlocks₂₂ = (Ainvᵀ * M.toBlocks₁₁ᵀ) * M.toBlocks₂₂ := by
        rw [← transpose_mul, hright, transpose_one, one_mul]
    _ = Ainvᵀ * (M.toBlocks₁₁ᵀ * M.toBlocks₂₂) := by rw [Matrix.mul_assoc]
    _ = Ainvᵀ + (Ainvᵀ * M.toBlocks₂₁ᵀ) * M.toBlocks₁₂ := by rw [hAD]; noncomm_ring
    _ = M.toBlocks₂₁ * Ainv * M.toBlocks₁₂ + Ainvᵀ := by rw [hCA, add_comm]

/-! ### Invertibility of $`A J + J A` over ordered rings and fields -/

/-- For symplectic {lean}`A` over a linearly ordered commutative ring, $`A J + J A` has nonzero
determinant. -/
theorem det_mul_J_add_J_mul_ne_zero [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix (l ⊕ l) (l ⊕ l) R} (hA : A ∈ symplecticGroup l R) :
    (A * J l R + J l R * A).det ≠ 0 := by
  have hkey : (A * J l R + J l R * A) * Aᵀ = J l R * (1 + A * Aᵀ) := by
    rw [Matrix.add_mul, mem_iff.1 hA, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  apply left_ne_zero_of_mul (b := Aᵀ.det)
  rw [← det_mul, hkey, det_mul, det_J, one_mul]
  exact det_one_add_mul_transpose_ne_zero A

/-- *For a symplectic matrix {lean}`A` over a linearly ordered field, $`A J + J A` is invertible.*
-/
theorem isUnit_det_mul_J_add_J_mul {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix (l ⊕ l) (l ⊕ l) K} (hA : A ∈ symplecticGroup l K) :
    IsUnit (A * J l K + J l K * A).det :=
  (det_mul_J_add_J_mul_ne_zero hA).isUnit

end SymplecticGroup
