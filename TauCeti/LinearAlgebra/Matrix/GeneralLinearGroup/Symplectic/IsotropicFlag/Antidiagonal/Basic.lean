/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The antidiagonal symplectic form

Flag varieties and their Schubert cells are usually written for the symplectic group of the
antidiagonal form

```
           [  0   H ]
    Q  =   [        ]        (`TauCeti.JAntidiag m R`),
           [ -H   0 ]
```

on $`R^{m + m}`, where $`H` is the $`m \times m` matrix with ones on its antidiagonal. With the
basis vectors $`u_i = e_i` and $`f_i = e_{2m-1-i}` (zero-based) one has
$`Q(u_i, f_j) = \delta_{ij}`, and the standard isotropic flag
$`\langle u_0\rangle \subset \langle u_0, u_1\rangle \subset \cdots` is spanned by initial segments
of the standard basis: its stabilizer consists of the symplectic matrices that are upper triangular
in these coordinates ({name}`TauCeti.GLSymplecticFin.IsotropicFlag.matrixSubgroup`). The symplectic
carriers are instead built on Mathlib's {name}`Matrix.J`, the form $`[[0, -1], [1, 0]]` on
{forward_lean}`Fin m ⊕ Fin m`, and on its transport {name}`TauCeti.JFin` to
{forward_lean}`Fin (m + m)`.

This file compares the two conventions. The reindexing {forward_lean}`TauCeti.antidiagEquiv m`,
sending {forward_lean}`(Sum.inl i : Fin m ⊕ Fin m)` to $`u_i` and
{forward_lean}`(Sum.inr i : Fin m ⊕ Fin m)` to $`f_i`, carries $`Q` to -{name}`Matrix.J` (the global
negation records $`Q(u_i, f_i) = 1` against
$`J(\operatorname{inl}(i), \operatorname{inr}(i)) = -1`), and equivalently $`Q` is
-{name}`TauCeti.JFin` permuted by the self-dual flag order
{name}`TauCeti.GLSymplecticFin.IsotropicFlag.flagOrder`. Hence a matrix preserves $`Q` exactly when
its reindexing is a symplectic matrix in Mathlib's sense, in the column form $`g^T Q g = Q` of
{name}`SymplecticGroup.mem_iff'` as well as in the row form; on the general linear group this
identifies the matrices preserving $`Q` with {name}`TauCeti.GLSymplecticFin` after the flag-order
reindexing.

For $`m = r + s`, the reordering {forward_lean}`TauCeti.isotropicBlockEquiv r s` lists the basis as
$`u_0, \ldots, u_{r-1}; u_r, \ldots, u_{m-1}, f_r, \ldots, f_{m-1}; f_0, \ldots, f_{r-1}`, the basis
adapted to the isotropic subspace $`U = \langle u_0, \ldots, u_{r-1}\rangle` and its orthogonal
$`U \oplus W_0`. Writing $`C` for the matrix with these columns, $`C^T Q C` is the block form

```
               [  0    0    1 ]
    J_(r,s) =  [  0    J₀   0 ],     J₀ = [[0, 1], [-1, 0]] = -Matrix.J (Fin s) R,
               [ -1    0    0 ]
```

the coordinates in which the stabilizer of $`U` is studied as a block-triangular parabolic.
Everything holds over an arbitrary commutative ring, including characteristic $`2` and the cases
$`r = 0`, $`s = 0` and $`m = 0`.

## Main declarations

* {forward}`TauCeti.JAntidiag`: the antidiagonal alternating form $`[[0, H], [-H, 0]]` on
  {forward_lean}`Fin (m + m)`.
* {forward}`TauCeti.antidiagEquiv`: the reindexing {forward_lean}`Fin m ⊕ Fin m ≃ Fin (m + m)`,
  $`\operatorname{inl}(i) \mapsto i`, $`\operatorname{inr}(i) \mapsto 2m - 1 - i`.
* {forward}`TauCeti.isotropicBlockEquiv`: the reordering of
  {forward_lean}`Fin (r + s) ⊕ Fin (r + s)` adapted to a rank-$`r` isotropic subspace.

## Main results

* {forward}`TauCeti.JAntidiag_submatrix_antidiagEquiv`: $`Q` reindexed by
  {forward (full := TauCeti.antidiagEquiv)}`antidiagEquiv` is -{name}`Matrix.J`.
* {forward}`TauCeti.JAntidiag_eq_neg_submatrix_flagOrder`: $`Q` is -{name}`TauCeti.JFin` permuted by
  the flag order.
* {forward}`TauCeti.transpose_mul_JAntidiag_mul_self_iff` and
  {forward}`TauCeti.mul_JAntidiag_mul_transpose_iff`: a matrix preserves $`Q` exactly when its
  reindexing lies in {name}`Matrix.symplecticGroup`.
* {forward}`TauCeti.GLSymplecticFin.mem_iff_JAntidiag`: membership in
  {forward_lean (ns := TauCeti.GLSymplecticFin)}`GLSymplecticFin` is preservation of $`Q` after the
  flag-order reindexing.
* {forward}`TauCeti.diagonal_mul_JAntidiag_mul_transpose_eq_smul_iff`: a diagonal matrix scales $`Q`
  by $`c` exactly when its entries at $`u_i` and $`f_i` multiply to $`c` for every $`i`.
* {forward}`TauCeti.neg_J_submatrix_isotropicBlockEquiv` and
  {forward}`TauCeti.toMatrix_mul_JAntidiag_mul_transpose_isotropicBlockEquiv`: the Gram matrix of
  the reordered basis is $`J_{r,s}`, in sum coordinates and as $`C^T Q C` in
  {forward_lean}`Fin (m + m)` coordinates.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §24.6 (symplectic groups and isotropic flags).
-/

public section

open Matrix

namespace TauCeti

open GLSymplecticFin.IsotropicFlag

variable (m : ℕ) (R : Type*) [CommRing R]

/-! ### The antidiagonal form and its reindexing -/

/-- The *antidiagonal alternating form* $`[[0, H], [-H, 0]]` on {lean}`Fin (m + m)`, where $`H` is
the $`m \times m` matrix with ones on its antidiagonal. With $`u_i = e_i` and $`f_i = e_{2m-1-i}` it
pairs $`u_i` with $`f_j` to $`\delta_{ij}` ({forward}`TauCeti.JAntidiag_castAdd_rev_addNat`). -/
def JAntidiag : Matrix (Fin (m + m)) (Fin (m + m)) R :=
  (fromBlocks 0 (of fun i j : Fin m ↦ if i = j.rev then 1 else 0)
    (-of fun i j : Fin m ↦ if i = j.rev then 1 else 0) 0).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm

/-- The reindexing from Mathlib's symplectic coordinates {lean}`Fin m ⊕ Fin m` to the antidiagonal
coordinates: {forward_lean}`(Sum.inl i : Fin m ⊕ Fin m)` goes to $`u_i = e_i` and
{forward_lean}`(Sum.inr i : Fin m ⊕ Fin m)` to $`f_i = e_{2m-1-i}`. It is {name}`finSumFinEquiv`
followed by the self-dual flag order. -/
def antidiagEquiv : Fin m ⊕ Fin m ≃ Fin (m + m) :=
  finSumFinEquiv.trans (flagOrder m)

variable {m}

@[simp]
theorem antidiagEquiv_inl (i : Fin m) : antidiagEquiv m (Sum.inl i) = i.castAdd m := by
  simp [antidiagEquiv]

@[simp]
theorem antidiagEquiv_inr (i : Fin m) : antidiagEquiv m (Sum.inr i) = i.rev.addNat m := by
  simp [antidiagEquiv, Fin.natAdd_eq_addNat]

@[simp]
theorem antidiagEquiv_symm_castAdd (i : Fin m) :
    (antidiagEquiv m).symm (i.castAdd m) = Sum.inl i := by
  rw [Equiv.symm_apply_eq, antidiagEquiv_inl]

@[simp]
theorem antidiagEquiv_symm_addNat (i : Fin m) :
    (antidiagEquiv m).symm (i.addNat m) = Sum.inr i.rev := by
  rw [Equiv.symm_apply_eq, antidiagEquiv_inr, Fin.rev_rev]

/-- The self-dual flag order undoes the reversal in {name}`antidiagEquiv`. -/
@[simp]
theorem flagOrder_antidiagEquiv (x : Fin m ⊕ Fin m) :
    flagOrder m (antidiagEquiv m x) = finSumFinEquiv x := by
  rw [← flagOrder_symm, antidiagEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

@[simp]
theorem JAntidiag_castAdd_castAdd (i j : Fin m) :
    JAntidiag m R (i.castAdd m) (j.castAdd m) = 0 := by
  simp [JAntidiag]

@[simp]
theorem JAntidiag_addNat_addNat (i j : Fin m) :
    JAntidiag m R (i.addNat m) (j.addNat m) = 0 := by
  simp [JAntidiag, ← Fin.natAdd_eq_addNat]

@[simp]
theorem JAntidiag_castAdd_addNat (i j : Fin m) :
    JAntidiag m R (i.castAdd m) (j.addNat m) = if i = j.rev then 1 else 0 := by
  simp [JAntidiag, ← Fin.natAdd_eq_addNat]

@[simp]
theorem JAntidiag_addNat_castAdd (i j : Fin m) :
    JAntidiag m R (i.addNat m) (j.castAdd m) = -if i = j.rev then 1 else 0 := by
  simp [JAntidiag, ← Fin.natAdd_eq_addNat]

/-- $`Q(u_i, f_j) = \delta_{ij}`. -/
theorem JAntidiag_castAdd_rev_addNat (i j : Fin m) :
    JAntidiag m R (i.castAdd m) (j.rev.addNat m) = if i = j then 1 else 0 := by
  simp

/-- $`Q(f_i, u_j) = -\delta_{ij}`. -/
theorem JAntidiag_rev_addNat_castAdd (i j : Fin m) :
    JAntidiag m R (i.rev.addNat m) (j.castAdd m) = -if i = j then 1 else 0 := by
  simp [Fin.rev_eq_iff]

/-- *The antidiagonal form is -{name}`Matrix.J` in Mathlib's coordinates.* Reindexed by
{name}`antidiagEquiv`, which sends {forward_lean}`(Sum.inl i : Fin m ⊕ Fin m)` to $`u_i` and
{forward_lean}`(Sum.inr i : Fin m ⊕ Fin m)` to $`f_i`, the form $`Q` becomes $`-J`:
$`Q(u_i, f_i) = 1`, whereas $`J(\operatorname{inl}(i), \operatorname{inr}(i)) = -1`. -/
@[simp]
theorem JAntidiag_submatrix_antidiagEquiv :
    (JAntidiag m R).submatrix (antidiagEquiv m) (antidiagEquiv m) = -J (Fin m) R := by
  ext (i | i) (j | j) <;> simp [J, Matrix.one_apply]

/-- The antidiagonal form is -{name}`Matrix.J` reindexed back along {name}`antidiagEquiv`. -/
theorem JAntidiag_eq_submatrix :
    JAntidiag m R = (-J (Fin m) R).submatrix (antidiagEquiv m).symm (antidiagEquiv m).symm := by
  have h := congrArg (fun M ↦ M.submatrix (antidiagEquiv m).symm (antidiagEquiv m).symm)
    (JAntidiag_submatrix_antidiagEquiv (m := m) R)
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h

/-- *The antidiagonal form is the negated {name}`JFin` in the self-dual flag order.* -/
theorem JAntidiag_eq_neg_submatrix_flagOrder :
    JAntidiag m R = -(JFin m R).submatrix (flagOrder m) (flagOrder m) := by
  have h : ⇑(antidiagEquiv m).symm = finSumFinEquiv.symm ∘ flagOrder m := by
    rw [antidiagEquiv, Equiv.symm_trans, flagOrder_symm, Equiv.coe_trans]
  ext i j
  simp [JAntidiag_eq_submatrix, JFin_eq_submatrix, h]

/-- The antidiagonal form for $`m = 1`: in the basis $`(u_0, f_0)` its Gram matrix is
$`[[0, 1], [-1, 0]] = -J`. -/
theorem JAntidiag_one : JAntidiag 1 R = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JAntidiag, finSumFinEquiv, Fin.addCases, fromBlocks]

/-- The antidiagonal form for $`m = 2`, written out. -/
theorem JAntidiag_two :
    JAntidiag 2 R = !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JAntidiag, finSumFinEquiv, Fin.addCases, fromBlocks]

/-- The antidiagonal form is antisymmetric. -/
@[simp]
theorem JAntidiag_transpose : (JAntidiag m R)ᵀ = -JAntidiag m R := by
  rw [JAntidiag_eq_submatrix, transpose_submatrix, transpose_neg, J_transpose]
  ext i j
  simp

/-- The antidiagonal form is invertible. -/
theorem isUnit_JAntidiag : IsUnit (JAntidiag m R) := by
  rw [JAntidiag_eq_submatrix, isUnit_submatrix_equiv]
  exact (isUnit_J (Fin m) R).neg

variable {R} in
/-- Entrywise application of a ring morphism, or of any map preserving addition and $`1`, carries
the antidiagonal form to the antidiagonal form. -/
@[simp]
theorem JAntidiag_map {S F : Type*} [CommRing S] [FunLike F R S] [AddMonoidHomClass F R S]
    [OneHomClass F R S] (f : F) : (JAntidiag m R).map f = JAntidiag m S := by
  rw [JAntidiag_eq_submatrix, JAntidiag_eq_submatrix, ← submatrix_map,
    Matrix.map_neg _ (map_neg f), map_J]

variable {R} in
/-- The $`u_i`-coordinate of $`Q y` is the $`f_i`-coordinate of {lean}`y`. -/
@[simp]
theorem JAntidiag_mulVec_castAdd (y : Fin (m + m) → R) (i : Fin m) :
    (JAntidiag m R *ᵥ y) (i.castAdd m) = y (i.rev.addNat m) := by
  simp [mulVec, dotProduct, Fin.sum_univ_add, Fin.natAdd_eq_addNat, ← Fin.rev_eq_iff]

variable {R} in
/-- The {lean}`(i.addNat m)`-coordinate of $`Q y` is minus the {lean}`(i.rev.castAdd m)`-coordinate
of {lean}`y`. With $`u_j = \operatorname{castAdd}(m, j)` and
$`f_j = \operatorname{addNat}(\operatorname{rev}(j), m)`, the
$`f_{\operatorname{rev}(i)}`-coordinate of $`Q y` is minus the
$`u_{\operatorname{rev}(i)}`-coordinate of {lean}`y`. -/
@[simp]
theorem JAntidiag_mulVec_addNat (y : Fin (m + m) → R) (i : Fin m) :
    (JAntidiag m R *ᵥ y) (i.addNat m) = -y (i.rev.castAdd m) := by
  simp [mulVec, dotProduct, Fin.sum_univ_add, Fin.natAdd_eq_addNat, ← Fin.rev_eq_iff]

/-! ### Comparison of the symplectic groups -/

variable {R}

/-- *A matrix preserves the antidiagonal form exactly when it is symplectic in Mathlib's
coordinates*, in the column form $`g^T Q g = Q` of {name}`SymplecticGroup.mem_iff'`. -/
theorem transpose_mul_JAntidiag_mul_self_iff {g : Matrix (Fin (m + m)) (Fin (m + m)) R} :
    gᵀ * JAntidiag m R * g = JAntidiag m R ↔
      g.submatrix (antidiagEquiv m) (antidiagEquiv m) ∈ symplecticGroup (Fin m) R := by
  set e := antidiagEquiv m
  have key : (g.submatrix e e)ᵀ * -J (Fin m) R * g.submatrix e e =
      (gᵀ * JAntidiag m R * g).submatrix e e := by
    rw [← JAntidiag_submatrix_antidiagEquiv, transpose_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv]
  calc gᵀ * JAntidiag m R * g = JAntidiag m R
        ↔ (gᵀ * JAntidiag m R * g).submatrix e e = (JAntidiag m R).submatrix e e :=
          ((reindex e.symm e.symm).injective.eq_iff).symm
    _ ↔ (g.submatrix e e)ᵀ * -J (Fin m) R * g.submatrix e e = -J (Fin m) R := by
          rw [key, JAntidiag_submatrix_antidiagEquiv]
    _ ↔ _ := by rw [SymplecticGroup.mem_iff', Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- A matrix preserves the antidiagonal form in the row form $`g Q g^T = Q` exactly when it is
symplectic in Mathlib's coordinates. -/
theorem mul_JAntidiag_mul_transpose_iff {g : Matrix (Fin (m + m)) (Fin (m + m)) R} :
    g * JAntidiag m R * gᵀ = JAntidiag m R ↔
      g.submatrix (antidiagEquiv m) (antidiagEquiv m) ∈ symplecticGroup (Fin m) R := by
  rw [← SymplecticGroup.transpose_mem_iff, transpose_submatrix,
    ← transpose_mul_JAntidiag_mul_self_iff, transpose_transpose]

/-- *The {name}`Fin`-indexed symplectic group in antidiagonal coordinates.* An invertible matrix
lies in {name}`TauCeti.GLSymplecticFin` exactly when its reindexing by the self-dual flag order
preserves the antidiagonal form. -/
theorem GLSymplecticFin.mem_iff_JAntidiag {M : GL (Fin (m + m)) R} :
    M ∈ GLSymplecticFin m R ↔
      ((flagOrder m).reindexGL R M : Matrix (Fin (m + m)) (Fin (m + m)) R)ᵀ * JAntidiag m R *
          ((flagOrder m).reindexGL R M : Matrix (Fin (m + m)) (Fin (m + m)) R) =
        JAntidiag m R := by
  rw [transpose_mul_JAntidiag_mul_self_iff, Equiv.coe_reindexGL, flagOrder_symm,
    submatrix_submatrix]
  have h : (flagOrder m ∘ antidiagEquiv m) = finSumFinEquiv := funext flagOrder_antidiagEquiv
  rw [h, GLSymplecticFin.mem_iff]
  exact ⟨submatrix_mem_symplecticGroup, mul_JFin_mul_transpose_of_submatrix_mem_symplecticGroup⟩

/-! ### Diagonal matrices scaling the form -/

/-- *A diagonal matrix scales the antidiagonal form by {lean}`c`* exactly when its entries at $`u_i`
and $`f_i` multiply to {lean}`c` for every $`i`:
$`\operatorname{diag}(x) Q \operatorname{diag}(x)^T = c Q` if and only if $`x(u_i) x(f_i) = c`. The
entries {lean}`x` and the scalar {lean}`c` need not be units. For $`m = 2`,
$`\operatorname{diag}(x_1, x_2, x_3, x_4)` scales $`Q` by {lean}`c` exactly when
$`x_1x_4 = x_2x_3 = c`. -/
theorem diagonal_mul_JAntidiag_mul_transpose_eq_smul_iff {x : Fin (m + m) → R} {c : R} :
    diagonal x * JAntidiag m R * (diagonal x)ᵀ = c • JAntidiag m R ↔
      ∀ i : Fin m, x (i.castAdd m) * x (i.rev.addNat m) = c := by
  simp only [diagonal_transpose, ← Matrix.ext_iff, mul_diagonal, diagonal_mul, Matrix.smul_apply,
    smul_eq_mul]
  refine ⟨fun h i ↦ by simpa using h (i.castAdd m) (i.rev.addNat m), fun h i j ↦ ?_⟩
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp
    | right j =>
      rw [Fin.natAdd_eq_addNat, JAntidiag_castAdd_addNat]
      split_ifs with hij
      · rw [hij, ← h j.rev, Fin.rev_rev]
        ring
      · simp
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.natAdd_eq_addNat, JAntidiag_addNat_castAdd]
      split_ifs with hij
      · rw [← h j, ← hij]
        ring
      · simp
    | right j => simp [Fin.natAdd_eq_addNat]

/-! ### The basis adapted to an isotropic subspace -/

variable (r s : ℕ)

/-- For $`m = r + s`, the reordering of Mathlib's symplectic coordinates
$`u_0, \ldots, u_{m-1}, f_0, \ldots, f_{m-1}` (that is, {forward_lean}`Fin m ⊕ Fin m`) as
$`u_0, \ldots, u_{r-1}; u_r, \ldots, u_{m-1}, f_r, \ldots, f_{m-1}; f_0, \ldots, f_{r-1}`: the basis
adapted to the isotropic subspace $`\langle u_0, \ldots, u_{r-1}\rangle` and its orthogonal. -/
def isotropicBlockEquiv : Fin r ⊕ (Fin s ⊕ Fin s) ⊕ Fin r ≃ Fin (r + s) ⊕ Fin (r + s) :=
  ((Equiv.refl (Fin r)).sumCongr (Equiv.sumAssoc (Fin s) (Fin s) (Fin r))).trans <|
    (Equiv.sumAssoc (Fin r) (Fin s) (Fin s ⊕ Fin r)).symm.trans <|
      ((Equiv.refl _).sumCongr (Equiv.sumComm (Fin s) (Fin r))).trans <|
        finSumFinEquiv.sumCongr finSumFinEquiv

variable {r s}

@[simp]
theorem isotropicBlockEquiv_inl (i : Fin r) :
    isotropicBlockEquiv r s (Sum.inl i) = Sum.inl (i.castAdd s) := by
  simp [isotropicBlockEquiv]

@[simp]
theorem isotropicBlockEquiv_inr_inl_inl (j : Fin s) :
    isotropicBlockEquiv r s (Sum.inr (Sum.inl (Sum.inl j))) = Sum.inl (j.natAdd r) := by
  simp [isotropicBlockEquiv]

@[simp]
theorem isotropicBlockEquiv_inr_inl_inr (j : Fin s) :
    isotropicBlockEquiv r s (Sum.inr (Sum.inl (Sum.inr j))) = Sum.inr (j.natAdd r) := by
  simp [isotropicBlockEquiv]

@[simp]
theorem isotropicBlockEquiv_inr_inr (i : Fin r) :
    isotropicBlockEquiv r s (Sum.inr (Sum.inr i)) = Sum.inr (i.castAdd s) := by
  simp [isotropicBlockEquiv]

variable (R r s)

/-- *The Gram matrix of the basis adapted to a rank-{lean}`r` isotropic subspace*, in Mathlib's
coordinates: reindexed by {lean}`isotropicBlockEquiv r s`, the form -{name}`Matrix.J` (the form with
$`\omega(u_i, f_i) = 1`) becomes $`[[0, 0, 1], [0, J_0, 0], [-1, 0, 0]]` with
$`J_0` = {lean}`-Matrix.J (Fin s) R`. -/
theorem neg_J_submatrix_isotropicBlockEquiv :
    (-J (Fin (r + s)) R).submatrix (isotropicBlockEquiv r s) (isotropicBlockEquiv r s) =
      fromBlocks 0 (fromCols 0 1) (fromRows 0 (-1)) (fromBlocks (-J (Fin s) R) 0 0 0) := by
  ext (i | (j | j) | i) (i' | (j' | j') | i') <;>
    simp [J, Matrix.one_apply, Fin.ext_iff] <;> omega

/-- The antidiagonal form in the basis adapted to a rank-{lean}`r` isotropic subspace, as a
reindexing of {forward_lean}`Fin (m + m)`. -/
theorem JAntidiag_submatrix_isotropicBlockEquiv :
    (JAntidiag (r + s) R).submatrix (antidiagEquiv (r + s) ∘ isotropicBlockEquiv r s)
        (antidiagEquiv (r + s) ∘ isotropicBlockEquiv r s) =
      fromBlocks 0 (fromCols 0 1) (fromRows 0 (-1)) (fromBlocks (-J (Fin s) R) 0 0 0) := by
  rw [← submatrix_submatrix, JAntidiag_submatrix_antidiagEquiv,
    neg_J_submatrix_isotropicBlockEquiv]

/-- *$`C^T Q C = J_{r,s}`.* Let $`P` be the permutation matrix of
{lean}`(isotropicBlockEquiv r s).trans (antidiagEquiv (r + s))`, so that $`C = P^T` is the matrix
whose columns are the antidiagonal basis vectors
$`u_0, \ldots, u_{r-1}; u_r, \ldots, u_{m-1}, f_r, \ldots, f_{m-1}; f_0, \ldots, f_{r-1}`. Then
$`C^T Q C = P Q P^T` is the block form $`[[0, 0, 1], [0, J_0, 0], [-1, 0, 0]]` with
$`J_0 = [[0, 1], [-1, 0]]`. -/
theorem toMatrix_mul_JAntidiag_mul_transpose_isotropicBlockEquiv :
    (((isotropicBlockEquiv r s).trans (antidiagEquiv (r + s))).toPEquiv.toMatrix :
        Matrix (Fin r ⊕ (Fin s ⊕ Fin s) ⊕ Fin r) (Fin ((r + s) + (r + s))) R) *
        JAntidiag (r + s) R *
        ((isotropicBlockEquiv r s).trans (antidiagEquiv (r + s))).toPEquiv.toMatrixᵀ =
      fromBlocks 0 (fromCols 0 1) (fromRows 0 (-1)) (fromBlocks (-J (Fin s) R) 0 0 0) := by
  rw [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm, submatrix_submatrix, Function.comp_id,
    Function.id_comp]
  exact JAntidiag_submatrix_isotropicBlockEquiv R r s

end TauCeti
