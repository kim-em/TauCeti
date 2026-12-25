/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gram determinant of two frames

Let $`A` be the Gram matrix of a Hermitian form
$`\langle z, w\rangle = \operatorname{star}(z) \cdot (A w)` on $`\iota \to R`. A *frame of norm
$`-T`* is a family $`F = (F_0, \ldots, F_n)` of $`n + 1` vectors, the columns of a matrix
$`F \in \operatorname{Matrix}(\iota, \operatorname{Fin}(n + 1), R)`, whose Gram matrix
$`F^{\mathsf{H}} A F` has the single entry $`-T` at the corner $`(n, n)`: the first $`n` vectors
span a totally isotropic subspace orthogonal to the last one, which has norm $`-T`. For two frames
$`F` and $`F'` of norms $`-T` and $`-T'`, let $`Z = F^{\mathsf{H}} A F'` be the matrix of the
products $`\langle F_a, F'_b\rangle`, let $`D` be its leading principal minor of order $`n` and put

$`\operatorname{Gr} = |\det Z|^2 - T T' |D|^2`.

Then the Gram determinant of the $`2n + 2` vectors $`F \cup F'` is $`(-1)^{n + 1} \operatorname{Gr}`
({forward}`Matrix.det_conjTranspose_fromCols_mul_mul_fromCols_of_frame`). Typically $`F' = x F''`
for an isometry $`x` of the form and a second frame $`F''`, so that $`Z` is the matrix of the
products $`\langle F_a, x F''_b\rangle`
({forward}`Matrix.det_conjTranspose_fromCols_mul_mul_fromCols_mul_of_frame`).

The Gram matrix of $`F \cup F'` is the block matrix
$`\begin{pmatrix} S & Z \\ Z^{\mathsf{H}} & S' \end{pmatrix}`, whose diagonal blocks $`S` and $`S'`
each have one nonzero entry. Exchanging the two block columns gives
$`\begin{pmatrix} Z & S \\ S' & Z^{\mathsf{H}} \end{pmatrix}`, and expanding its determinant along
the two rows that meet the entries of $`S` and $`S'` gives
$`\det Z \det W - c c' \operatorname{adj}(Z)_{nn} \operatorname{adj}(W)_{nn}` for a block matrix
with diagonal blocks $`Z`, $`W` and off-diagonal blocks with the single entries $`c`, $`c'`
({name}`Matrix.det_fromBlocks_single₁₂_single₂₁` and
{name}`Matrix.det_fromBlocks_single₁₁_single₂₂`, in
{module}`TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks`). The corner entries of the adjugates
are the leading principal minors of order $`n`.

The leading principal minors of $`Z` are unchanged when $`F` and $`F'` are replaced by $`F \cdot U`
and $`F' \cdot U'` for upper unitriangular $`U` and $`U'`, that is when each frame vector is changed
by a combination of the earlier ones ({forward}`Matrix.det_submatrix_castLE_conjTranspose_mul_mul`,
from {name}`Matrix.det_submatrix_castLE_mul_mul`). If $`s^{-1}` for an isometry $`s`, and a matrix
$`y`, move the two frames in this way, the leading principal minors of the matrix of the products
$`\langle F_a, s x y F'_b\rangle` are those of the products $`\langle F_a, x F'_b\rangle`
({forward}`Matrix.det_submatrix_castLE_frame_mul_mul`); in particular so is $`\operatorname{Gr}`.
The case of interest is $`y = s'^{-1}` for a second invertible $`s'`.

## Main results

* {forward}`Matrix.det_conjTranspose_fromCols_mul_mul_fromCols_of_frame`: the Gram determinant of
  two frames.
* {forward}`Matrix.det_submatrix_castLE_frame_mul_mul`: invariance of the leading principal minors
  of the products of two frames under an isometry and a matrix moving the frames by unitriangular
  matrices.

## Provenance and references

The Gram determinant identity in the case $`T = T'` is adapted from the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
src/New/Spanning/Bessel/Basic.lean, declaration for the Gram determinant of a frame pair; its block
determinant lemmas for single-entry blocks and for a row that is a sum are adapted in
{module}`TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks` and
{module}`TauCeti.LinearAlgebra.Matrix.Determinant.Basic`. The invariance of the leading minors
follows the source's invariance lemma for the leading minors of frame Gram matrices in
src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean. Here the two frames may have different norms, and
the invariance is derived from the leading block minors of block $`LDU` products.

These are the algebraic parts of the big cell of $`U(p, q)` relative to a Bessel subgroup, used in
the analysis of Bessel models of discrete series, compare
* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), Section 12, for the Bessel subgroups.
-/

public section

open Fin

namespace Matrix

/-! ### The Gram determinant of two frames -/

section Frame

variable {ι R : Type*} [Fintype ι] [CommRing R] [StarRing R] {n : ℕ} {A : Matrix ι ι R}
  {F F' : Matrix ι (Fin (n + 1)) R} {T T' : R}

/-- *The Gram determinant of two frames.* Let {lean}`A` be Hermitian, and let {lean}`F` and
{lean}`F'` be frames of norms $`-T` and $`-T'`: the Gram matrices {lean}`Fᴴ * A * F` and
{lean}`F'ᴴ * A * F'` have the single entries $`-T` and $`-T'` at the last corner. With
$`Z = F^{\mathsf{H}} A F'` the matrix of the products $`\langle F_a, F'_b\rangle` and $`D` its
leading principal minor of order {lean}`n`, the Gram determinant of the $`2n + 2` vectors
$`F \cup F'` is $`(-1)^{n + 1} (|\det Z|^2 - T T' |D|^2)`, where $`|x|^2` is
$`x \cdot \operatorname{star}(x)`. -/
theorem det_conjTranspose_fromCols_mul_mul_fromCols_of_frame (hA : A.IsHermitian)
    (hF : Fᴴ * A * F = single (last n) (last n) (-T))
    (hF' : F'ᴴ * A * F' = single (last n) (last n) (-T')) :
    ((fromCols F F')ᴴ * A * fromCols F F').det =
      (-1) ^ (n + 1) * ((Fᴴ * A * F').det * star (Fᴴ * A * F').det - T * T' *
        (((Fᴴ * A * F').submatrix castSucc castSucc).det *
          star ((Fᴴ * A * F').submatrix castSucc castSucc).det)) := by
  rw [hA.conjTranspose_fromCols_mul_mul_fromCols F F', hF, hF',
    det_fromBlocks_single₁₁_single₂₂, det_conjTranspose, ← conjTranspose_submatrix,
    det_conjTranspose, neg_mul_neg]

/-- *The Gram determinant of a frame and the image of a frame.* For an isometry {lean}`x` of the
Hermitian form {lean}`A`, that is {lean}`star x * A * x = A` as for the elements of
$`\operatorname{unitaryGroupOf}(A)`, and frames {lean}`F`, {lean}`F'` of norms $`-T`, $`-T'`, the
Gram determinant of the $`2n + 2` vectors $`F \cup x F'` is
$`(-1)^{n + 1} (|\det Z|^2 - T T' |D|^2)`, where $`Z` is the matrix of the products
$`\langle F_a, x F'_b\rangle` and $`D` its leading principal minor of order {lean}`n`. -/
theorem det_conjTranspose_fromCols_mul_mul_fromCols_mul_of_frame (hA : A.IsHermitian)
    {x : Matrix ι ι R} (hx : star x * A * x = A) (hF : Fᴴ * A * F = single (last n) (last n) (-T))
    (hF' : F'ᴴ * A * F' = single (last n) (last n) (-T')) :
    ((fromCols F (x * F'))ᴴ * A * fromCols F (x * F')).det =
      (-1) ^ (n + 1) * ((Fᴴ * A * (x * F')).det * star (Fᴴ * A * (x * F')).det - T * T' *
        (((Fᴴ * A * (x * F')).submatrix castSucc castSucc).det *
          star ((Fᴴ * A * (x * F')).submatrix castSucc castSucc).det)) :=
  det_conjTranspose_fromCols_mul_mul_fromCols_of_frame hA hF
    (by rw [conjTranspose_mul_mul_mul_of_star_mul_mul_eq hx, hF'])

end Frame

/-! ### Invariance of the leading principal minors -/

section Invariance

variable {R : Type*} [CommRing R] {n l : ℕ}

variable [StarRing R]

/-- *Leading principal minors of the products of two frames.* Replacing the frames {lean}`F` and
{lean}`F'` by $`F \cdot U` and $`F' \cdot U'` for upper unitriangular {lean}`U` and {lean}`U'`, that
is changing each frame vector by a combination of the earlier ones, does not change the leading
principal minors of the matrix {lean}`Fᴴ * A * F'` of the products $`\langle F_a, F'_b\rangle`. -/
theorem det_submatrix_castLE_conjTranspose_mul_mul {ι : Type*} [Fintype ι] (A : Matrix ι ι R)
    (F F' : Matrix ι (Fin n) R) {U U' : Matrix (Fin n) (Fin n) R} (hU : U.BlockUnitriangular id)
    (hU' : U'.BlockUnitriangular id) (h : l ≤ n) :
    (((F * U)ᴴ * A * (F' * U')).submatrix (castLE h) (castLE h)).det =
      ((Fᴴ * A * F').submatrix (castLE h) (castLE h)).det := by
  rw [show (F * U)ᴴ * A * (F' * U') = Uᴴ * (Fᴴ * A * F') * U' by
    simp only [conjTranspose_mul, Matrix.mul_assoc],
    det_submatrix_castLE_mul_mul hU.conjTranspose hU' h]

/-- *Invariance of the leading principal minors of two frames.* Let {lean}`s` be an isometry of the
form {lean}`A` and {lean}`y` any matrix, and suppose that $`s^{-1}` and {lean}`y` move the frames
{lean}`F` and {lean}`F'` by upper unitriangular matrices: $`s^{-1} F = F U` and
{lean}`y * F' = F' * U'`. Then for every {lean}`x` the leading principal minors of the matrix of the
products $`\langle F_a, s x y F'_b\rangle` are those of the products $`\langle F_a, x F'_b\rangle`.
The typical case is $`y = s'^{-1}` for an invertible $`s'`. -/
theorem det_submatrix_castLE_frame_mul_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι R} {s : GL ι R} (hs : s ∈ unitaryGroupOf A) {y : Matrix ι ι R}
    {F F' : Matrix ι (Fin n) R}
    {U U' : Matrix (Fin n) (Fin n) R} (hU : U.BlockUnitriangular id)
    (hU' : U'.BlockUnitriangular id) (hsF : (↑s⁻¹ : Matrix ι ι R) * F = F * U)
    (hy : y * F' = F' * U') (x : Matrix ι ι R) (h : l ≤ n) :
    ((Fᴴ * A * ((s : Matrix ι ι R) * x * y * F')).submatrix (castLE h) (castLE h)).det =
      ((Fᴴ * A * (x * F')).submatrix (castLE h) (castLE h)).det := by
  -- `A s = (s⁻¹)ᴴ A`, since `s⁻¹` preserves `A`.
  have h_form : A * s = (↑s⁻¹ : Matrix ι ι R)ᴴ * A := by
    rw [← star_eq_conjTranspose, ← mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf (inv_mem hs),
      inv_inv]
  have h_eq : Fᴴ * A * ((s : Matrix ι ι R) * x * y * F') = (F * U)ᴴ * (A * x) * (F' * U') := by
    calc _ = Fᴴ * (A * (s : Matrix ι ι R)) * x * (y * F') := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [h_form, hy, ← hsF, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
  rw [h_eq, det_submatrix_castLE_conjTranspose_mul_mul _ _ _ hU hU' h]
  simp only [Matrix.mul_assoc]

end Invariance

end Matrix
