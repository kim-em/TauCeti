/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Data.Matrix.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# Fractional linear maps of block matrices

A square block matrix $`g = [[A, B], [C, D]]` on $`n \oplus n` acts on square matrices on $`n` by
the fractional linear formula $`g \cdot z = (A z + B) (C z + D)^{-1}`
({forward}`Matrix.blockFractionalLinear`), with Mathlib's matrix inverse. The numerator $`A z + B`
is {forward_lean}`Matrix.blockNum g z` and the denominator, or _automorphy factor_,
$`J(g, z) = C z + D` is {forward}`Matrix.blockDenom` of $`g` and $`z`. Over a commutative ring the
numerator and denominator of a product are linear in those of the right factor, which gives the
cocycle relation
$`J(g h, z) = J(g, h \cdot z) J(h, z)` and the compatibility $`(g h) \cdot z = g \cdot (h \cdot z)`
wherever $`J(h, z)` is invertible.

Over a commutative star ring there is a second automorphy factor
$`J'(g, z) = \operatorname{conj}(C, z^T) + \operatorname{conj}(D)`
({forward}`Matrix.blockConjDenom`), the entrywise conjugate of $`J(g, z^H)`.

For the unitary group $`U(n, n)` of $`[[0, -1], [1, 0]]` these maps satisfy further identities,
recorded in {module -checked}`TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiSplit`.

## Main definitions

* {forward}`Matrix.blockNum` of $`g` and $`z`: the numerator $`A z + B`.
* {forward}`Matrix.blockDenom` of $`g` and $`z`: the automorphy factor $`C z + D`.
* {forward}`Matrix.blockFractionalLinear` of $`g` and $`z`: the fractional linear map
  $`(A z + B) (C z + D)^{-1}`.
* {forward}`Matrix.blockConjDenom` of $`g` and $`z`: the conjugate automorphy factor
  $`\operatorname{conj}(C, z^T) + \operatorname{conj}(D)`.

## Main results

* {forward}`Matrix.blockDenom_mul_of_isUnit` and
  {forward}`Matrix.blockFractionalLinear_mul_of_isUnit`: the cocycle relation and compatibility with
  products, whenever $`J(h, z)` is invertible.
* {forward}`Matrix.blockConjDenom_eq_map_star_blockDenom`: $`J'(g, z)` is the entrywise conjugate of
  $`J(g, z^H)`.

## References

* G. Shimura, _Arithmeticity in the theory of automorphic forms_, Mathematical Surveys and
  Monographs 82, American Mathematical Society (2000), for the factors $`\mu(g, z) = C z + D` and
  $`\lambda(g, z) = \operatorname{conj}(C) z^T + \operatorname{conj}(D)` of the unitary group of
  $`[[0, -1], [1, 0]]`.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n]

section Semiring

variable [Semiring R]

/-- The *numerator* $`A z + B` of the fractional linear map of a block matrix
$`g = [[A, B], [C, D]]` at a square matrix {lean}`z`. -/
def blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) : Matrix n n R :=
  g.toBlocks₁₁ * z + g.toBlocks₁₂

/-- The *automorphy factor* $`J(g, z) = C z + D` of a block matrix $`g = [[A, B], [C, D]]` at a
square matrix {lean}`z`: the denominator of its fractional linear map. -/
def blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) : Matrix n n R :=
  g.toBlocks₂₁ * z + g.toBlocks₂₂

theorem blockNum_def (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockNum g z = g.toBlocks₁₁ * z + g.toBlocks₁₂ :=
  (rfl)

theorem blockDenom_def (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockDenom g z = g.toBlocks₂₁ * z + g.toBlocks₂₂ :=
  (rfl)

@[simp]
theorem blockNum_fromBlocks (A B C D z : Matrix n n R) :
    blockNum (fromBlocks A B C D) z = A * z + B := by
  simp [blockNum_def]

@[simp]
theorem blockDenom_fromBlocks (A B C D z : Matrix n n R) :
    blockDenom (fromBlocks A B C D) z = C * z + D := by
  simp [blockDenom_def]

/-- The numerator of a product is linear in the numerator and the denominator of the right
factor: $`A_{g h} z + B_{g h} = A_g (A_h z + B_h) + B_g (C_h z + D_h)`. -/
theorem blockNum_mul (g h : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockNum (g * h) z = g.toBlocks₁₁ * blockNum h z + g.toBlocks₁₂ * blockDenom h z := by
  simp only [blockNum_def, blockDenom_def, toBlocks₁₁_mul, toBlocks₁₂_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- The automorphy factor of a product is linear in the numerator and the denominator of the
right factor: $`C_{g h} z + D_{g h} = C_g (A_h z + B_h) + D_g (C_h z + D_h)`. -/
theorem blockDenom_mul (g h : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockDenom (g * h) z = g.toBlocks₂₁ * blockNum h z + g.toBlocks₂₂ * blockDenom h z := by
  simp only [blockNum_def, blockDenom_def, toBlocks₂₁_mul, toBlocks₂₂_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]
  abel

variable [DecidableEq n]

@[simp]
theorem blockNum_one (z : Matrix n n R) : blockNum 1 z = z := by
  simp [← fromBlocks_one]

@[simp]
theorem blockDenom_one (z : Matrix n n R) : blockDenom 1 z = 1 := by
  simp [← fromBlocks_one]

end Semiring

/-- An upper block triangular matrix $`[[A, B], [0, D]]`, such as an element of a Siegel
parabolic subgroup, has constant automorphy factor $`D`. -/
theorem blockDenom_of_toBlocks₂₁_eq_zero [Semiring R] {g : Matrix (n ⊕ n) (n ⊕ n) R}
    (hg : g.toBlocks₂₁ = 0) (z : Matrix n n R) : blockDenom g z = g.toBlocks₂₂ := by
  simp [blockDenom_def, hg]

section CommRing

variable [CommRing R] [DecidableEq n]

/-- The *fractional linear map* $`g \cdot z = (A z + B) (C z + D)^{-1}` of a block matrix
$`g = [[A, B], [C, D]]`, with Mathlib's matrix inverse (which is $`0` when $`C z + D` is singular).
-/
noncomputable def blockFractionalLinear (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    Matrix n n R :=
  blockNum g z * (blockDenom g z)⁻¹

theorem blockFractionalLinear_def (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockFractionalLinear g z = blockNum g z * (blockDenom g z)⁻¹ :=
  (rfl)

@[simp]
theorem blockFractionalLinear_one (z : Matrix n n R) : blockFractionalLinear 1 z = z := by
  rw [blockFractionalLinear_def, blockNum_one, blockDenom_one, inv_one, Matrix.mul_one]

variable {g h : Matrix (n ⊕ n) (n ⊕ n) R} {z : Matrix n n R}

/-- The numerator of {lean}`h` at {lean}`z` is the value of the fractional linear map times its
denominator, whenever the denominator is invertible. -/
theorem blockFractionalLinear_mul_blockDenom (hh : IsUnit (blockDenom h z).det) :
    blockFractionalLinear h z * blockDenom h z = blockNum h z := by
  rw [blockFractionalLinear_def, nonsing_inv_mul_cancel_right _ _ hh]

/-- *The cocycle relation for the numerator*,
$`A_{g h} z + B_{g h} = (A_g (h \cdot z) + B_g) J(h, z)`, whenever $`J(h, z)` is invertible. -/
theorem blockNum_mul_of_isUnit (hh : IsUnit (blockDenom h z).det) :
    blockNum (g * h) z = blockNum g (blockFractionalLinear h z) * blockDenom h z := by
  rw [blockNum_mul, blockNum_def g, Matrix.add_mul, Matrix.mul_assoc,
    blockFractionalLinear_mul_blockDenom hh]

/-- *The cocycle relation* $`J(g h, z) = J(g, h \cdot z) J(h, z)` for the automorphy factor,
whenever $`J(h, z)` is invertible. -/
theorem blockDenom_mul_of_isUnit (hh : IsUnit (blockDenom h z).det) :
    blockDenom (g * h) z = blockDenom g (blockFractionalLinear h z) * blockDenom h z := by
  rw [blockDenom_mul, blockDenom_def g, Matrix.add_mul, Matrix.mul_assoc,
    blockFractionalLinear_mul_blockDenom hh]

/-- *Compatibility with products*, $`(g h) \cdot z = g \cdot (h \cdot z)`, whenever $`J(h, z)` is
invertible. -/
theorem blockFractionalLinear_mul_of_isUnit (hh : IsUnit (blockDenom h z).det) :
    blockFractionalLinear (g * h) z = blockFractionalLinear g (blockFractionalLinear h z) := by
  rw [blockFractionalLinear_def (g * h), blockNum_mul_of_isUnit hh, blockDenom_mul_of_isUnit hh,
    Matrix.mul_inv_rev, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hh,
    blockFractionalLinear_def g]

end CommRing

section StarRing

variable [CommRing R] [StarRing R]

/-- The *conjugate automorphy factor*
$`J'(g, z) = \operatorname{conj}(C, z^T) + \operatorname{conj}(D)` of a block matrix
$`g = [[A, B], [C, D]]` at a square matrix {lean}`z`, where $`\operatorname{conj}` is the entrywise
involution. It is the entrywise conjugate of $`J(g, z^H)`
({forward}`Matrix.blockConjDenom_eq_map_star_blockDenom`).
-/
def blockConjDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) : Matrix n n R :=
  g.toBlocks₂₁.map star * zᵀ + g.toBlocks₂₂.map star

theorem blockConjDenom_def (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockConjDenom g z = g.toBlocks₂₁.map star * zᵀ + g.toBlocks₂₂.map star :=
  (rfl)

/-- The conjugate automorphy factor $`J'(g, z)` is the entrywise conjugate of $`J(g, z^H)`. -/
theorem blockConjDenom_eq_map_star_blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockConjDenom g z = (blockDenom g zᴴ).map star := by
  rw [blockConjDenom_def, blockDenom_def]
  ext i j
  simp [Matrix.mul_apply, star_sum, mul_comm]

/-- The entrywise conjugate of $`J'(g, z)` is $`J(g, z^H)`. -/
theorem map_star_blockConjDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    (blockConjDenom g z).map star = blockDenom g zᴴ := by
  rw [blockConjDenom_eq_map_star_blockDenom, Matrix.map_map]
  simp [Function.comp_def]

/-- The determinant of $`J'(g, z)` is the conjugate of the determinant of $`J(g, z^H)`. -/
theorem det_blockConjDenom [DecidableEq n] (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    (blockConjDenom g z).det = star (blockDenom g zᴴ).det := by
  rw [blockConjDenom_eq_map_star_blockDenom, ← conjTranspose_transpose, det_transpose,
    det_conjTranspose]

@[simp]
theorem blockConjDenom_fromBlocks (A B C D z : Matrix n n R) :
    blockConjDenom (fromBlocks A B C D) z = C.map star * zᵀ + D.map star := by
  simp [blockConjDenom_def]

/-- An upper block triangular matrix $`[[A, B], [0, D]]` has constant conjugate automorphy factor
$`\operatorname{conj}(D)`. -/
theorem blockConjDenom_of_toBlocks₂₁_eq_zero {g : Matrix (n ⊕ n) (n ⊕ n) R}
    (hg : g.toBlocks₂₁ = 0) (z : Matrix n n R) : blockConjDenom g z = g.toBlocks₂₂.map star := by
  simp [blockConjDenom_def, hg]

@[simp]
theorem blockConjDenom_one [DecidableEq n] (z : Matrix n n R) : blockConjDenom 1 z = 1 := by
  simp [← fromBlocks_one]

end StarRing

end Matrix
