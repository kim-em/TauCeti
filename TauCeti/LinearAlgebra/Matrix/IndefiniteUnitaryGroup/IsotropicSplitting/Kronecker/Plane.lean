/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Kronecker.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Kronecker.Target
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotropic splittings of spaces of maps over a hyperbolic plane

Let $`D = (k, l, \iota)` split a hermitian Gram matrix $`A` on $`n` over $`A_0` on $`n_0` along
$`p`, and $`D' = (k', l', \iota')` split $`B` on $`m` over $`B_0` on $`m_0` along $`q`. The maps
from $`A` to $`B` are the $`m \times n` matrices, with the Gram matrix $`B \otimes (A^{-1})^T`
({name}`TauCeti.IsotropicSplitting.kroneckerSource`,
{name}`TauCeti.IsotropicSplitting.kroneckerTarget`). The maps $`k' \xi \operatorname{kCoord}` and
$`l' \xi \operatorname{lCoord}`, for $`q \times p` matrices $`\xi`, span $`q \times p` hyperbolic
planes, whose orthogonal complement in the span of the remaining frame vectors is the space of maps
from $`A_0` to $`B_0`.

* {forward}`TauCeti.IsotropicSplitting.kroneckerPlane`: the splitting of $`B \otimes (A^{-1})^T`
  over the orthogonal sum
  $`\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \oplus (B_0 \otimes (A_0^{-1})^T)` of these planes
  and the maps from $`A_0` to $`B_0`, with core embedding
  $`(k' \otimes \operatorname{kCoord}^T, l' \otimes \operatorname{lCoord}^T, \iota' \otimes \iota\operatorname{Coord}^T)`.

## Main results

* {forward}`TauCeti.IsotropicSplitting.kroneckerPlane_ι_mul_removePlanes_l`,
  {forward}`TauCeti.IsotropicSplitting.kroneckerPlane_ι_mul_removePlanes_k`,
  {forward}`TauCeti.IsotropicSplitting.kroneckerPlane_ι_mul_removePlanes_ι`: followed by the
  splitting that removes the planes, the frames are $`k' \otimes \operatorname{kCoord}^T` and
  $`l' \otimes \operatorname{lCoord}^T` and the core embedding is
  $`\iota' \otimes \iota\operatorname{Coord}^T`.
* In {name}`TauCeti.IsotropicSplitting`,
  {forward (full := TauCeti.IsotropicSplitting.kroneckerSource_comp_kroneckerTarget_k_gram_kroneckerPlane_comp_removePlanes_k_eq_zero)}`kroneckerSource_comp_kroneckerTarget_k_gram_kroneckerPlane_comp_removePlanes_k_eq_zero`,
  {forward (full := TauCeti.IsotropicSplitting.kroneckerTarget_comp_kroneckerSource_k_gram_kroneckerPlane_comp_swap_removePlanes_k_eq_zero)}`kroneckerTarget_comp_kroneckerSource_k_gram_kroneckerPlane_comp_swap_removePlanes_k_eq_zero`:
  with the planes removed with $`k` the second copy, the frame $`k` is orthogonal to the frame $`k`
  of the splitting by $`D` followed by $`D'`; with $`k` the first copy, to the frame $`k` of the
  splitting by $`D'` followed by $`D`. The core embeddings of all four composites are
  $`\iota' \otimes \iota\operatorname{Coord}^T`.

## References

Ported from the source's plane splitting definition and the frame computations of the source's lemma
expressing a line term as a composite with the zero term in
[src/Lib/SiegelWeil/Tower/LineTerms.lean][LineTerms] of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean), where they are stated for one line in each space
($`p = q = \operatorname{Unit}`) and hermitian spaces with adelic frames over a CM field. Here they
are stated for frames of any rank and Gram matrices over a commutative ring with involution.

[LineTerms]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/SiegelWeil/Tower/LineTerms.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

noncomputable section

open Matrix LieAlgebra.Orthogonal
open scoped Kronecker

namespace TauCeti

namespace IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ m m₀ p q : Type*} [Fintype n] [Fintype n₀] [Fintype m] [Fintype m₀] [Fintype p]
  [Fintype q] [DecidableEq n] [DecidableEq n₀] [DecidableEq m₀] [DecidableEq p]
  [DecidableEq q] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} {B : Matrix m m R}
  {B₀ : Matrix m₀ m₀ R} (D : IsotropicSplitting A A₀ p) (D' : IsotropicSplitting B B₀ q)

/-- The *splitting of the maps from {lean}`A` to {lean}`B` over the plane* of a splitting {lean}`D`
of {lean}`A` along {lean}`p` and a splitting {lean}`D'` of {lean}`B` along {lean}`q`: the splitting
of $`B \otimes (A^{-1})^T` over the orthogonal sum
$`\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \oplus (B_0 \otimes (A_0^{-1})^T)` of the
$`q \times p` hyperbolic planes spanned by the maps $`k' \xi \operatorname{kCoord}` and
$`l' \xi \operatorname{lCoord}` and of the maps from {lean}`A₀` to {lean}`B₀`, along
$`(q \times n_0 \oplus q \times p) \oplus m_0 \times p`. Its frame {name}`k` consists of the maps
$`k' \xi \iota^H A`, $`k' \xi \operatorname{lCoord}` and
$`\iota' B_0^{-1} \eta \operatorname{lCoord}`, its frame {name}`l` of the maps
$`l' \xi \iota\operatorname{Coord}`, $`l' \xi \operatorname{kCoord}` and
$`\iota' \eta \operatorname{kCoord}`, and its core embedding is
$`(k' \otimes \operatorname{kCoord}^T, l' \otimes \operatorname{lCoord}^T, \iota' \otimes \iota\operatorname{Coord}^T)`.
-/
def kroneckerPlane :
    IsotropicSplitting (B ⊗ₖ A⁻¹ᵀ) (fromBlocks (JD (q × p) R) 0 0 (B₀ ⊗ₖ A₀⁻¹ᵀ))
      ((q × n₀ ⊕ q × p) ⊕ m₀ × p) where
  k := fromCols (fromCols (D'.k ⊗ₖ (D.ιᴴ * A)ᵀ) (D'.k ⊗ₖ D.lCoordᵀ)) ((D'.ι * B₀⁻¹) ⊗ₖ D.lCoordᵀ)
  l := fromCols (fromCols (D'.l ⊗ₖ D.ιCoordᵀ) (D'.l ⊗ₖ D.kCoordᵀ)) (D'.ι ⊗ₖ D.kCoordᵀ)
  ι := fromCols (fromCols (D'.k ⊗ₖ D.kCoordᵀ) (D'.l ⊗ₖ D.lCoordᵀ)) (D'.ι ⊗ₖ D.ιCoordᵀ)
  isHermitian := D'.isHermitian.kronecker D.isHermitian.inv.transpose
  isUnit_core := by
    rw [isUnit_fromBlocks_zero₂₁]
    exact ⟨isUnit_JD, Matrix.IsUnit.kronecker D'.isUnit_core
      ((isUnit_transpose _).mpr (isUnit_nonsing_inv_iff.mpr D.isUnit_core))⟩
  gram_kk := by
    simp only [lCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, mul_fromCols,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, D'.isHermitian_core.eq,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp D'.isUnit_core)]
  gram_ll := by
    simp only [kCoord_def, ιCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, mul_fromCols,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, D.isHermitian_core.eq,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp D.isUnit_core)]
  gram_lk := by
    simp only [kCoord_def, lCoord_def, ιCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, mul_fromCols,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    ext ((_ | _) | _) ((_ | _) | _) <;>
      simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, D.isHermitian_core.eq,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp D.isUnit_core),
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp D'.isUnit_core), Matrix.one_apply]
  gram_ιι := by
    simp only [kCoord_def, lCoord_def, ιCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, mul_fromCols,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    ext ((_ | _) | _) ((_ | _) | _) <;>
      simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, D.isHermitian_core.eq,
        nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp D.isUnit_core), JD]
  gram_ιk := by
    simp only [kCoord_def, lCoord_def, ιCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, mul_fromCols,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, D.isHermitian_core.eq,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp D.isUnit_core),
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp D'.isUnit_core)]
  gram_ιl := by
    simp only [kCoord_def, lCoord_def, ιCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, mul_fromCols,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, D.isHermitian_core.eq,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp D.isUnit_core)]
  card_eq := by
    simp only [Fintype.card_prod, Fintype.card_sum, D.card_eq, D'.card_eq]
    ring

section KroneckerPlane

/-- The frame {name}`k` of the splitting over the plane. -/
@[simp]
theorem kroneckerPlane_k : (D.kroneckerPlane D').k =
    fromCols (fromCols (D'.k ⊗ₖ (D.ιᴴ * A)ᵀ) (D'.k ⊗ₖ D.lCoordᵀ)) ((D'.ι * B₀⁻¹) ⊗ₖ D.lCoordᵀ) :=
  (rfl)

/-- The frame {name}`l` of the splitting over the plane. -/
@[simp]
theorem kroneckerPlane_l : (D.kroneckerPlane D').l =
    fromCols (fromCols (D'.l ⊗ₖ D.ιCoordᵀ) (D'.l ⊗ₖ D.kCoordᵀ)) (D'.ι ⊗ₖ D.kCoordᵀ) :=
  (rfl)

/-- The core embedding of the splitting over the plane. -/
@[simp]
theorem kroneckerPlane_ι : (D.kroneckerPlane D').ι =
    fromCols (fromCols (D'.k ⊗ₖ D.kCoordᵀ) (D'.l ⊗ₖ D.lCoordᵀ)) (D'.ι ⊗ₖ D.ιCoordᵀ) :=
  (rfl)

/-- Followed by the splitting that removes the planes, the frame {name}`l` is
$`k' \otimes \operatorname{kCoord}^T`. -/
theorem kroneckerPlane_ι_mul_removePlanes_l :
    (D.kroneckerPlane D').ι * (removePlanes (q × p)
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isHermitian_core
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isUnit_core).l = D'.k ⊗ₖ D.kCoordᵀ := by
  simp [fromCols_mul_fromRows]

/-- Followed by the splitting that removes the planes, the frame {name}`k` is
$`l' \otimes \operatorname{lCoord}^T`. -/
theorem kroneckerPlane_ι_mul_removePlanes_k :
    (D.kroneckerPlane D').ι * (removePlanes (q × p)
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isHermitian_core
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isUnit_core).k = D'.l ⊗ₖ D.lCoordᵀ := by
  simp [fromCols_mul_fromRows]

/-- Followed by the splitting that removes the planes, the core embedding is
$`\iota' \otimes \iota\operatorname{Coord}^T`. -/
theorem kroneckerPlane_ι_mul_removePlanes_ι :
    (D.kroneckerPlane D').ι * (removePlanes (q × p)
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isHermitian_core
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isUnit_core).ι = D'.ι ⊗ₖ D.ιCoordᵀ := by
  simp [fromCols_mul_fromRows]

variable [DecidableEq m]

/-- The splitting of the maps out of {lean}`A` by {lean}`D` followed by the splitting of their
targets by {lean}`D'` has core embedding $`\iota' \otimes \iota\operatorname{Coord}^T`. -/
theorem kroneckerSource_comp_kroneckerTarget_ι :
    ((D.kroneckerSource D'.isHermitian D'.isUnit).comp
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core)).ι = D'.ι ⊗ₖ D.ιCoordᵀ := by
  simp [← mul_kronecker_mul]

omit [DecidableEq m] in
/-- The splitting of the maps into {lean}`B` by {lean}`D'` followed by the splitting of their
sources by {lean}`D` has core embedding $`\iota' \otimes \iota\operatorname{Coord}^T`. -/
theorem kroneckerTarget_comp_kroneckerSource_ι :
    ((D'.kroneckerTarget D.isHermitian D.isUnit).comp
      (D.kroneckerSource D'.isHermitian_core D'.isUnit_core)).ι = D'.ι ⊗ₖ D.ιCoordᵀ := by
  simp [← mul_kronecker_mul]

/-- The frame {name}`k` of the splitting over the plane followed by the splitting that removes the
planes is orthogonal to the frame {name}`k` of the splitting by {lean}`D` followed by {lean}`D'`. -/
theorem kroneckerSource_comp_kroneckerTarget_k_gram_kroneckerPlane_comp_removePlanes_k_eq_zero :
    ((D.kroneckerSource D'.isHermitian D'.isUnit).comp
        (D'.kroneckerTarget D.isHermitian_core D.isUnit_core)).kᴴ * (B ⊗ₖ A⁻¹ᵀ) *
      ((D.kroneckerPlane D').comp (removePlanes (q × p)
        (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isHermitian_core
        (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isUnit_core)).k = 0 := by
  have h₁ : D.ιCoordᵀ * A₀ᵀ = (D.ιᴴ * A)ᵀ := by
    rw [← transpose_mul, D.conjTranspose_ι_mul]
  simp only [comp_k, kroneckerSource_k, kroneckerSource_ι, kroneckerTarget_k, kroneckerPlane_k,
    kroneckerPlane_ι, removePlanes_k, fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    add_zero, zero_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h₁]
  simp only [lCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
    mul_fromCols, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
  simp [Matrix.mul_assoc, D'.isHermitian.eq, conjTranspose_nonsing_inv,
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp D'.isUnit)]

omit [DecidableEq m] in
/-- The frame {name}`k` of the splitting over the plane followed by the splitting that removes the
planes with its frames exchanged is orthogonal to the frame {name}`k` of the splitting by {lean}`D'`
followed by {lean}`D`. -/
theorem
    kroneckerTarget_comp_kroneckerSource_k_gram_kroneckerPlane_comp_swap_removePlanes_k_eq_zero :
    ((D'.kroneckerTarget D.isHermitian D.isUnit).comp
        (D.kroneckerSource D'.isHermitian_core D'.isUnit_core)).kᴴ * (B ⊗ₖ A⁻¹ᵀ) *
      ((D.kroneckerPlane D').comp (removePlanes (q × p)
        (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isHermitian_core
        (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isUnit_core).swap).k = 0 := by
  have h₁ : (D'.ι ⊗ₖ (1 : Matrix n n R)) * (B₀⁻¹ ⊗ₖ D.lCoordᵀ) = (D'.ι * B₀⁻¹) ⊗ₖ D.lCoordᵀ := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have h₂ : Aᵀ = ((1 : Matrix n n R) * A)ᵀ := by rw [Matrix.one_mul]
  simp only [comp_k, kroneckerSource_k, kroneckerTarget_k, kroneckerTarget_ι, kroneckerPlane_k,
    kroneckerPlane_ι, removePlanes_l, swap_k, fromCols_mul_fromRows, Matrix.mul_zero,
    Matrix.mul_one, add_zero, h₁]
  -- Pad `Aᵀ` to `(1 * A)ᵀ`, the shape `(U * A)ᵀ` of the Kronecker factors in
  -- `conjTranspose_kronecker_mul_kronecker_mul_kronecker`.
  rw [h₂]
  simp only [lCoord_def, kCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
    mul_fromCols, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
  simp [Matrix.mul_assoc, D'.isHermitian_core.eq, conjTranspose_nonsing_inv]

end KroneckerPlane

end IsotropicSplitting

end TauCeti
