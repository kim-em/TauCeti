/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import Mathlib.LinearAlgebra.Matrix.Invertible
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
import TauCeti.LinearAlgebra.Matrix.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotropic splittings of spaces of maps

Let $`D = (k, l, \iota)` be an isotropic splitting of a hermitian Gram matrix $`A` on $`n` over a
core $`A_0` on $`n_0` along $`p` ({name}`TauCeti.IsotropicSplitting`), and let $`B` be an invertible
hermitian Gram matrix on $`n'`. The maps from $`A` to $`B` are the $`n' \times n` matrices, with the
Gram matrix $`B \otimes (A^{-1})^T`, the entry $`(i, j)` of a matrix sitting at the index $`(i, j)`.
The splitting $`D` induces a splitting of them.

* {forward}`TauCeti.IsotropicSplitting.kroneckerSource`: the splitting of $`B \otimes (A^{-1})^T`
  over $`B \otimes (A_0^{-1})^T` along $`n' \times p`, with frames
  $`B^{-1} \otimes \operatorname{lCoord}^T`, $`1 \otimes \operatorname{kCoord}^T` and core embedding
  $`1 \otimes \iota\operatorname{Coord}^T`. As maps, the frame $`k` consists of the maps
  $`Z \mapsto B^{-1} Z \operatorname{lCoord}`, which kill the orthogonal complement of the span of
  $`k`, the frame $`l` of the maps $`Z \mapsto Z \operatorname{kCoord}`, and the core embedding
  precomposes a map out of $`A_0` with {name}`TauCeti.IsotropicSplitting.ιCoord`.

## Main results

* {forward}`TauCeti.IsotropicSplitting.kroneckerSource_kCoord`,
  {forward (full := TauCeti.IsotropicSplitting.kroneckerSource_lCoord)}`kroneckerSource_lCoord`,
  {forward (full := TauCeti.IsotropicSplitting.kroneckerSource_ιCoord)}`kroneckerSource_ιCoord`: the
  coordinates of {forward (full := TauCeti.IsotropicSplitting.kroneckerSource)}`kroneckerSource` are
  $`B \otimes l^T`, $`1 \otimes k^T` and $`1 \otimes \iota^T`.
* {forward}`TauCeti.IsotropicSplitting.range_kroneckerSource_k_le`: the span of the frame $`k` of
  {forward (full := TauCeti.IsotropicSplitting.kroneckerSource)}`kroneckerSource` grows with the
  span of the frame $`k`, for splittings over any cores.

The Gram computations behind the frames are {name}`Matrix.conjTranspose_kronecker_mul_kronecker` and
{name}`Matrix.conjTranspose_kronecker_mul_kronecker_mul_kronecker`.

## References

Ported from the source's declaration New.Space.Splitting.homSource in
[src/Lib/Weil/DualPair/MixedModel.lean][MixedModel] of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean), where it is stated for hermitian spaces with adelic frames
over a CM field. Here they are stated for Gram matrices over a commutative ring with involution.

[MixedModel]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/MixedModel.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

noncomputable section

open Matrix
open scoped Kronecker

namespace TauCeti

namespace IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ n' p : Type*} [Fintype n] [Fintype n₀] [Fintype p] [DecidableEq n] [DecidableEq n₀]
  [DecidableEq p] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} {B : Matrix n' n' R}

variable [Fintype n'] [DecidableEq n'] (D : IsotropicSplitting A A₀ p)

/-- The *splitting of the maps out of {lean}`A`* induced by a splitting {lean}`D` of {lean}`A` over
{lean}`A₀` along {lean}`p`, for an invertible hermitian {lean}`B` on $`n'`: the splitting of the
Gram matrix $`B \otimes (A^{-1})^T` of the maps from {lean}`A` to {lean}`B` over the Gram matrix
$`B \otimes (A_0^{-1})^T` of the maps from {lean}`A₀` to {lean}`B`, along $`n' \times p`, with
frames $`B^{-1} \otimes \operatorname{lCoord}^T` and $`1 \otimes \operatorname{kCoord}^T` and core
embedding $`1 \otimes \iota\operatorname{Coord}^T`. -/
def kroneckerSource (hB : B.IsHermitian) (hB' : IsUnit B) :
    IsotropicSplitting (B ⊗ₖ A⁻¹ᵀ) (B ⊗ₖ A₀⁻¹ᵀ) (n' × p) where
  k := B⁻¹ ⊗ₖ D.lCoordᵀ
  l := 1 ⊗ₖ D.kCoordᵀ
  ι := 1 ⊗ₖ D.ιCoordᵀ
  isHermitian := hB.kronecker D.isHermitian.inv.transpose
  isUnit_core :=
    Matrix.IsUnit.kronecker hB'
      ((isUnit_transpose _).mpr (isUnit_nonsing_inv_iff.mpr D.isUnit_core))
  -- Each Gram block is `conjTranspose_kronecker_mul_kronecker_mul_kronecker` with the frames
  -- written as `kCoord = lᴴ A`, `lCoord = kᴴ A`, `ιCoord = A₀⁻¹ ιᴴ A`, followed by the Gram block
  -- of `D`.
  gram_kk := by
    rw [lCoord_def, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp
  gram_ll := by
    rw [kCoord_def, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp
  gram_lk := by
    rw [kCoord_def, lCoord_def,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB')]
  gram_ιι := by
    rw [ιCoord_def, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit,
      ← ιCoord_def]
    -- `ιCoord ι = 1` and `(A₀⁻¹)ᴴ = A₀⁻¹`.
    simp [← Matrix.mul_assoc, conjTranspose_nonsing_inv, D.isHermitian_core.eq]
  gram_ιk := by
    rw [ιCoord_def, lCoord_def,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [← Matrix.mul_assoc]
  gram_ιl := by
    rw [ιCoord_def, kCoord_def,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [← Matrix.mul_assoc]
  card_eq := by
    simp only [Fintype.card_prod, D.card_eq]
    ring

section Source

variable (hB : B.IsHermitian) (hB' : IsUnit B)

/-- The frame {name}`k` of the splitting of the maps out of {lean}`A` is
$`B^{-1} \otimes \operatorname{lCoord}^T`. -/
@[simp] theorem kroneckerSource_k : (D.kroneckerSource hB hB').k = B⁻¹ ⊗ₖ D.lCoordᵀ := (rfl)

/-- The frame {name}`l` of the splitting of the maps out of {lean}`A` is
$`1 \otimes \operatorname{kCoord}^T`. -/
@[simp] theorem kroneckerSource_l : (D.kroneckerSource hB hB').l = 1 ⊗ₖ D.kCoordᵀ := (rfl)

/-- The core embedding of the splitting of the maps out of {lean}`A` is
$`1 \otimes \iota\operatorname{Coord}^T`. -/
@[simp] theorem kroneckerSource_ι : (D.kroneckerSource hB hB').ι = 1 ⊗ₖ D.ιCoordᵀ := (rfl)

/-- The coordinate {name}`kCoord` of the splitting of the maps out of {lean}`A` is $`B \otimes l^T`.
-/
@[simp] theorem kroneckerSource_kCoord : (D.kroneckerSource hB hB').kCoord = B ⊗ₖ D.lᵀ := by
  rw [kCoord_def, kroneckerSource_l, kCoord_def,
    conjTranspose_kronecker_mul_kronecker D.isHermitian D.isUnit]
  simp

/-- The coordinate {name}`lCoord` of the splitting of the maps out of {lean}`A` is $`1 \otimes k^T`.
-/
@[simp] theorem kroneckerSource_lCoord : (D.kroneckerSource hB hB').lCoord = 1 ⊗ₖ D.kᵀ := by
  rw [lCoord_def, kroneckerSource_k, lCoord_def,
    conjTranspose_kronecker_mul_kronecker D.isHermitian D.isUnit]
  -- `(B⁻¹)ᴴ B = B⁻¹ B = 1`.
  simp [conjTranspose_nonsing_inv, hB.eq, nonsing_inv_mul _ ((isUnit_iff_isUnit_det B).mp hB')]

/-- The coordinate {name}`ιCoord` of the splitting of the maps out of {lean}`A` is
$`1 \otimes \iota^T`. -/
@[simp] theorem kroneckerSource_ιCoord : (D.kroneckerSource hB hB').ιCoord = 1 ⊗ₖ D.ιᵀ := by
  -- `ιᴴ (B ⊗ (A⁻¹)ᵀ) = (B ⊗ (A₀⁻¹)ᵀ) (1 ⊗ ιᵀ)`, as `ιCoordᴴ = A ι A₀⁻¹`.
  have h : (1 ⊗ₖ D.ιCoordᵀ)ᴴ * (B ⊗ₖ A⁻¹ᵀ) = (B ⊗ₖ A₀⁻¹ᵀ) * (1 ⊗ₖ D.ιᵀ) := by
    rw [ιCoord_def, conjTranspose_kronecker_mul_kronecker D.isHermitian D.isUnit,
      ← mul_kronecker_mul, ← transpose_mul]
    simp [conjTranspose_nonsing_inv, D.isHermitian_core.eq]
  rw [ιCoord_def, kroneckerSource_ι, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (D.kroneckerSource hB hB').isUnit_core),
    Matrix.one_mul]

/-- *The induced frame grows with the frame*: for splittings {lean}`D` and {lean}`D'` of {lean}`A`
over any cores {lean}`A₀` and {lean}`A₀'`, along {lean}`p` and {lean}`q`, if the span of the frame
$`k'` of {lean}`D'` lies in the span of the frame {name}`k` of {lean}`D`, the span of the frame
{name}`k` of the splitting of the maps out of {lean}`A` induced by {lean}`D'` lies in that induced
by {lean}`D`. -/
theorem range_kroneckerSource_k_le {n₀' q : Type*} [Fintype n₀'] [DecidableEq n₀'] [Fintype q]
    [DecidableEq q] {A₀' : Matrix n₀' n₀' R} {D' : IsotropicSplitting A A₀' q}
    (h : LinearMap.range D'.k.mulVecLin ≤ LinearMap.range D.k.mulVecLin) :
    LinearMap.range (D'.kroneckerSource hB hB').k.mulVecLin ≤
      LinearMap.range (D.kroneckerSource hB hB').k.mulVecLin := by
  obtain ⟨C, hC⟩ := exists_mul_eq_of_range_le fun j ↦ h (col_mem_range_mulVecLin D'.k j)
  -- `B⁻¹ ⊗ (Cᴴ kᴴ A)ᵀ = (B⁻¹ ⊗ (kᴴ A)ᵀ) (1 ⊗ Cᴴᵀ)`.
  have hk : (D'.kroneckerSource hB hB').k = (D.kroneckerSource hB hB').k * (1 ⊗ₖ (Cᴴ)ᵀ) := by
    rw [kroneckerSource_k, kroneckerSource_k, ← mul_kronecker_mul, Matrix.mul_one,
      ← transpose_mul, lCoord_def, lCoord_def, ← Matrix.mul_assoc, ← conjTranspose_mul, hC]
  rw [hk, mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

end Source

end IsotropicSplitting

end TauCeti
