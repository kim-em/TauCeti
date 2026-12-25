/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Data.Matrix.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# Block data for theta descent

The block datum of a descent pair is a function of one matrix
$`X(w) : \operatorname{Matrix}(\iota \oplus \kappa, \iota, K(w))` at each chosen place $`w : C` and
one matrix $`Y(w) : \operatorname{Matrix}(\iota \oplus \kappa, \iota, L(w))` at each twist place
$`w : T`. It vanishes unless every $`X(w)` is the inclusion $`\operatorname{fromRows}(1, 0)` of the
first summand, and then it is the product over the twist places of a multiplicative character
$`\chi w` of the determinant of the top square block {name}`Matrix.toRows₁` of $`Y(w)`
({forward}`TauCeti.ThetaLift.descentBlockDatum`). This is the per-place encoding of the block datum:
one matrix at each place and a character at each twist place. Changes of the matrices that preserve
the inclusion at the chosen places and are block lower triangular on the left at the twist places
move the datum by $`\prod_{w} \chi(w)(\det(a(w)))`, for the right changes $`a`, times a character of
the block lower triangular groups ({forward}`TauCeti.ThetaLift.descentBlockDatum_inv_mul_mul`).

## Main results

* {forward}`TauCeti.ThetaLift.descentBlockDatum_ne_zero_iff`: the datum is nonzero exactly when
  every $`X(w)` is the inclusion and every top block {name}`Matrix.toRows₁` of $`Y(w)` is
  invertible.
* {forward}`TauCeti.ThetaLift.descentBlockDatum_eq_sum`: the datum is a sum, over families $`A` of
  invertible matrices at the twist places, of $`\prod_{w} \chi(w)(\det(A(w)))` times the normalized
  datum ({forward}`TauCeti.ThetaLift.normalizedDescentBlockDatum`, the indicator of the inclusion at
  the chosen places and of top block $`1` at the twist places) translated on the right by $`A^{-1}`.
* {forward}`TauCeti.ThetaLift.descentBlockCharacter`: the product over the twist places of the
  inverse characters of the determinants of the first diagonal blocks.
* {forward}`TauCeti.ThetaLift.descentBlockDatum_inv_mul_mul`: the covariance of the datum under
  changes $`(h^{-1} X g, b^{-1} Y a)`, by $`\prod_{w} \chi(w)(\det(a(w)))` and the value at $`b`
  of {forward}`TauCeti.ThetaLift.descentBlockCharacter` for $`\chi`.

## Provenance

The datum, its expansion and its covariance are those of
[`New.DescentPair.blockDatum`][AuxiliaryPair-348],
[`New.DescentPair.blockDatum_eq_sum_modDatum`][AuxiliaryPair-546] and the source's covariance
lemma of the block datum in [grh/src/New/UpperBound/Objects/AuxiliaryPair.lean][AuxiliaryPair] of
[grh-lean](https://github.com/lsernau/grh-lean) (revision [72fead1][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC). The code is ported from the closed TauCetiProject/TauCeti#50537 by
sqrt-of-2.

[AuxiliaryPair]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/AuxiliaryPair.lean
[AuxiliaryPair-348]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/AuxiliaryPair.lean#L348
[AuxiliaryPair-546]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/AuxiliaryPair.lean#L546
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open Matrix

namespace TauCeti.ThetaLift

variable {ι κ C T : Type*} [DecidableEq ι] {K : C → Type*} {L : T → Type*}
  [∀ w, Zero (K w)] [∀ w, One (K w)]

section NormalizedDatum

variable [∀ w, Zero (L w)] [∀ w, One (L w)]

open Classical in
/-- The normalized block datum for descent: the indicator of the inclusion
$`\operatorname{fromRows}(1, 0)` of the first summand at the chosen places and of the top block $`1`
at the twist places. -/
def normalizedDescentBlockDatum (R : Type*) [Zero R] [One R]
    (X : ∀ w, Matrix (ι ⊕ κ) ι (K w)) (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w)) : R :=
  if (∀ w, X w = fromRows 1 0) ∧ (∀ w, (Y w).toRows₁ = 1) then 1 else 0

/-- The value of the normalized block datum, for any decidability instance. -/
theorem normalizedDescentBlockDatum_def (R : Type*) [Zero R] [One R]
    (X : ∀ w, Matrix (ι ⊕ κ) ι (K w)) (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w))
    [Decidable ((∀ w, X w = fromRows 1 0) ∧ (∀ w, (Y w).toRows₁ = 1))] :
    normalizedDescentBlockDatum R X Y =
      if (∀ w, X w = fromRows 1 0) ∧ (∀ w, (Y w).toRows₁ = 1) then 1 else 0 := by
  unfold normalizedDescentBlockDatum
  congr

end NormalizedDatum

variable [Fintype ι] [Fintype T] [∀ w, CommRing (L w)]

open Classical in
/-- The block datum of a descent pair at the level places: zero unless every chosen-place matrix
$`X(w)` is the inclusion $`\operatorname{fromRows}(1, 0)`, and then the product over the twist
places of $`\chi w` of the determinant of the top square block of $`Y(w)`. -/
def descentBlockDatum {R : Type*} [CommMonoidWithZero R] (χ : ∀ w, MulChar (L w) R)
    (X : ∀ w, Matrix (ι ⊕ κ) ι (K w)) (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w)) : R :=
  if ∀ w, X w = fromRows 1 0 then ∏ w, χ w (Y w).toRows₁.det else 0

/-- The value of the block datum, for any decidability instance. -/
theorem descentBlockDatum_def {R : Type*} [CommMonoidWithZero R] (χ : ∀ w, MulChar (L w) R)
    (X : ∀ w, Matrix (ι ⊕ κ) ι (K w)) (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w))
    [Decidable (∀ w, X w = fromRows 1 0)] :
    descentBlockDatum χ X Y =
      if ∀ w, X w = fromRows 1 0 then ∏ w, χ w (Y w).toRows₁.det else 0 := by
  unfold descentBlockDatum
  congr

/-- The block datum is nonzero exactly when every chosen-place matrix is the inclusion
and every twist-place top block is invertible. -/
theorem descentBlockDatum_ne_zero_iff {R : Type*} [CommMonoidWithZero R] [Nontrivial R]
    (χ : ∀ w, MulChar (L w) R) (X : ∀ w, Matrix (ι ⊕ κ) ι (K w))
    (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w)) :
    descentBlockDatum χ X Y ≠ 0 ↔
      (∀ w, X w = fromRows 1 0) ∧ ∀ w, IsUnit (Y w).toRows₁ := by
  classical
  by_cases h : ∀ w, X w = fromRows 1 0
  · rw [descentBlockDatum_def, ite_eq_left h, and_iff_right h]
    simp_rw [isUnit_iff_isUnit_det]
    refine ⟨fun hn w ↦ (MulChar.apply_ne_zero_iff (χ := χ w)).mp fun hz ↦ hn ?_, fun hu ↦ ?_⟩
    · exact Finset.prod_eq_zero (Finset.mem_univ w) hz
    · exact (IsUnit.prod_univ_iff.mpr fun w ↦ (hu w).map (χ w)).ne_zero
  · simp [descentBlockDatum_def, h]

/-- *Expansion of the block datum.* It is the sum, over families $`A` of invertible matrices at the
twist places, of $`\prod_{w} \chi(w)(\det(A(w)))` times the normalized datum with each $`Y(w)`
translated on the right by $`(A w)^{-1}`. -/
theorem descentBlockDatum_eq_sum {R : Type*} [CommSemiring R] [DecidableEq T]
    [∀ w, Fintype (GL ι (L w))]
    (χ : ∀ w, MulChar (L w) R) (X : ∀ w, Matrix (ι ⊕ κ) ι (K w))
    (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w)) :
    descentBlockDatum χ X Y = ∑ A : ∀ w, GL ι (L w),
      (∏ w, χ w (A w : Matrix ι ι (L w)).det) *
        normalizedDescentBlockDatum R X (fun w ↦ Y w * (↑(A w)⁻¹ : Matrix ι ι (L w))) := by
  classical
  -- A character of `det U` is the sum over `A : GL` of `χ (det A)` times `[U * A⁻¹ = 1]`.
  have hchar (w : T) (U : Matrix ι ι (L w)) :
      χ w U.det = ∑ A : GL ι (L w),
        if U * (↑A⁻¹ : Matrix ι ι (L w)) = 1 then χ w (A : Matrix ι ι (L w)).det else 0 := by
    by_cases hU : IsUnit U
    · obtain ⟨A, rfl⟩ := hU
      simp only [Units.mul_inv_eq_one, Units.val_inj]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    · have hz (A : GL ι (L w)) : ¬ U * (↑A⁻¹ : Matrix ι ι (L w)) = 1 :=
        fun h ↦ hU (Units.mul_inv_eq_one.mp h ▸ A.isUnit)
      rw [(χ w).map_nonunit (mt (isUnit_iff_isUnit_det U).mpr hU)]
      exact (Finset.sum_eq_zero fun A _ ↦ ite_eq_right (hz A)).symm
  by_cases hX : ∀ w, X w = fromRows 1 0
  · rw [descentBlockDatum_def, ite_eq_left hX,
      Finset.prod_congr rfl fun w _ ↦ hchar w (Y w).toRows₁, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [normalizedDescentBlockDatum_def, and_iff_right hX, Matrix.toRows₁_mul]
    rw [Fintype.prod_ite_zero, mul_ite, mul_one, mul_zero]
  · simp [descentBlockDatum_def, normalizedDescentBlockDatum_def, hX]

section Covariance

variable [Fintype κ] [DecidableEq κ]

/-- The product over the twist places of the inverse characters of the determinants of the first
diagonal blocks of a family in the block lower triangular groups
{name}`blockTriangularGroup` over $`L(w)` with respect to {name}`Sum.isLeft`. -/
def descentBlockCharacter {R : Type*} [CommMonoidWithZero R] (χ : ∀ w, MulChar (L w) R) :
    (∀ w, blockTriangularGroup (L w) (Sum.isLeft : ι ⊕ κ → Bool)) →* Rˣ :=
  ∏ w : T, ((χ w)⁻¹.toUnitHom.comp
    (GeneralLinearGroup.det.comp (BlockTriangularGroup.diagBlock Sum.isLeft true))).comp
      (Pi.evalMonoidHom _ w)

/-- The value of {name}`descentBlockCharacter`: the product of the inverse characters of the
determinants of the upper-left blocks. -/
@[simp]
theorem descentBlockCharacter_apply {R : Type*} [CommMonoidWithZero R]
    (χ : ∀ w, MulChar (L w) R)
    (h : ∀ w, blockTriangularGroup (L w) (Sum.isLeft : ι ⊕ κ → Bool)) :
    (descentBlockCharacter χ h : R) =
      ∏ w, (χ w)⁻¹ (((h w : GL (ι ⊕ κ) (L w)) : Matrix (ι ⊕ κ) (ι ⊕ κ) (L w)).toBlocks₁₁.det) := by
  simp only [descentBlockCharacter, MonoidHom.finsetProd_apply, MonoidHom.comp_apply,
    Pi.evalMonoidHom_apply, Units.coe_prod, MulChar.coe_toUnitHom,
    BlockTriangularGroup.val_det_diagBlock_isLeft_true]

/-- One twist factor of the covariance: the character of the top block of $`b^{-1} Y a` is the
character of {lean}`det a` times the inverse character of the first diagonal block of {lean}`b`
times the character of the top block of {lean}`Y`. -/
private theorem map_det_toRows₁_inv_mul_mul {R : Type*} [CommMonoidWithZero R] {k : Type*}
    [CommRing k] (χ : MulChar k R) (b : blockTriangularGroup k (Sum.isLeft : ι ⊕ κ → Bool))
    (Y : Matrix (ι ⊕ κ) ι k) (a : Matrix ι ι k) :
    χ ((((b : GL (ι ⊕ κ) k)⁻¹ : GL (ι ⊕ κ) k) : Matrix (ι ⊕ κ) (ι ⊕ κ) k) * Y * a).toRows₁.det =
      χ a.det * χ⁻¹ (((b : GL (ι ⊕ κ) k) : Matrix (ι ⊕ κ) (ι ⊕ κ) k).toBlocks₁₁.det) *
        χ Y.toRows₁.det := by
  rw [← Subgroup.coe_inv]
  let G : Matrix (ι ⊕ κ) (ι ⊕ κ) k := ↑((b⁻¹ : blockTriangularGroup k Sum.isLeft) : GL (ι ⊕ κ) k)
  have hblock : G.toBlocks₁₂ = 0 := by
    ext i j
    simp only [toBlocks₁₂, of_apply, Matrix.zero_apply]
    -- `G` is the matrix of `b⁻¹`, which is block lower triangular for `Sum.isLeft`
    exact (mem_blockTriangularGroup_iff.mp (b⁻¹).property) (by simp)
  -- Write `G` in blocks and `Y` in rows; the upper-right block of `G` vanishes.
  have htop : (G * Y * a).toRows₁ = G.toBlocks₁₁ * Y.toRows₁ * a := by
    conv_lhs => rw [← fromBlocks_toBlocks G, ← fromRows_toRows Y]
    rw [fromBlocks_mul_fromRows, fromRows_mul, toRows₁_fromRows, hblock, Matrix.zero_mul,
      add_zero]
  have hinv : χ G.toBlocks₁₁.det =
      χ⁻¹ (((b : GL (ι ⊕ κ) k) : Matrix (ι ⊕ κ) (ι ⊕ κ) k).toBlocks₁₁.det) := by
    rw [← BlockTriangularGroup.val_det_diagBlock_isLeft_true,
      ← BlockTriangularGroup.val_det_diagBlock_isLeft_true, map_inv, map_inv,
      MulChar.inv_apply, Ring.inverse_unit]
  rw [htop, det_mul, det_mul, map_mul, map_mul, hinv]
  exact (mul_rotate _ _ _).symm

/-- *Covariance of the block datum.* Let the changes $`(g(w), h(w))` at the chosen places preserve
the inclusion $`\operatorname{fromRows}(1, 0)`, and let the left changes $`b(w)` at the twist places
be block lower triangular. Then the datum at $`(h^{-1} X g, b^{-1} Y a)` is
{lean}`∏ w, χ w (det (a w))` times {lean}`descentBlockCharacter χ b` times the datum at $`(X, Y)`.
-/
theorem descentBlockDatum_inv_mul_mul {R : Type*} [CommMonoidWithZero R] {K' : C → Type*}
    [∀ w, Semiring (K' w)] (χ : ∀ w, MulChar (L w) R)
    (X : ∀ w, Matrix (ι ⊕ κ) ι (K' w)) (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w))
    (g : ∀ w, GL ι (K' w)) (h : ∀ w, GL (ι ⊕ κ) (K' w))
    (hg : ∀ w, (h w : Matrix (ι ⊕ κ) (ι ⊕ κ) (K' w)) * (fromRows 1 0 : Matrix (ι ⊕ κ) ι (K' w)) =
      (fromRows 1 0 : Matrix (ι ⊕ κ) ι (K' w)) * (g w : Matrix ι ι (K' w)))
    (a : ∀ w, Matrix ι ι (L w)) (b : ∀ w, blockTriangularGroup (L w) (Sum.isLeft : ι ⊕ κ → Bool)) :
    descentBlockDatum χ
        (fun w ↦ (↑(h w)⁻¹ : Matrix (ι ⊕ κ) (ι ⊕ κ) (K' w)) * X w * (g w : Matrix ι ι (K' w)))
        (fun w ↦ (((b w : GL (ι ⊕ κ) (L w))⁻¹ : GL (ι ⊕ κ) (L w)) :
          Matrix (ι ⊕ κ) (ι ⊕ κ) (L w)) * Y w * a w) =
      (∏ w, χ w (a w).det) * descentBlockCharacter χ b * descentBlockDatum χ X Y := by
  classical
  have hchosen (w : C) :
      (↑(h w)⁻¹ : Matrix (ι ⊕ κ) (ι ⊕ κ) (K' w)) * X w * (g w : Matrix ι ι (K' w)) =
        fromRows 1 0 ↔ X w = fromRows 1 0 := by
    let := (h w).invertible
    let := (g w).invertible
    rw [← invOf_units (h w), Matrix.mul_assoc, Matrix.invOf_mul_eq_iff_eq_mul_left, hg w,
      Matrix.mul_right_eq_iff_eq_mul_invOf, Matrix.mul_invOf_cancel_right]
  simp only [descentBlockDatum_def, descentBlockCharacter_apply, hchosen]
  split_ifs
  · simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ map_det_toRows₁_inv_mul_mul (χ w) (b w) (Y w) (a w)
  · simp

end Covariance

end TauCeti.ThetaLift
