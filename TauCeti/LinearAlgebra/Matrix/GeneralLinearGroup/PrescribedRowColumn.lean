/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import scripts.DocRoles

set_option doc.verso true

/-!
# Invertible matrices with a prescribed row and column

Over a commutative ring $`R`, let $`u` and $`v` be vectors of $`n \to R` with the same entry $`c` at
an index $`i`, and suppose that $`c` is a unit. Then some invertible matrix has $`u` as its column
$`i` and $`v` as its row $`i`. Writing $`e` for the $`i`-th standard basis vector, $`u_0 = u - c e`
and $`v_0 = v - c e`, it is the product

  $`(1 + c^{-1}(u_0, e^T)) \cdot \operatorname{diag}(1, \ldots, c, \ldots, 1) \cdot (1 + c^{-1}(e, v_0^T))`

of three invertible rank-one perturbations of the identity ({name}`TauCeti.oneSubVecMulVecGL`); with
the index $`i` placed last it is the block matrix $`[[1 + c^{-1} u_0 v_0^T, u_0], [v_0^T, c]]`. The
hypothesis that $`c` is a unit cannot be dropped: an invertible matrix whose row $`i` is $`c e^T`
has $`c` as a factor of its determinant.

## Main results

* {forward}`TauCeti.exists_col_eq_and_row_eq_of_isUnit`: a column $`u` and a row $`v` through a
  common unit entry are the column and the row of an invertible matrix.
* {forward}`Matrix.GeneralLinearGroup.exists_eq_mul_of_isUnit_inv_apply`: if the entry
  $`(g^{-1})_{ii}` is a unit, then $`g = \alpha \beta` with column $`i` of $`\alpha` and row $`i` of
  $`\beta` vanishing off the diagonal.
-/

public section

open Matrix

namespace TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- *Completing a row and a column through a unit.* If {lean}`u` and {lean}`v` have the same entry
at {lean}`i` and that entry is a unit, some invertible matrix has {lean}`u` as its column {lean}`i`
and {lean}`v` as its row {lean}`i`. -/
theorem exists_col_eq_and_row_eq_of_isUnit {u v : n → R} {i : n} (huv : u i = v i)
    (hu : IsUnit (u i)) :
    ∃ g : GL n R, (g : Matrix n n R).col i = u ∧ (g : Matrix n n R).row i = v := by
  obtain ⟨c, hc⟩ := hu
  set e : n → R := Pi.single i 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  -- the three factors `1 + c⁻¹ u₀ eᵀ`, `1 - (1 - c) e eᵀ` and `1 + c⁻¹ e v₀ᵀ`
  set a : n → R := -((c⁻¹ : Rˣ) : R) • (u - (c : R) • e) with ha
  set b : n → R := -((c⁻¹ : Rˣ) : R) • (v - (c : R) • e) with hb
  have hea : e ⬝ᵥ a = 0 := by simp [ha, he, hc]
  have hbe : b ⬝ᵥ e = 0 := by simp [hb, he, hc, huv]
  let X := oneSubVecMulVecGL (-1) a e (by rw [hea]; simp)
  let Z := oneSubVecMulVecGL (-c) ((1 - (c : R)) • e) e (by
    rw [dotProduct_smul, hee]; simp [add_comm, sub_eq_add_neg])
  let Y := oneSubVecMulVecGL (-1) e b (by rw [hbe]; simp)
  have hcinv : (c : R) * ((c⁻¹ : Rˣ) : R) = 1 := c.mul_inv
  refine ⟨X * Z * Y, ?_, ?_⟩
  -- the column `i` is `X Z Y e = X (c e) = u`, and the row `i` is `eᵀ X Z Y = c eᵀ Y = vᵀ`
  · simp only [Units.val_mul, ← mulVec_single_one, ← he, ← mulVec_mulVec, X, Y, Z,
      coe_oneSubVecMulVecGL, one_sub_vecMulVec_mulVec, hbe, hee, ha, zero_smul, sub_zero,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_one, smul_sub, smul_smul]
    linear_combination (norm := module) hcinv • (u - (c : R) • e)
  · simp only [Units.val_mul, ← single_one_vecMul, ← he, ← vecMul_vecMul, X, Y, Z,
      coe_oneSubVecMulVecGL, vecMul_one_sub_vecMulVec, hea, hee, hb, zero_smul, sub_zero,
      sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_one, smul_sub, smul_smul]
    linear_combination (norm := module) hcinv • (v - (c : R) • e)

end TauCeti

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- *Splitting off a unit diagonal entry of the inverse.* If the entry $`(g^{-1})_{ii}` of
$`g \in \operatorname{GL}_n(R)` is a unit, then $`g = \alpha \beta` with
$`\alpha, \beta \in \operatorname{GL}_n(R)` such that column {lean}`i` of $`\alpha` and row
{lean}`i` of $`\beta` vanish off the diagonal. Take $`\beta^{-1}` with column {lean}`i` that of
$`g^{-1}` and row {lean}`i` equal to $`(g^{-1})_{ii} e_i^T`
({name}`TauCeti.exists_col_eq_and_row_eq_of_isUnit`). -/
theorem exists_eq_mul_of_isUnit_inv_apply (g : GL n R) {i : n}
    (hg : IsUnit (((g⁻¹ : GL n R) : Matrix n n R) i i)) :
    ∃ α β : GL n R, g = α * β ∧ (∀ a, a ≠ i → (α : Matrix n n R) a i = 0) ∧
      ∀ b, b ≠ i → (β : Matrix n n R) i b = 0 := by
  set t : Matrix n n R := ((g⁻¹ : GL n R) : Matrix n n R)
  obtain ⟨M, hcol, hrow⟩ := TauCeti.exists_col_eq_and_row_eq_of_isUnit (u := t.col i)
    (v := (Pi.single i (t i i) : n → R)) (by simp) hg
  have hMcol (a : n) : (M : Matrix n n R) a i = t a i := congrFun hcol a
  have hMrow (b : n) : (M : Matrix n n R) i b = (Pi.single i (t i i) : n → R) b :=
    congrFun hrow b
  refine ⟨g * M, M⁻¹, by group, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- column `i` of `g M` is `g` applied to column `i` of `g⁻¹`
    have hgt : (g : Matrix n n R) * t = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h := congrFun (congrFun hgt a) i
    rw [Matrix.mul_apply, Matrix.one_apply_ne ha] at h
    simp only [Units.val_mul, Matrix.mul_apply, hMcol, ← h, t]
  · -- row `i` of `M` is `tᵢᵢ eᵢᵀ`, so `tᵢᵢ (M⁻¹)ᵢᵦ = (M M⁻¹)ᵢᵦ = 0`
    have hMM : (M : Matrix n n R) * ((M⁻¹ : GL n R) : Matrix n n R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h := congrFun (congrFun hMM i) b
    rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hb),
      Finset.sum_eq_single i (fun c _ hc ↦ by rw [hMrow, Pi.single_eq_of_ne hc, zero_mul])
        (by simp), hMrow, Pi.single_eq_same] at h
    exact hg.mul_right_eq_zero.mp h

end Matrix.GeneralLinearGroup
