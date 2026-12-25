/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import scripts.DocRoles

set_option doc.verso true

/-!
# The centering matrix

For a finite index type $`\iota` with $`n = \operatorname{card} \iota` elements, the centering
matrix is $`H = I - n^{-1} 𝟙 𝟙^T`. Multiplying a vector by $`H` subtracts its mean from every entry,
and the doubly centred matrix $`H M H` subtracts the row and column means of $`M` and adds back its
grand mean. On the empty index type $`H` is the empty matrix.

## Main definitions

* {forward}`Matrix.centeringMatrix`: the centering matrix $`I - n^{-1} 𝟙 𝟙^T` indexed by $`\iota`.

## Main results

* {forward}`Matrix.centeringMatrix_apply`: the entries $`\delta_{ij} - n^{-1}`.
* {forward}`Matrix.centeringMatrix_mulVec_apply`, {forward}`Matrix.vecMul_centeringMatrix_apply`:
  multiplying a column or row vector by the centering matrix subtracts its mean from each entry.
* {forward}`Matrix.centeringMatrix_mul_mul_apply`: the entries
  $`(H M H)_{ij} = M_{ij} - n^{-1} \sum_k M_{kj} - n^{-1} \sum_k M_{ik} + n^{-2} \sum_k \sum_l M_{kl}`
  of a doubly centred matrix.

The entry formula is adapted from B. Braams, lean-CKSD
({url}`https://github.com/bjbraams/lean-CKSD`), file CKSD/Geometry/GeometricStatistics.lean
({forward (full := Matrix.centeringMatrix_mul_mul_apply)}`centeringMatrix_mul_mul_apply`).
-/

public section

noncomputable section

namespace Matrix

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The centering matrix $`H = I - n^{-1} 𝟙 𝟙^T` of a finite index type with $`n` elements. -/
def centeringMatrix : Matrix ι ι ℝ :=
  1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of fun _ _ ↦ 1

/-- The defining formula of the centering matrix. -/
theorem centeringMatrix_def :
    centeringMatrix ι = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of fun _ _ ↦ 1 :=
  (rfl)

variable {ι}

/-- The entries of the centering matrix are $`\delta_{ij} - n^{-1}`. -/
theorem centeringMatrix_apply (i j : ι) :
    centeringMatrix ι i j = (if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹ := by
  simp [centeringMatrix_def, Matrix.one_apply]

/-- The centering matrix is unchanged by transposition. -/
@[simp]
theorem transpose_centeringMatrix : (centeringMatrix ι)ᵀ = centeringMatrix ι := by
  ext i j
  simp [centeringMatrix_apply, eq_comm]

/-- Multiplying a column vector by the centering matrix subtracts its mean from each entry. -/
theorem centeringMatrix_mulVec_apply (v : ι → ℝ) (i : ι) :
    (centeringMatrix ι *ᵥ v) i = v i - (Fintype.card ι : ℝ)⁻¹ * ∑ k, v k := by
  rw [centeringMatrix_def, sub_mulVec, one_mulVec, smul_mulVec]
  simp [mulVec, dotProduct]

/-- Multiplying a row vector by the centering matrix subtracts its mean from each entry. -/
theorem vecMul_centeringMatrix_apply (v : ι → ℝ) (i : ι) :
    (v ᵥ* centeringMatrix ι) i = v i - (Fintype.card ι : ℝ)⁻¹ * ∑ k, v k := by
  rw [← transpose_centeringMatrix, vecMul_transpose, centeringMatrix_mulVec_apply]

/-- The centering matrix annihilates constant column vectors. -/
@[simp]
theorem centeringMatrix_mulVec_const (c : ℝ) :
    centeringMatrix ι *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  have : Nonempty ι := ⟨i⟩
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [mulVec, dotProduct, centeringMatrix_apply, sub_mul, Finset.sum_sub_distrib, hn]

/-- The centering matrix annihilates constant row vectors. -/
@[simp]
theorem const_vecMul_centeringMatrix (c : ℝ) :
    (fun _ ↦ c) ᵥ* centeringMatrix ι = 0 := by
  rw [← transpose_centeringMatrix, vecMul_transpose, centeringMatrix_mulVec_const]

/-- Centering twice has the same effect as centering once. -/
@[simp]
theorem centeringMatrix_mul_self : centeringMatrix ι * centeringMatrix ι = centeringMatrix ι := by
  have h : centeringMatrix ι * (of fun _ _ ↦ (1 : ℝ)) = 0 := by
    ext i _
    exact congrFun (centeringMatrix_mulVec_const (ι := ι) 1) i
  calc
    centeringMatrix ι * centeringMatrix ι =
        centeringMatrix ι * (1 - (Fintype.card ι : ℝ)⁻¹ • of fun _ _ ↦ 1) := by
      rw [← centeringMatrix_def]
    _ = centeringMatrix ι := by
      simp only [mul_sub, mul_one, Matrix.mul_smul, h, smul_zero, sub_zero]

/-- The entries of a doubly centred matrix: $`(H M H)_{ij}` is $`M_{ij}` minus the mean of column
{lean}`j`, minus the mean of row {lean}`i`, plus the grand mean of {lean}`M`. -/
theorem centeringMatrix_mul_mul_apply (M : Matrix ι ι ℝ) (i j : ι) :
    (centeringMatrix ι * M * centeringMatrix ι) i j =
      M i j - (Fintype.card ι : ℝ)⁻¹ * ∑ k, M k j - (Fintype.card ι : ℝ)⁻¹ * ∑ k, M i k +
        (Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ k, ∑ l, M k l := by
  let J : Matrix ι ι ℝ := of fun _ _ ↦ 1
  have h : centeringMatrix ι * M * centeringMatrix ι =
      M - (Fintype.card ι : ℝ)⁻¹ • (J * M) - (Fintype.card ι : ℝ)⁻¹ • (M * J) +
        (Fintype.card ι : ℝ)⁻¹ ^ 2 • (J * M * J) := by
    simp only [centeringMatrix_def, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← sq]
    abel
  rw [h, Finset.sum_comm (f := fun k l ↦ M k l)]
  simp only [J, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.of_apply, smul_eq_mul, one_mul, mul_one]

end Matrix
