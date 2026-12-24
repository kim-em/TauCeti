/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import TauCeti.RingTheory.Polynomial.Resultant.LinearSubst
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the resultant under linear changes of variables

* Substituting $`\operatorname{diag}(a, 1)` in $`(X_0^d, X_1^d)` gives $`(a^d X_0^d, X_1^d)`, whose
  resultant is $`(a^d)^d = a^{d^2}`: the exponent $`d^2` of the substitution formula
  ({forward}`TauCeti.Examples.ResultantLinearSubst.binaryResultant_C_pow_mul_X_pow_X_pow`).
* Substituting the swap matrix in $`(X_0^d, X_1^d)` gives $`(X_1^d, X_0^d)`, with resultant
  $`(-1)^{d^2}`, the orientation $`\operatorname{Res}(X_1^d, X_0^d) = (-1)^d`, matching
  {name}`MvPolynomial.binaryResultant_X_pow_X_pow_swap`.
* Over $`\mathbb{Q}`, the homogeneous conjugate $`\operatorname{adj}(A) \circ F \circ A` of
  $`F = (X_0^2, X_1^2)` by $`A = \operatorname{diag}(2, 1)` is $`(4 X_0^2, 2 X_1^2)`, a lift of
  $`A^{-1} \circ z^2 \circ A = 2 z^2`, and its resultant is $`64 = 2^{2^2 + 2}`
  ({forward}`TauCeti.Examples.ResultantLinearSubst.conj_diagonal_two_one_sq`,
  {forward}`TauCeti.Examples.ResultantLinearSubst.binaryResultant_conj_diagonal_two_one_sq`).
-/

open MvPolynomial Matrix

public section

namespace TauCeti.Examples.ResultantLinearSubst

variable {R : Type*} [CommRing R]

/-- $`\operatorname{Res}_{d,d}(a^d X_0^d, X_1^d) = a^{d^2}`, read off from the substitution of
$`\operatorname{diag}(a, 1)`. -/
theorem binaryResultant_C_pow_mul_X_pow_X_pow (a : R) (d : ℕ) :
    (C (a ^ d) * X 0 ^ d : MvPolynomial (Fin 2) R).binaryResultant (X 1 ^ d) d d =
      a ^ (d * d) := by
  have h₀ : linearSubst (diagonal ![a, 1]) (X 0 ^ d : MvPolynomial (Fin 2) R) =
      C (a ^ d) * X 0 ^ d := by
    simp [diagonal, Fin.sum_univ_two, mul_pow]
  have h₁ : linearSubst (diagonal ![a, 1]) (X 1 ^ d : MvPolynomial (Fin 2) R) = X 1 ^ d := by
    simp [diagonal]
  rw [← h₀, ← h₁, binaryResultant_linearSubst _ (isHomogeneous_X_pow 0 d)
    (isHomogeneous_X_pow 1 d), binaryResultant_X_pow_X_pow]
  simp

-- `Res_{d,d}(X₁ᵈ, X₀ᵈ) = (-1) ^ (d²)`, read off from the substitution of the swap matrix.
example (d : ℕ) :
    (X 1 ^ d : MvPolynomial (Fin 2) R).binaryResultant (X 0 ^ d) d d = (-1) ^ (d * d) := by
  have h₀ : linearSubst !![0, 1; 1, 0] (X 0 ^ d : MvPolynomial (Fin 2) R) = X 1 ^ d := by
    simp [Fin.sum_univ_two]
  have h₁ : linearSubst !![0, 1; 1, 0] (X 1 ^ d : MvPolynomial (Fin 2) R) = X 0 ^ d := by
    simp [Fin.sum_univ_two]
  calc (X 1 ^ d : MvPolynomial (Fin 2) R).binaryResultant (X 0 ^ d) d d
      = (linearSubst !![0, 1; 1, 0] (X 0 ^ d : MvPolynomial (Fin 2) R)).binaryResultant
          (linearSubst !![0, 1; 1, 0] (X 1 ^ d)) d d := by rw [h₀, h₁]
    _ = (-1) ^ (d * d) := by
      rw [binaryResultant_linearSubst _ (isHomogeneous_X_pow 0 d) (isHomogeneous_X_pow 1 d),
        binaryResultant_X_pow_X_pow]
      simp [det_fin_two]

/-- The homogeneous conjugate of $`(X_0^2, X_1^2)` by $`\operatorname{diag}(2, 1)` is
$`(4 X_0^2, 2 X_1^2)`. -/
theorem conj_diagonal_two_one_sq :
    (fun i ↦ ∑ j, (!![(2 : ℚ), 0; 0, 1]).adjugate i j •
      linearSubst !![(2 : ℚ), 0; 0, 1] (![X 0 ^ 2, X 1 ^ 2] j)) =
      ![C 4 * X 0 ^ 2, C 2 * X 1 ^ 2] := by
  ext1 i
  fin_cases i
  · have h : (C 2 * X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 = C 4 * X 0 ^ 2 := by
      rw [mul_pow, ← map_pow]
      norm_num
    simpa [adjugate_fin_two_of, Fin.sum_univ_two] using h
  · simp [adjugate_fin_two_of, Fin.sum_univ_two, smul_eq_C_mul]

/-- The homogeneous conjugate $`(4 X_0^2, 2 X_1^2)` of $`(X_0^2, X_1^2)` by
$`\operatorname{diag}(2, 1)` has resultant $`64 = 2^{2^2 + 2}`. -/
theorem binaryResultant_conj_diagonal_two_one_sq :
    (C 4 * X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).binaryResultant (C 2 * X 1 ^ 2) 2 2 = 64 := by
  have h := binaryResultant_sum_adjugate_smul_linearSubst !![(2 : ℚ), 0; 0, 1]
    (F := ![X 0 ^ 2, X 1 ^ 2]) (d := 2) (fun i ↦ by fin_cases i <;> exact isHomogeneous_X_pow _ _)
  rw [congrFun conj_diagonal_two_one_sq 0, congrFun conj_diagonal_two_one_sq 1] at h
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one, binaryResultant_X_pow_X_pow] at h
  rw [h]
  norm_num [det_fin_two]

end TauCeti.Examples.ResultantLinearSubst
