/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.RingTheory.Polynomial.Resultant.BinaryForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the resultant of binary forms and common zeros

* $`(X_0^2, X_0 X_1)` share the zero $`[0 : 1]`, so their resultant vanishes
  ({forward}`TauCeti.Examples.BinaryForm.binaryResultant_X_sq_X_mul_X`).
* The forms $`(X_0 (X_0^2 + X_1^2), X_1 (X_0^2 + X_1^2))` over $`\mathbb{Q}` have no common nonzero
  zero in $`\mathbb{Q}^2` ({forward}`TauCeti.Examples.BinaryForm.eq_zero_of_eval_X_mul_eq_zero`),
  but their resultant vanishes, because of the common zeros $`[\pm i : 1]` over an algebraic closure
  ({forward}`TauCeti.Examples.BinaryForm.binaryResultant_X_mul_X_mul`). The criterion
  {name}`MvPolynomial.IsHomogeneous.binaryResultant_eq_zero_iff` therefore needs common zeros over
  an algebraically closed field, not over $`K` itself.
-/

open MvPolynomial

public section

namespace TauCeti.Examples.BinaryForm

/-- $`\operatorname{Res}_{2,2}(X_0^2, X_0 X_1) = 0`: both forms vanish at $`[0 : 1]`. -/
theorem binaryResultant_X_sq_X_mul_X :
    (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).binaryResultant (X 0 * X 1) 2 2 = 0 :=
  ((isHomogeneous_X_pow 0 2).binaryResultant_eq_zero_iff (AlgebraicClosure ℚ)
    ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)) (.inl two_ne_zero)).mpr
    ⟨![0, 1], by simp [funext_iff], by simp, by simp⟩

/-- $`X_0^2 + X_1^2` is homogeneous of degree $`2`. -/
theorem isHomogeneous_X_sq_add_X_sq :
    (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 2 :=
  (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)

/-- The forms $`X_0 (X_0^2 + X_1^2)` and $`X_1 (X_0^2 + X_1^2)` have no common nonzero zero in
$`\mathbb{Q}^2`. -/
theorem eq_zero_of_eval_X_mul_eq_zero {x : Fin 2 → ℚ}
    (h₀ : eval x (X 0 * (X 0 ^ 2 + X 1 ^ 2)) = 0) (h₁ : eval x (X 1 * (X 0 ^ 2 + X 1 ^ 2)) = 0) :
    x = 0 := by
  simp only [map_mul, map_add, map_pow, eval_X, mul_eq_zero] at h₀ h₁
  have h : x 0 ^ 2 + x 1 ^ 2 = 0 → x 0 = 0 ∧ x 1 = 0 := fun h ↦ by
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  ext i
  fin_cases i
  · rcases h₀ with h₀ | h₀
    exacts [h₀, (h h₀).1]
  · rcases h₁ with h₁ | h₁
    exacts [h₁, (h h₁).2]

/-- $`\operatorname{Res}_{3,3}(X_0 (X_0^2 + X_1^2), X_1 (X_0^2 + X_1^2)) = 0` over $`\mathbb{Q}`,
although the two forms have no common nonzero zero in $`\mathbb{Q}^2`
({name}`eq_zero_of_eval_X_mul_eq_zero`): they vanish at $`[i : 1]`, where $`i^2 = -1` in an
algebraic closure of $`\mathbb{Q}`. -/
theorem binaryResultant_X_mul_X_mul :
    (X 0 * (X 0 ^ 2 + X 1 ^ 2) : MvPolynomial (Fin 2) ℚ).binaryResultant
      (X 1 * (X 0 ^ 2 + X 1 ^ 2)) 3 3 = 0 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure ℚ)
  have hF := (isHomogeneous_X ℚ 0).mul isHomogeneous_X_sq_add_X_sq
  have hG := (isHomogeneous_X ℚ 1).mul isHomogeneous_X_sq_add_X_sq
  refine (hF.binaryResultant_eq_zero_iff (AlgebraicClosure ℚ) hG (.inl three_ne_zero)).mpr
    ⟨![i, 1], by simp [funext_iff], ?_, ?_⟩ <;>
  simp [sq, ← hi]

end TauCeti.Examples.BinaryForm
