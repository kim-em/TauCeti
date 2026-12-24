/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.RingTheory.Etale.JacobianOpen
import TauCeti.FieldTheory.IntermediateField.Quadratic

set_option doc.verso true

/-!
# Checks for the Jacobian criterion for integrality

A common zero of a square system of polynomials over a field at which the Jacobian determinant is a
unit has integral coordinates ({name}`TauCeti.isIntegral_of_isUnit_aeval_jacobian`). For the single
polynomial $`P = X^2 - 2` at $`\sqrt{2}` the Jacobian is $`P'(\sqrt{2}) = 2\sqrt{2}`, a unit of
$`\mathbb{R}`, so $`\sqrt{2}` is integral over $`\mathbb{Q}` and $`\mathbb{Q}(\sqrt{2})` is a finite
extension of $`\mathbb{Q}`. Its degree is two, since $`2` is not a square in $`\mathbb{Q}`.
-/

public section

open MvPolynomial

namespace TauCeti.Examples

/-- _test\_sqrt\_two\_jacobian_: the Jacobian of $`X^2 - 2` at $`\sqrt{2}` is $`2\sqrt{2}`. -/
theorem aeval_sqrt_two_jacobian :
    aeval (fun _ : Fin 1 ↦ √2)
      (jacobian fun _ : Fin 1 ↦ (X 0 ^ 2 - C 2 : MvPolynomial (Fin 1) ℚ)) = 2 * √2 := by
  simp [jacobian_eq_det, Derivation.leibniz_pow]

/-- _test\_sqrt\_two\_finite_: the field `ℚ(√2)` is finite-dimensional over `ℚ`. -/
example : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {√2}) :=
  IntermediateField.adjoin.finiteDimensional <| isIntegral_of_isUnit_aeval_jacobian
    (p := fun _ : Fin 1 ↦ (X 0 ^ 2 - C 2 : MvPolynomial (Fin 1) ℚ)) (x := fun _ ↦ √2)
    (fun _ ↦ by simp) (by rw [aeval_sqrt_two_jacobian]; simp) 0

/-- _test\_sqrt\_two\_degree_: the field `ℚ(√2)` has degree two over `ℚ`. -/
example : Module.finrank ℚ (IntermediateField.adjoin ℚ {√2}) = 2 :=
  IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare (a := (2 : ℚ))
    (by simp) (by exact_mod_cast Nat.prime_two.not_isSquare ∘ Rat.isSquare_natCast_iff.mp)

end TauCeti.Examples
