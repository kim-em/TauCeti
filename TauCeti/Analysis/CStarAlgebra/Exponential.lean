/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Exponential
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjoint and images of an exponential unitary

Let $`A` be a complete normed complex algebra with a continuous star structure and $`h` a
self-adjoint element of $`A`. The adjoint of the unitary {name}`selfAdjoint.expUnitary` of $`h` is
$`\operatorname{expUnitary}(-h)`, {forward}`selfAdjoint.star_expUnitary`, whose underlying element
is $`\exp (-(I \cdot h))`. A continuous unital star algebra homomorphism $`\varphi` sends
$`\operatorname{expUnitary}(h)` to $`\operatorname{expUnitary}(\varphi(h))`,
{forward}`selfAdjoint.map_expUnitary`.

## Main declarations

* {forward}`selfAdjoint.star_expUnitary`: the adjoint of {name}`selfAdjoint.expUnitary`.
* {forward}`selfAdjoint.map_expUnitary`: continuous unital star algebra homomorphisms commute with
  {name}`selfAdjoint.expUnitary`.

## References

Bratteli--Robinson, _Operator Algebras and Quantum Statistical Mechanics 1_, second edition,
Section 2.5.3, for the one-parameter group $`t \mapsto \exp(ith)` of a self-adjoint element.
-/

public section

noncomputable section

namespace selfAdjoint

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [ContinuousStar A]
  [CompleteSpace A] [StarModule ℂ A]

/-- The adjoint of {name}`expUnitary` is {name}`expUnitary` of the negative. -/
@[simp]
theorem star_expUnitary (b : selfAdjoint A) : star (expUnitary b) = expUnitary (-b) := by
  rw [Unitary.star_eq_inv, inv_eq_of_mul_eq_one_right]
  rw [← Commute.expUnitary_add (Commute.refl (b : A)).neg_right, add_neg_cancel, expUnitary_zero]

/-- A continuous unital star algebra homomorphism commutes with exponential unitaries:
$`\varphi(\exp(i h)) = \exp(i \varphi(h))`. -/
theorem map_expUnitary {B F : Type*} [NormedRing B] [NormedAlgebra ℂ B] [StarRing B]
    [ContinuousStar B] [CompleteSpace B] [StarModule ℂ B] [FunLike F A B] [AlgHomClass F ℂ A B]
    [StarHomClass F A B] [ContinuousMapClass F A B] (φ : F) (h : selfAdjoint A) :
    φ (expUnitary h : A) = (expUnitary ⟨φ h, h.property.map φ⟩ : B) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  rw [expUnitary_coe, expUnitary_coe, NormedSpace.map_exp φ (map_continuous φ), map_smul]

end selfAdjoint
