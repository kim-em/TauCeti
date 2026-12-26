/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.RingTheory.PolynomialAlgebra
public import TauCeti.Algebra.TensorProduct.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariance of polynomial base change under coefficient actions

For an $`A`-algebra $`B` equipped with a commuting {name}`MulSemiringAction` of a monoid $`\Gamma`,
Mathlib's $`A`-algebra isomorphism {name}`polyEquivTensor` $`A` $`B` from $`B[X]` to
$`B \otimes_{A} A[X]` is $`\Gamma`-equivariant for the coefficientwise action on $`B[X]` and the
left-factor action {name}`TensorProduct.leftHasSMul` on $`B \otimes_{A} A[X]`. When $`\Gamma` is a
group, this identifies {name}`MulSemiringAction.toRingAut` $`\Gamma` $`B[X]` with
$`\operatorname{baseChangeSemilinearAction}(A, B, A[X], \Gamma)`.

## Main declarations

* {forward}`polyEquivTensor_symm_smul`: equivariance of the inverse of
  $`\operatorname{polyEquivTensor}(A, B)` for a monoid action on $`B`.
* {forward}`polyEquivTensor_smul`: equivariance of $`\operatorname{polyEquivTensor}(A, B)` for a
  monoid action on $`B`.
* {forward}`TauCeti.Algebra.TensorProduct.polyEquivTensor_toRingAut` and
  {forward}`TauCeti.Algebra.TensorProduct.polyEquivTensor'_toRingAut`:
  $`\operatorname{polyEquivTensor}(A, B)` (resp. {name}`polyEquivTensor'` $`A` $`B`) intertwines
  {name}`MulSemiringAction.toRingAut` $`\Gamma` $`B[X]` with
  $`\operatorname{baseChangeSemilinearAction}(A, B, A[X], \Gamma)`.

The two monoid-action lemmas live in the root namespace, next to Mathlib's {name}`polyEquivTensor`
API, since they are stated about elements of the Mathlib types $`B \otimes_{A} A[X]` and $`B[X]`.
-/

public section

open Polynomial
open scoped TensorProduct

section MonoidAction

variable {A B Γ : Type*} [CommSemiring A] [Semiring B] [Algebra A B]
  [Monoid Γ] [MulSemiringAction Γ B] [SMulCommClass A Γ B]

/-- {lean}`(polyEquivTensor A B).symm : B ⊗[A] A[X] ≃ₐ[A] B[X]` is equivariant for the left-factor
{lean}`Γ`-action on $`B \otimes_{A} A[X]` and the coefficientwise {lean}`Γ`-action on $`B[X]`. -/
theorem polyEquivTensor_symm_smul (γ : Γ) (z : B ⊗[A] A[X]) :
    (polyEquivTensor A B).symm (γ • z) = γ • (polyEquivTensor A B).symm z := by
  induction z using TensorProduct.inductionOn with
  | tmul b q =>
    rw [TensorProduct.smul_tmul', polyEquivTensor_symm_apply_tmul_eq_smul,
      polyEquivTensor_symm_apply_tmul_eq_smul]
    ext n
    have hmap (a : A) : γ • algebraMap A B a = algebraMap A B a := by
      rw [Algebra.algebraMap_eq_smul_one, ← smul_comm, smul_one]
    simp [smul_eq_mul, smul_mul', hmap]
  | add x y hx hy => simp [smul_add, hx, hy]

/-- {lean}`polyEquivTensor A B : B[X] ≃ₐ[A] B ⊗[A] A[X]` is equivariant for the coefficientwise
{lean}`Γ`-action on $`B[X]` and the left-factor {lean}`Γ`-action on $`B \otimes_{A} A[X]`. -/
theorem polyEquivTensor_smul (γ : Γ) (p : B[X]) :
    polyEquivTensor A B (γ • p) = γ • polyEquivTensor A B p :=
  (polyEquivTensor A B).symm.injective <| by
    rw [AlgEquiv.symm_apply_apply, polyEquivTensor_symm_smul, AlgEquiv.symm_apply_apply]

end MonoidAction

namespace TauCeti.Algebra.TensorProduct

section GroupAction

variable (A B Γ : Type*) [CommSemiring A] [Group Γ]

/-- {lean}`polyEquivTensor A B : B[X] ≃ₐ[A] B ⊗[A] A[X]` intertwines the coefficientwise
automorphism action {lean}`MulSemiringAction.toRingAut Γ B[X]` with
{lean}`baseChangeSemilinearAction A B A[X] Γ`. -/
theorem polyEquivTensor_toRingAut [Semiring B] [Algebra A B]
    [MulSemiringAction Γ B] [SMulCommClass Γ A B] (γ : Γ) (p : B[X]) :
    polyEquivTensor A B (MulSemiringAction.toRingAut Γ B[X] γ p) =
      baseChangeSemilinearAction A B A[X] Γ γ (polyEquivTensor A B p) := by
  have _ : SMulCommClass A Γ B := SMulCommClass.symm Γ A B
  rw [MulSemiringAction.toRingAut_apply, MulSemiringAction.toRingEquiv_apply_apply,
    polyEquivTensor_smul, _root_.TensorProduct.baseChangeSemilinearAction_eq_smul]

/-- {lean}`polyEquivTensor' A B : B[X] ≃ₐ[B] B ⊗[A] A[X]` intertwines the coefficientwise
automorphism action {lean}`MulSemiringAction.toRingAut Γ B[X]` with
{lean}`baseChangeSemilinearAction A B A[X] Γ`. -/
theorem polyEquivTensor'_toRingAut [CommSemiring B] [Algebra A B]
    [MulSemiringAction Γ B] [SMulCommClass Γ A B] (γ : Γ) (p : B[X]) :
    polyEquivTensor' A B (MulSemiringAction.toRingAut Γ B[X] γ p) =
      baseChangeSemilinearAction A B A[X] Γ γ (polyEquivTensor' A B p) := by
  rw [coe_polyEquivTensor', polyEquivTensor_toRingAut]

end GroupAction

end TauCeti.Algebra.TensorProduct
