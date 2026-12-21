/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariance of tensor multiplication

The multiplication map {name}`LinearMap.mul'` over $`R`, $`A \otimes_R A \to A`, intertwines left
multiplication on the first tensor factor with left multiplication on $`A`, and right
multiplication on the second tensor factor with right multiplication on $`A`.
These identities show, for instance, that the kernel of multiplication is stable under the outer
bimodule actions.

The multiplication map {forward}`TauCeti.LinearMap.mulUnop'` over $`R`,
$`A \otimes_R A^{\mathrm{op}} \to A`, $`a \otimes b^{\mathrm{op}} \mapsto a b`, is the variant
with the second factor read in the opposite algebra.

Right multiplication {name}`LinearMap.mulRight` over $`R` by $`a` is additive and $`R`-linear in
$`a` ({forward}`TauCeti.LinearMap.mulRight_add`, {forward}`TauCeti.LinearMap.mulRight_smul`), and
right multiplication by {name}`algebraMap` from $`R` to $`A` applied to $`r` is the action of $`r`
({forward}`TauCeti.Algebra.mulRight_algebraMap`).

{forward}`TauCeti.Algebra.lsmul_eq_mulLeft` identifies the action {name}`Algebra.lsmul` (with $`R`,
$`R`, $`A`) applied to $`a` of $`a` on $`A` itself with left multiplication
{name}`LinearMap.mulLeft` over $`R` by $`a`.

Left multiplication {name}`Algebra.lmul` (with $`R`, $`A`) is the action map {name}`Algebra.lsmul`
(with $`R`, $`R`, $`A`) of $`A` on itself regarded as a module over itself
({forward}`TauCeti.Algebra.lmul_eq_lsmul`), so results about the trace or action of an arbitrary
module specialise to the regular module.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace LinearMap

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Multiplication $`A \otimes A \to A` turns left multiplication on the first factor into left
multiplication. -/
theorem mul'_rTensor_mulLeft (a : A) (t : A ⊗[R] A) :
    LinearMap.mul' R A ((LinearMap.mulLeft R a).rTensor A t) =
      a * LinearMap.mul' R A t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

/-- Multiplication $`A \otimes A \to A` turns right multiplication on the second factor into right
multiplication. -/
theorem mul'_lTensor_mulRight (a : A) (t : A ⊗[R] A) :
    LinearMap.mul' R A ((LinearMap.mulRight R a).lTensor A t) =
      LinearMap.mul' R A t * a := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]

omit [SMulCommClass R A A] in
/-- Right multiplication is additive in the multiplier. -/
theorem mulRight_add (a b : A) :
    LinearMap.mulRight R (a + b) = LinearMap.mulRight R a + LinearMap.mulRight R b := by
  ext
  simp [mul_add]

/-- Right multiplication is {lean}`R`-linear in the multiplier. -/
theorem mulRight_smul (r : R) (a : A) :
    LinearMap.mulRight R (r • a) = r • LinearMap.mulRight R a := by
  ext
  simp [mul_smul_comm]

variable (R A) in
/-- Multiplication $`A \otimes A^{mop} \to A`, $`a \otimes b^{\mathrm{op}} \mapsto a b`. -/
noncomputable def mulUnop' : A ⊗[R] Aᵐᵒᵖ →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ
    TensorProduct.map LinearMap.id (MulOpposite.opLinearEquiv R).symm.toLinearMap

/-- {name}`TauCeti.LinearMap.mulUnop'` on elementary tensors. -/
@[simp]
theorem mulUnop'_tmul (a : A) (b : Aᵐᵒᵖ) : mulUnop' R A (a ⊗ₜ b) = a * b.unop :=
  (rfl)

end LinearMap

namespace Algebra

/-- Left multiplication by {lean}`a` in an {lean}`R`-algebra, as {name}`Algebra.lsmul`, is
{lean}`LinearMap.mulLeft R a`. This converts, for instance, a commutator with
{lean}`Algebra.lsmul R R A a` into one with {lean}`LinearMap.mulLeft R a`. -/
theorem lsmul_eq_mulLeft {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (a : A) : Algebra.lsmul R R A a = LinearMap.mulLeft R a :=
  LinearMap.ext fun x ↦ smul_eq_mul a x

/-- Right multiplication by a scalar {lean}`algebraMap R A r` is the scalar action of {lean}`r`. -/
theorem mulRight_algebraMap {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (r : R) :
    LinearMap.mulRight R (algebraMap R A r) = r • LinearMap.id := by
  ext
  simp [Algebra.commutes, Algebra.smul_def]

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Left multiplication $`L_a` is the action of $`a` on {lean}`A` regarded as a module over itself.
-/
theorem lmul_eq_lsmul : Algebra.lmul R A = Algebra.lsmul R R A := by
  ext a z
  rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', Algebra.lsmul_apply, smul_eq_mul]

end Algebra

end TauCeti
