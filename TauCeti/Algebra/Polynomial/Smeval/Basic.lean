/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Smeval
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar-multiple polynomial evaluation in an opposite monoid

{name}`Polynomial.smeval` evaluates a polynomial at an element of an additive commutative monoid
with natural number powers and an action of the coefficient semiring. All three of those structures
are inherited by the opposite monoid, and {name}`MulOpposite.unop` respects each of them, so
evaluation commutes with {name}`MulOpposite.unop`.

This is what transports a statement proved through an antihomomorphism -- a homomorphism to the
opposite ring -- back to the ring itself, in the situation where only powers of a single element
occur and multiplication is therefore never actually reversed. The antipode of a universal
enveloping algebra applied to a generalized binomial coefficient is such a situation, since
{name (scope := "Mathlib.RingTheory.Binomial")}`Ring.choose` is a rational multiple of the value of
{name (scope := "Mathlib.RingTheory.Polynomial.Pochhammer")}`descPochhammer` at one element.

## Main results

* {forward}`Polynomial.unop_smeval`: {name}`MulOpposite.unop` commutes with
  {name}`Polynomial.smeval`.
-/

public section

namespace Polynomial

/-- Evaluating a polynomial at an element of an opposite monoid and then taking
{name}`MulOpposite.unop` is the same as evaluating at the {name}`MulOpposite.unop` of that element.
-/
@[simp]
theorem unop_smeval {R A : Type*} [Semiring R] [Monoid A] [AddCommMonoid A]
    [MulActionWithZero R A] (p : R[X]) (a : Aᵐᵒᵖ) :
    (p.smeval a).unop = p.smeval a.unop := by
  simp [smeval_eq_sum, sum_def, Polynomial.smul_pow]

end Polynomial
