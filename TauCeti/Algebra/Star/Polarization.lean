/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Polarization for the products $`\operatorname{star}(u) \cdot x \cdot c`

In a complex star algebra, the "sesquilinear" product
$`(u, c) \mapsto \operatorname{star}(u) \cdot x \cdot c` is recovered from its values on the
diagonal: $`4 \cdot (\operatorname{star}(u) \cdot x \cdot c)` is the sum over $`k` of
$`I^k \cdot (\operatorname{star}(c + I^k \cdot u) \cdot x \cdot (c + I^k \cdot u))`. This lets a
statement about all products $`\operatorname{star}(b) \cdot x \cdot b` be upgraded to one about all
products $`b \cdot x \cdot c`. On the diagonal, a complex scalar comes out of
$`\operatorname{star}(c \cdot x) \cdot (c \cdot x)` as $`\|c\|^2`, and in any star ring the products
$`\operatorname{star}(x) \cdot x` satisfy the parallelogram identity.

## Main results

* {forward}`TauCeti.star_mul_mul_polarization`: the polarization identity for
  $`\operatorname{star}(u) \cdot x \cdot c`.
* {forward}`TauCeti.star_mul_polarization`, {forward}`TauCeti.mul_star_polarization`: the
  polarization identities for $`\operatorname{star}(u) \cdot c` and
  $`c \cdot \operatorname{star}(u)`.
* {forward}`TauCeti.star_smul_mul_smul`:
  $`\operatorname{star}(c \cdot x) \cdot (c \cdot x) = \|c\|^2 \cdot (\operatorname{star}(x) \cdot x)`.
* {forward}`TauCeti.star_add_mul_add_add_star_sub_mul_sub`: the parallelogram identity
  $`\operatorname{star}(x + y) \cdot (x + y) + \operatorname{star}(x - y) \cdot (x - y) = 2 \cdot (\operatorname{star}(x) \cdot x + \operatorname{star}(y) \cdot y)`.
-/

public section

namespace TauCeti

/-- The parallelogram identity for the products {lean}`star x * x` in a star ring. -/
theorem star_add_mul_add_add_star_sub_mul_sub {R : Type*} [NonUnitalNonAssocRing R] [StarRing R]
    (x y : R) :
    star (x + y) * (x + y) + star (x - y) * (x - y) = 2 • (star x * x + star y * y) := by
  simp only [star_add, star_sub, add_mul, sub_mul, mul_add, mul_sub]
  abel

variable {A : Type*} [NonUnitalNonAssocRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- Polarization: {lean}`4 • (star u * x * c)` is the sum over $`k` of
$`I^k \cdot (\operatorname{star}(c + I^k \cdot u) \cdot x \cdot (c + I^k \cdot u))`. -/
theorem star_mul_mul_polarization (u x c : A) :
    (4 : ℂ) • (star u * x * c) =
      star (c + u) * x * (c + u) + Complex.I • (star (c + Complex.I • u) * x *
        (c + Complex.I • u)) - star (c - u) * x * (c - u) -
        Complex.I • (star (c - Complex.I • u) * x * (c - Complex.I • u)) := by
  simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I, add_mul, sub_mul,
    mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, neg_smul,
    neg_mul, smul_neg, Complex.I_mul_I]
  module

/-- Polarization without a middle factor: {lean}`4 • (star u * c)` is the sum over $`k` of
$`I^k \cdot (\operatorname{star}(c + I^k \cdot u) \cdot (c + I^k \cdot u))`. -/
theorem star_mul_polarization (u c : A) :
    (4 : ℂ) • (star u * c) =
      star (c + u) * (c + u) + Complex.I • (star (c + Complex.I • u) * (c + Complex.I • u)) -
        star (c - u) * (c - u) - Complex.I • (star (c - Complex.I • u) * (c - Complex.I • u)) := by
  simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I, add_mul, sub_mul,
    mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, neg_smul,
    neg_mul, smul_neg, Complex.I_mul_I]
  module

/-- Polarization for the products {lean}`c * star u`: {lean}`4 • (c * star u)` is the sum over $`k`
of $`I^k \cdot ((c + I^k \cdot u) \cdot \operatorname{star}(c + I^k \cdot u))`. -/
theorem mul_star_polarization (u c : A) :
    (4 : ℂ) • (c * star u) =
      (c + u) * star (c + u) + Complex.I • ((c + Complex.I • u) * star (c + Complex.I • u)) -
        (c - u) * star (c - u) - Complex.I • ((c - Complex.I • u) * star (c - Complex.I • u)) := by
  simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I, add_mul, sub_mul,
    mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, neg_smul,
    mul_neg, smul_neg, Complex.I_mul_I]
  module

/-- A complex scalar comes out of {lean}`star (c • x) * (c • x)` as $`\|c\|^2`. -/
theorem star_smul_mul_smul (c : ℂ) (x : A) :
    star (c • x) * (c • x) = (‖c‖ ^ 2 : ℝ) • (star x * x) := by
  simp [star_smul, smul_mul_smul_comm, Complex.conj_mul', ← Complex.coe_smul]

end TauCeti
