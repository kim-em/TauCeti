/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.PolynomialAlgebra
import TauCeti.RingTheory.Derivation.BaseChange
import TauCeti.RingTheory.Derivation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficientwise derivation on polynomials over a commutative semiring

Any $`R`-derivation $`D` (a term of {name}`Derivation` $`R` $`A` $`A`) on a commutative $`R`-algebra
$`A` acts coefficientwise on the polynomial ring $`A[X]`, giving
{forward}`Derivation.mapCoeffsToPolynomial` of $`D`, a term of {name}`Derivation` $`R` $`A[X]`
$`A[X]`.

Over commutative rings, Mathlib defines {name}`Derivation.mapCoeffs`, a term of {name}`Derivation`
$`R` $`A[X]` ({name}`PolynomialModule` $`A` $`M`). This file constructs
{forward}`Derivation.mapCoeffsToPolynomial` over any commutative semiring $`R` and $`A` (without
subtraction) by transporting {name}`Derivation.baseChange` of $`D` to $`R[X]` along the $`R`-algebra
isomorphisms $`R[X] \otimes_R A \simeq A \otimes_R R[X] \simeq A[X]`, and records the comparison
theorem {forward}`Derivation.mapCoeffsToPolynomial_eq_equivPolynomialSelf_compDer` identifying it
with {name}`LinearMap.compDer` of {name}`PolynomialModule.equivPolynomialSelf` applied to
{name}`Derivation.mapCoeffs` $`D` when $`R` and $`A` are commutative rings.

## Main declarations

* {forward}`Derivation.mapCoeffsToPolynomial`: the $`R`-derivation on $`A[X]` applying $`D`
  coefficientwise.
* {forward}`Derivation.mapCoeffsToPolynomial_monomial`:
  $`\operatorname{mapCoeffsToPolynomial}(D)(\operatorname{monomial}(n, a)) = \operatorname{monomial}(n, D(a))`.
* {forward}`Derivation.coeff_mapCoeffsToPolynomial`:
  $`\operatorname{coeff}(\operatorname{mapCoeffsToPolynomial}(D)(f), k) = D(\operatorname{coeff}(f, k))`.
* {forward}`Derivation.mapCoeffsToPolynomial_eq_equivPolynomialSelf_compDer`: comparison with
  Mathlib's {name}`Derivation.mapCoeffs` over commutative rings.
-/

public section

namespace Derivation

open Polynomial

section CommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The {lean}`R`-derivation on $`A[X]` obtained by applying {lean}`D : Derivation R A A`
coefficientwise. Defined by transporting the scalar extension {lean}`D.baseChange R[X]` along the
$`R`-algebra isomorphisms $`R[X] \otimes_R A \simeq A \otimes_R R[X] \simeq A[X]`; this is the
semiring analogue of Mathlib's {name}`Derivation.mapCoeffs` with target $`A[X]`. -/
noncomputable def mapCoeffsToPolynomial (D : Derivation R A A) : Derivation R A[X] A[X] :=
  ((D.baseChange R[X]).restrictScalars R).conjAlgEquiv
    ((Algebra.TensorProduct.comm R R[X] A).trans (polyEquivTensor R A).symm)

/-- Applying {lean}`D.mapCoeffsToPolynomial` to a monomial differentiates its coefficient. -/
@[simp]
theorem mapCoeffsToPolynomial_monomial (D : Derivation R A A) (n : ℕ) (a : A) :
    D.mapCoeffsToPolynomial (monomial n a) = monomial n (D a) := by
  simp [mapCoeffsToPolynomial, ← C_mul_X_pow_eq_monomial, Algebra.smul_def]

/-- Applying {lean}`D.mapCoeffsToPolynomial` to a constant polynomial {lean}`C a` gives
{lean}`C (D a)`. -/
@[simp]
theorem mapCoeffsToPolynomial_C (D : Derivation R A A) (a : A) :
    D.mapCoeffsToPolynomial (C a) = C (D a) := by
  simp [← monomial_zero_left]

/-- {lean}`D.mapCoeffsToPolynomial` kills the indeterminate {name}`X`. -/
@[simp]
theorem mapCoeffsToPolynomial_X (D : Derivation R A A) :
    D.mapCoeffsToPolynomial (X : A[X]) = 0 := by
  simp [← monomial_one_one_eq_X]

/-- Each coefficient of {lean}`D.mapCoeffsToPolynomial f` is {lean}`D` applied to the corresponding
coefficient of {lean}`f`. -/
@[simp]
theorem coeff_mapCoeffsToPolynomial (D : Derivation R A A) (f : A[X]) (k : ℕ) :
    (D.mapCoeffsToPolynomial f).coeff k = D (f.coeff k) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp only [mapCoeffsToPolynomial_monomial, coeff_monomial, Finsupp.single_apply]
    split_ifs <;> simp

end CommSemiring

section CommRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Over commutative rings, {lean}`D.mapCoeffsToPolynomial` agrees with Mathlib's coefficientwise
derivation {lean}`D.mapCoeffs` transported to $`A[X]` via
{name}`PolynomialModule.equivPolynomialSelf`. -/
theorem mapCoeffsToPolynomial_eq_equivPolynomialSelf_compDer (D : Derivation R A A) :
    D.mapCoeffsToPolynomial =
      PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs := by
  ext f k
  simp [PolynomialModule.equivPolynomialSelf]

end CommRing

end Derivation
