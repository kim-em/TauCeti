/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial variables in the multiplicative monoid algebra

The polynomial ring $`A[\sigma]` is the additive monoid algebra of the monomials
{forward_lean}`σ →₀ ℕ`, and Mathlib's {name}`AddMonoidAlgebra.toMultiplicativeAlgEquiv` reads it as
the monoid algebra of {forward_lean}`Multiplicative (σ →₀ ℕ)`. Under this equivalence the variable
$`x_i` is the basis element at the monomial $`x_i`
({forward}`MvPolynomial.toMultiplicativeAlgEquiv_X`), and likewise for the variable of $`A[X]`
({forward}`Polynomial.toMultiplicativeAlgEquiv_X`).
-/

public section

namespace MvPolynomial

variable {R A σ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Read in the monoid algebra of the monomials, the variable $`x_i` is the basis element at the
monomial $`x_i`. -/
@[simp]
theorem toMultiplicativeAlgEquiv_X (i : σ) :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv R A (σ →₀ ℕ) (X i) =
      MonoidAlgebra.single (.ofAdd (Finsupp.single i 1)) 1 := by
  rw [X, ← single_eq_monomial, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]

end MvPolynomial

namespace Polynomial

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Read in the monoid algebra of the powers of one letter, the variable {name}`X` is the basis
element at the letter. -/
@[simp]
theorem toMultiplicativeAlgEquiv_X :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv R A ℕ (X : A[X]) =
      MonoidAlgebra.single (.ofAdd 1) 1 := by
  rw [X, ← single_eq_monomial, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]

end Polynomial
