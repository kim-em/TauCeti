/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of two variables as monomials

A product $`X_i X_j` of two variables is the monomial with coefficient $`1` and exponent
$`e_i + e_j`. This is the form in which quadratic binomials $`X_i X_j - X_k X_l` appear as the
binomials $`X^u - X^v` of toric ideals and of the SAGBI criterion.

## Main results

* {forward}`MvPolynomial.X_mul_X_eq_monomial`: $`X_i(X_j) = \operatorname{monomial}(e_i + e_j, 1)`.
-/

public section

namespace MvPolynomial

/-- A product of two variables is the monomial with exponent $`e_i + e_j`. -/
theorem X_mul_X_eq_monomial {σ R : Type*} [CommSemiring R] (i j : σ) :
    (X i * X j : MvPolynomial σ R) = monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

end MvPolynomial
