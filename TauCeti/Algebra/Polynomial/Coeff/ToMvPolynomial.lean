/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient vectors under variable embeddings

The embedding {name}`Polynomial.toMvPolynomial` $`i` reindexes the native coefficient vector by
sending an exponent $`n` to the multivariate exponent {name}`Finsupp.single` applied to $`i` and
$`n`. This description lets coefficient constructions commute with placement in one coordinate. In
particular, the partial degree of the placed polynomial in $`X_i` is its natural degree, and its
exponents are the {name}`Finsupp.single` applied to $`i` and $`n` with $`n` an exponent of $`p`
({forward}`Polynomial.mem_support_toMvPolynomial`). The rewrite
{forward}`Polynomial.aeval_X_eq_toMvPolynomial` turns evaluation at a variable $`X_i` into this
placement.
-/

public section

namespace Polynomial

variable {R σ : Type*} [CommSemiring R]

/-- Evaluating a polynomial at the variable $`X_i` places it in the coordinate $`X_i`. -/
theorem aeval_X_eq_toMvPolynomial (p : Polynomial R) (i : σ) :
    aeval (MvPolynomial.X i) p = p.toMvPolynomial i :=
  rfl

/-- Placement in one coordinate reindexes the native coefficient vector by the
corresponding single-coordinate exponent embedding. -/
theorem coeff_toMvPolynomial_eq_embDomain (p : Polynomial R) (i : σ) :
    AddMonoidAlgebra.coeff (p.toMvPolynomial i) =
      p.coeff.embDomain ⟨Finsupp.single i, Finsupp.single_injective i⟩ := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [_root_.map_add, AddMonoidAlgebra.coeff_add, Finsupp.embDomain_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.coeff_monomial, Finsupp.embDomain_single]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.C_mul_X_pow_eq_monomial,
      ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single]

/-- Placement in the coordinate $`X_i` turns the natural degree into the partial degree in $`X_i`.
-/
@[simp]
theorem degreeOf_toMvPolynomial (p : Polynomial R) (i : σ) :
    (p.toMvPolynomial i).degreeOf i = p.natDegree := by
  -- The exponents of the placed polynomial are the `Finsupp.single i n` with `n ∈ p.support`.
  rw [MvPolynomial.degreeOf_eq_sup, ← MvPolynomial.finsupp_support_eq_support,
    coeff_toMvPolynomial_eq_embDomain, Finsupp.support_embDomain, Finset.sup_map]
  -- Their `i`-th entries are the exponents `n`, whose supremum is the natural degree.
  rw [← supDegree_eq_natDegree, AddMonoidAlgebra.supDegree]
  exact Finset.sup_congr rfl fun _ _ ↦ Finsupp.single_eq_same

/-- The coefficient of $`X_i^n` in the placed polynomial is the {lean}`n`-th coefficient. -/
@[simp]
theorem coeff_toMvPolynomial_single (p : Polynomial R) (i : σ) (n : ℕ) :
    (p.toMvPolynomial i).coeff (Finsupp.single i n) = p.coeff n := by
  rw [coeff_toMvPolynomial_eq_embDomain]
  exact Finsupp.embDomain_apply_self _ _ _

/-- The exponents of the placed polynomial are the {name}`Finsupp.single` applied to $`i` and $`n`
with $`n` an exponent of {lean}`p`. -/
theorem support_toMvPolynomial (p : Polynomial R) (i : σ) :
    (p.toMvPolynomial i).support =
      p.support.map ⟨Finsupp.single i, Finsupp.single_injective i⟩ := by
  rw [← MvPolynomial.finsupp_support_eq_support, coeff_toMvPolynomial_eq_embDomain,
    Finsupp.support_embDomain, Polynomial.support]

/-- An exponent of the placed polynomial is {name}`Finsupp.single` applied to {lean}`i` and $`e` for
an exponent $`e` of {lean}`p`.
-/
theorem mem_support_toMvPolynomial {p : Polynomial R} {i : σ} {c : σ →₀ ℕ} :
    c ∈ (p.toMvPolynomial i).support ↔ ∃ e ∈ p.support, Finsupp.single i e = c := by
  simp only [support_toMvPolynomial, Finset.mem_map, Function.Embedding.coeFn_mk]

end Polynomial
