/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.MvPolynomial.Monad
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating a polynomial in a multivariate polynomial

A one-variable polynomial $`r : K[X]` can be applied to a multivariate polynomial $`p` with
{name}`Polynomial.aeval`, as $`\operatorname{aeval}(p, r)`. Evaluating the result at $`f` is $`r`
evaluated at the value of $`p` at $`f`.

Conversely, a polynomial $`Q(y; T)` with coefficients in $`R[y_1, \ldots, y_e]` can be evaluated
at $`y = L` for multivariate polynomials $`L_i` and $`T = x_j`. Evaluating the result at a point
$`a` is $`Q` evaluated at $`y = L(a)` and $`T = a_j`.

## Main results

* {forward}`MvPolynomial.eval_polynomial_aeval`:
  $`\operatorname{eval}(f, \operatorname{aeval}(p, r)) = r(\operatorname{eval}(f, p))`.
* {forward}`MvPolynomial.aeval_polynomial_eval₂_X`: $`Q(L; x_j)` evaluated at $`a` is
  $`Q(L(a); a_j)`.
* {forward}`MvPolynomial.map_polynomial_eval₂_C_X`: mapping coefficients commutes with evaluation at
  a variable.
* {forward}`Polynomial.map_aeval_ne_zero`: a polynomial whose leading coefficient is a constant $`c`
  stays nonzero after evaluating its coefficients at a point where $`c` is nonzero.
-/

public section

namespace MvPolynomial

variable {K σ : Type*} [CommSemiring K]

/-- Evaluating a one-variable polynomial {lean}`r` applied to a multivariate polynomial {lean}`p` is
{lean}`r` evaluated at the value of {lean}`p`. -/
@[simp] theorem eval_polynomial_aeval (f : σ → K) (p : MvPolynomial σ K)
    (r : Polynomial K) : eval f (Polynomial.aeval p r) = r.eval (eval f p) := by
  rw [← aeval_eq_eval, ← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]

/-- Evaluating $`Q(L; x_j)` at a point {lean}`a` evaluates the polynomial $`Q(y; T)` at
$`y = L(a)` and $`T = a_j`. -/
theorem aeval_polynomial_eval₂_X {R σ τ S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (L : σ → MvPolynomial τ R) (Q : Polynomial (MvPolynomial σ R)) (j : τ)
    (a : τ → S) :
    aeval a (Q.eval₂ (aeval L).toRingHom (X j)) =
      (Q.map (aeval fun i ↦ aeval a (L i)).toRingHom).eval (a j) := by
  simpa [Polynomial.eval_map, ← comp_aeval, AlgHom.comp_toRingHom] using
    Polynomial.hom_eval₂ Q (aeval L).toRingHom (aeval a).toRingHom (X j)

/-- Mapping coefficients commutes with evaluating a polynomial at a multivariate variable. -/
@[simp]
theorem map_polynomial_eval₂_C_X {A B σ : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (i : σ) (p : Polynomial A) :
    map φ (p.eval₂ C (X i)) = (p.map φ).eval₂ C (X i) := by
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_X, map_comp_C]

end MvPolynomial

namespace Polynomial

/-- A polynomial over $`R[\sigma]` whose leading coefficient is a constant {lean}`c` stays nonzero
after evaluating its coefficients at a point {lean}`b` of an {lean}`R`-algebra in which {lean}`c` is
nonzero. -/
theorem map_aeval_ne_zero {R σ S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {Q : Polynomial (MvPolynomial σ R)} {c : R} (hQ : Q.leadingCoeff = MvPolynomial.C c)
    (b : σ → S) (hc : algebraMap R S c ≠ 0) : Q.map (MvPolynomial.aeval b).toRingHom ≠ 0 := by
  intro h0
  have h := congrArg (fun q ↦ q.coeff Q.natDegree) h0
  rw [coeff_map, coeff_natDegree, hQ, coeff_zero] at h
  exact hc (by simpa using h)

end Polynomial
