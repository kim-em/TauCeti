/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.RingTheory.Kaehler.DualDerivation
import TauCeti.Algebra.MvPolynomial.PDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinate expansion of Kähler differentials for multivariate polynomials

This file records the coordinate expansion of {name}`KaehlerDifferential.D` applied to a
multivariate polynomial $`p` over $`R` in variables $`\sigma`, as a
finite sum over {name}`MvPolynomial.vars` of $`p` (valid for arbitrary, possibly infinite variable
sets $`\sigma`), the special case {forward_lean}`D = KaehlerDifferential.D` of
{name}`MvPolynomial.derivation_apply_eq_sum_vars`, together with its specialization to a
{forward_lean}`[Fintype σ]` sum, mirroring {name}`KaehlerDifferential.polynomial_D_apply`. The
derivations dual to the basis $`d(X(i))` of the Kähler differentials are the partial derivatives.

## Main results

* {forward}`KaehlerDifferential.mvPolynomial_D_apply_eq_sum_vars`:
  $`D(R, \operatorname{MvPolynomial}(\sigma, R), p) = \sum_{i \in \operatorname{vars}(p)} \operatorname{pderiv}(i, p) \cdot D(R, \operatorname{MvPolynomial}(\sigma, R), X(i))`.
* {forward}`KaehlerDifferential.mvPolynomial_D_apply`: the corresponding sum over $`i : \sigma` when
  {forward_lean}`[Fintype σ]`.
* {forward}`KaehlerDifferential.dualDerivation_mvPolynomialBasis`: the derivation dual to $`d(X(i))`
  is {name}`MvPolynomial.pderiv` $`i`.
-/

public section

namespace KaehlerDifferential

variable {R σ : Type*} [CommRing R]

/-- Over a multivariate polynomial ring {lean}`MvPolynomial σ R` (with {lean}`σ` possibly infinite),
the universal Kähler differential of {lean}`p` is the finite sum over {lean}`p.vars` of its formal
partial derivatives times $`D(X(i))`. -/
theorem mvPolynomial_D_apply_eq_sum_vars (p : MvPolynomial σ R) :
    KaehlerDifferential.D R (MvPolynomial σ R) p =
      ∑ i ∈ p.vars,
        MvPolynomial.pderiv i p •
          KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i) :=
  MvPolynomial.derivation_apply_eq_sum_vars _ p

/-- Over a multivariate polynomial ring on a finite variable set {lean}`σ`, the universal Kähler
differential of {lean}`p` is
{lean}`∑ i : σ, MvPolynomial.pderiv i p • KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i)`.
-/
theorem mvPolynomial_D_apply [Fintype σ] (p : MvPolynomial σ R) :
    KaehlerDifferential.D R (MvPolynomial σ R) p =
      ∑ i : σ,
        MvPolynomial.pderiv i p •
          KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i) := by
  classical
  rw [mvPolynomial_D_apply_eq_sum_vars]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, zero_smul]

/-- The derivations dual to the basis $`d(X(i))` of the Kähler differentials of a polynomial ring
are the partial derivatives. -/
@[simp]
theorem dualDerivation_mvPolynomialBasis (i : σ) :
    (mvPolynomialBasis R σ).dualDerivation i = MvPolynomial.pderiv i :=
  Derivation.ext fun p ↦ by
    rw [Module.Basis.dualDerivation_apply, mvPolynomialBasis_repr_apply]

end KaehlerDifferential
