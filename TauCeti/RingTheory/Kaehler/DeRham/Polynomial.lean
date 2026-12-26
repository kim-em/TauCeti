/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import TauCeti.RingTheory.Kaehler.MvPolynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic de Rham coordinate formulas over multivariate polynomial algebras

Over a multivariate polynomial ring $`\operatorname{MvPolynomial}(\sigma, R)` (for an arbitrary,
possibly infinite variable set $`\sigma`), the universal Kähler differential
$`D(R, \operatorname{MvPolynomial}(\sigma, R), p)` expands in terms of formal partial derivatives
({name}`KaehlerDifferential.mvPolynomial_D_apply_eq_sum_vars`). This file transfers those coordinate
formulas to the algebraic exterior derivative {name}`TauCeti.KaehlerDeRham.extDeriv` on
$`\operatorname{ExteriorAlgebra}(\operatorname{MvPolynomial}(\sigma, R), \Omega[\operatorname{MvPolynomial}(\sigma, R)/R])`.
It also records the monomial $`R`-basis of that exterior algebra.

## Main definitions

* {forward}`TauCeti.KaehlerDeRham.mvPolynomialFormBasis`: for a linearly ordered $`\sigma`, the
  $`R`-basis of monomial forms $`X^a \bullet dX_{s_1} \wedge \cdots \wedge dX_{s_k}`, indexed by
  {forward_lean}`(σ →₀ ℕ) × Finset σ`.

## Main results

* {forward}`TauCeti.KaehlerDeRham.extDeriv_algebraMap_mvPolynomial_eq_sum_vars`:
  $`d p = \sum_{i \in \operatorname{vars}(p)} \operatorname{pderiv}(i, p) \bullet \iota(D(X(i)))`
  for arbitrary $`\sigma`.
* {forward}`TauCeti.KaehlerDeRham.extDeriv_algebraMap_mvPolynomial`:
  $`d p = \sum_{i : \sigma} \operatorname{pderiv}(i, p) \bullet \iota(D(X(i)))` when
  {forward_lean}`[Fintype σ]`.
* {forward}`TauCeti.KaehlerDeRham.extDeriv_smul_eq_sum_vars_of_extDeriv_eq_zero`: for any closed
  form $`x` ($`\operatorname{extDeriv}(R, \operatorname{MvPolynomial}(\sigma, R), x) = 0`),
  $`d(p \bullet x) = \sum_{j \in \operatorname{vars}(p)} \operatorname{pderiv}(j, p) \bullet (\iota(D(X(j))) * x)`.
-/

public section

namespace TauCeti.KaehlerDeRham

variable {R σ : Type*} [CommRing R]

/-- Over a multivariate polynomial ring {lean}`MvPolynomial σ R` (with {lean}`σ` possibly infinite),
the algebraic exterior derivative of a polynomial {lean}`p` is the finite sum over {lean}`p.vars` of
its formal partial derivatives wedged with the coordinate differentials $`D(X(i))`. -/
theorem extDeriv_algebraMap_mvPolynomial_eq_sum_vars (p : MvPolynomial σ R) :
    extDeriv R (MvPolynomial σ R)
        (algebraMap (MvPolynomial σ R) (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R])
          p) =
      ∑ i ∈ p.vars,
        MvPolynomial.pderiv i p •
          ExteriorAlgebra.ι (MvPolynomial σ R)
            (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i)) := by
  rw [extDeriv_algebraMap, KaehlerDifferential.mvPolynomial_D_apply_eq_sum_vars, map_sum]
  simp only [LinearMap.map_smul]

/-- Over a multivariate polynomial ring on a finite variable set {lean}`σ`, the exterior derivative
of {lean}`p` is $`\sum_{i : \sigma} \operatorname{pderiv}(i, p) \bullet \iota(D(X(i)))`. -/
theorem extDeriv_algebraMap_mvPolynomial [Fintype σ] (p : MvPolynomial σ R) :
    extDeriv R (MvPolynomial σ R)
        (algebraMap (MvPolynomial σ R) (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R])
          p) =
      ∑ i : σ,
        MvPolynomial.pderiv i p •
          ExteriorAlgebra.ι (MvPolynomial σ R)
            (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i)) := by
  rw [extDeriv_algebraMap, KaehlerDifferential.mvPolynomial_D_apply, map_sum]
  simp only [LinearMap.map_smul]

/-- Coordinate formula for {name}`extDeriv` on $`p \cdot x` for any closed form {lean}`x`
({lean}`extDeriv R (MvPolynomial σ R) x = 0`) over {lean}`MvPolynomial σ R`, valid without
finiteness hypotheses on {lean}`σ`. -/
theorem extDeriv_smul_eq_sum_vars_of_extDeriv_eq_zero (p : MvPolynomial σ R)
    {x : ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]}
    (hx : extDeriv R (MvPolynomial σ R) x = 0) :
    extDeriv R (MvPolynomial σ R) (p • x) =
      ∑ j ∈ p.vars,
        MvPolynomial.pderiv j p •
          (ExteriorAlgebra.ι (MvPolynomial σ R)
              (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X j)) * x) := by
  rw [extDeriv_smul, hx, smul_zero, add_zero, ← extDeriv_algebraMap,
    extDeriv_algebraMap_mvPolynomial_eq_sum_vars, Finset.sum_mul]
  simp only [smul_mul_assoc]

variable (R σ) [LinearOrder σ]

/-- The monomial {lean}`R`-basis of the de Rham complex of {lean}`MvPolynomial σ R`: the basis
vector of index $`(a, s)` is the monomial form
$`X^a \bullet dX_{s_1} \wedge \cdots \wedge dX_{s_k}`, where $`s = \{s_1 < \cdots < s_k\}`. -/
noncomputable def mvPolynomialFormBasis :
    Module.Basis ((σ →₀ ℕ) × Finset σ) R
      (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]) :=
  (MvPolynomial.basisMonomials σ R).smulTower
    (KaehlerDifferential.mvPolynomialBasis R σ).ExteriorAlgebra

variable {R σ}

/-- The basis vector of {name}`mvPolynomialFormBasis` of index $`(a, s)` is
$`X^a \bullet dX_{s_1} \wedge \cdots \wedge dX_{s_k}`, with
$`dX_{s_1} \wedge \cdots \wedge dX_{s_k}` the exterior basis vector of $`s`. -/
@[simp]
theorem mvPolynomialFormBasis_apply (x : (σ →₀ ℕ) × Finset σ) :
    mvPolynomialFormBasis R σ x = MvPolynomial.monomial x.1 (1 : R) •
      (KaehlerDifferential.mvPolynomialBasis R σ).ExteriorAlgebra x.2 := by
  rw [mvPolynomialFormBasis, Module.Basis.smulTower_apply, MvPolynomial.coe_basisMonomials]

end TauCeti.KaehlerDeRham
