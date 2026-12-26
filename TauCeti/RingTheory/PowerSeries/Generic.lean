/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The generic power series with constant coefficient one

The generic series $`1 + \sum_r X(x(r))\, t^{r+1}` has variables as its coefficients of positive
degree, so every power series with constant coefficient $`1` is a specialization of it. An identity
between operations on such series that commute with changes of coefficients can therefore be checked
on generic series.

The variables are chosen by a map $`x : \mathbb{N} \to \sigma`, so that several generic series with
independent coefficients can be formed over one polynomial ring.

## Main definitions

* {forward}`PowerSeries.genericSeries` of $`\sigma`, $`R` and $`x`: the series
  $`1 + \sum_r X(x(r))\, t^{r+1}` over $`\operatorname{MvPolynomial}(\sigma, R)`.

## Main results

* {forward}`PowerSeries.map_genericSeries`: a ring homomorphism with the prescribed values at the
  variables maps the generic series to a given series with constant coefficient $`1`.
-/

public section

namespace PowerSeries

variable {σ R S : Type*} [CommSemiring R] [Semiring S]

/-- The generic series $`1 + \sum_r X(x(r))\, t^{r+1}` over {lean}`MvPolynomial σ R`: its constant
coefficient is $`1`, and its coefficients of positive degree are the variables chosen by {lean}`x`.
-/
noncomputable def genericSeries (σ R : Type*) [CommSemiring R] (x : ℕ → σ) :
    (MvPolynomial σ R)⟦X⟧ :=
  mk fun k => if k = 0 then 1 else MvPolynomial.X (x (k - 1))

@[simp]
theorem constantCoeff_genericSeries (x : ℕ → σ) : constantCoeff (genericSeries σ R x) = 1 := by
  simp [genericSeries]

@[simp]
theorem coeff_succ_genericSeries (x : ℕ → σ) (r : ℕ) :
    coeff (r + 1) (genericSeries σ R x) = MvPolynomial.X (x r) := by
  simp [genericSeries]

/-- *Specialization of the generic series*: a ring homomorphism that takes the variables
{name}`MvPolynomial.X` of $`x(r)` to the coefficients of positive degree of a series {lean}`f` with
constant coefficient $`1` maps the generic series to {lean}`f`. -/
theorem map_genericSeries {F : Type*} [FunLike F (MvPolynomial σ R) S]
    [RingHomClass F (MvPolynomial σ R) S] (φ : F) (x : ℕ → σ) {f : S⟦X⟧}
    (hf : constantCoeff f = 1) (h : ∀ r, φ (MvPolynomial.X (x r)) = coeff (r + 1) f) :
    map (φ : MvPolynomial σ R →+* S) (genericSeries σ R x) = f := by
  ext (_ | k) <;> simp [hf, h]

end PowerSeries
