/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.Order.Filter.Germ.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial relations on germs of functions of several variables

Polynomials in the coordinates act on germs of functions $`f : (\sigma \to R) \to R` along a filter
$`l` as polynomial functions: $`p`, a multivariate polynomial in variables indexed by $`\sigma` over
$`R`, acts as the germ of $`y \mapsto p(y)`, evaluated by {name}`MvPolynomial.eval`.
This algebra structure ({forward}`Filter.Germ.mvPolynomialAlgebra`) is not an instance; activate it
locally with {lit}`attribute [local instance] Filter.Germ.mvPolynomialAlgebra`.

With this structure, a polynomial $`P \in \operatorname{MvPolynomial}(\sigma, R)[X]` evaluated at
the germ of $`f` is the germ of $`y \mapsto P(y, f(y))` ({forward}`Filter.Germ.aeval_coe`).
Consequently the germ of $`f` is algebraic over the coordinate polynomials exactly when $`f`
satisfies a nonzero polynomial relation $`P(y, f(y)) = 0` eventually along $`l`
({forward}`Filter.Germ.isAlgebraic_coe_iff`). This turns closure properties of functions satisfying
polynomial relations, such as Nash germs, into Mathlib's closure properties of algebraic elements.

## Main declarations

* {forward}`Filter.Germ.mvPolynomialAlgebra`: coordinate polynomials acting on germs as polynomial
  functions.
* {forward}`Filter.Germ.aeval_coe`: evaluating a polynomial relation at the germ of a function.
* {forward}`Filter.Germ.isAlgebraic_coe_iff`: algebraic germs are germs of functions satisfying a
  nonzero polynomial relation.
-/

public section

open Polynomial

namespace Filter.Germ

variable {σ R : Type*}

/-- Polynomials in the coordinates act on germs along {lean}`l` of functions $`(\sigma \to R) \to R`
as polynomial functions: $`p` acts as the germ of $`y \mapsto p(y)`, evaluated by
{name}`MvPolynomial.eval`. -/
@[instance_reducible]
noncomputable def mvPolynomialAlgebra [CommSemiring R] (l : Filter (σ → R)) :
    Algebra (MvPolynomial σ R) (Germ l R) :=
  ((coeRingHom l).comp (RingHom.pi fun y ↦ MvPolynomial.eval y)).toAlgebra

attribute [local instance] mvPolynomialAlgebra

/-- A coordinate polynomial acts on germs as the germ of its polynomial function. -/
theorem mvPolynomialAlgebra_algebraMap_apply [CommSemiring R] (l : Filter (σ → R))
    (p : MvPolynomial σ R) :
    algebraMap (MvPolynomial σ R) (Germ l R) p =
      ((fun y ↦ MvPolynomial.eval y p : (σ → R) → R) : Germ l R) := by
  rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, coe_coeRingHom]
  congr 1 with y

/-- Evaluating {lean}`P : (MvPolynomial σ R)[X]` at the germ of {lean}`f` gives the germ of
$`y \mapsto P(y, f(y))`, where $`P(\cdot, \cdot)` is
{lean}`fun y t ↦ (P.map (MvPolynomial.eval y)).eval t`. -/
theorem aeval_coe [CommSemiring R] {l : Filter (σ → R)} (P : (MvPolynomial σ R)[X])
    (f : (σ → R) → R) :
    aeval (f : Germ l R) P =
      ((fun y ↦ (P.map (MvPolynomial.eval y)).eval (f y) : (σ → R) → R) : Germ l R) := by
  rw [aeval_def, RingHom.algebraMap_toAlgebra, eval₂_coeRingHom_comp_coe]
  -- The remaining coefficient ring homomorphisms agree because evaluating the `y`-th coordinate of
  -- `RingHom.pi fun y ↦ MvPolynomial.eval y` is `MvPolynomial.eval y`, by definition.
  rfl

/-- The germ of {lean}`f` is algebraic over the coordinate polynomials exactly when {lean}`f`
satisfies a nonzero polynomial relation $`P(y, f(y)) = 0` eventually along {lean}`l`. -/
theorem isAlgebraic_coe_iff [CommRing R] {l : Filter (σ → R)} {f : (σ → R) → R} :
    IsAlgebraic (MvPolynomial σ R) (f : Germ l R) ↔ ∃ P : (MvPolynomial σ R)[X], P ≠ 0 ∧
      ∀ᶠ y in l, (P.map (MvPolynomial.eval y)).eval (f y) = 0 := by
  simp only [IsAlgebraic, aeval_coe, ← coe_zero, coe_eq, EventuallyEq, Pi.zero_apply]

end Filter.Germ
