/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
import scripts.DocRoles

set_option doc.verso true

/-!
# The enveloping algebra of a line is a polynomial ring

For an abelian Lie algebra $`L` over a commutative ring $`R` with a basis $`b`, the enveloping
algebra $`U(L)` is the polynomial algebra on the $`b(i)`
({name}`TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv`). This file reads off the
*one-variable* case, where a single basis vector makes $`U(L)` the polynomial ring $`R[X]` in the
image of that vector.

The one-variable case is where the Poincaré--Birkhoff--Witt theorem is first visible: its content is
that the powers $`\iota(b(\operatorname{default}))^n` are linearly independent, and here they are
the ordinary monomials of a polynomial ring, {forward}`TauCeti.UniversalEnvelopingAlgebra.basisPow`.
Both the algebra identification and the basis are stated for a basis indexed by an arbitrary
{name}`Unique` type rather than by {name}`PUnit`, since that is what
{name}`MvPolynomial.uniqueAlgEquiv` provides and a consumer holding a {name}`Module.Basis` of $`L`
over $`R` indexed by {lean}`Fin 1` should not have to reindex it.

## Main definitions

* {forward}`TauCeti.UniversalEnvelopingAlgebra.polynomialEquiv`: for a basis of an abelian $`L`
  indexed by a {name}`Unique` type, the identification $`R[X] \simeq U(L)` of $`R`-algebras.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.basisPow`: the powers of the image of the basis
  vector, as an $`R`-basis of $`U(L)` indexed by $`\mathbb{N}`.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.polynomialEquiv_X` and
  {forward}`TauCeti.UniversalEnvelopingAlgebra.polynomialEquiv_X_pow`: *the variable goes to the
  canonical generator, and its powers to the powers of that generator* -- the normalization without
  which the identification says nothing about the Poincaré--Birkhoff--Witt monomials.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.polynomialEquiv_toAlgHom`: the identification is
  evaluation at the canonical generator.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, Chapter V,
  §17.2 (the abelian case of the Poincaré--Birkhoff--Witt theorem).
-/

public section

universe u v w

namespace TauCeti.UniversalEnvelopingAlgebra

open Module

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] [IsLieAbelian L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-! ### The one-variable polynomial identification -/

variable {κ : Type w} [Unique κ]

/-- *The enveloping algebra of an abelian Lie algebra with a one-element basis is a polynomial
ring* in one variable, the variable going to the image of the basis vector
({forward}`TauCeti.UniversalEnvelopingAlgebra.polynomialEquiv_X`).

This is the one-variable case of
{name}`TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv`, composed with Mathlib's
{name}`MvPolynomial.uniqueAlgEquiv`. -/
noncomputable def polynomialEquiv (b : Basis κ R L) : Polynomial R ≃ₐ[R] U :=
  (MvPolynomial.uniqueAlgEquiv R κ).symm.trans (mvPolynomialEquiv R L b)

/-- The polynomial identification sends the variable to the canonical generator
{lean}`_root_.UniversalEnvelopingAlgebra.ι R (b default)` of $`U(L)`. Together with
{forward}`TauCeti.UniversalEnvelopingAlgebra.polynomialEquiv_C` this pins {name}`polynomialEquiv`
down, an algebra map out of $`R[X]` being determined by the image of $`X`.
-/
@[simp]
theorem polynomialEquiv_X (b : Basis κ R L) :
    polynomialEquiv R L b Polynomial.X = _root_.UniversalEnvelopingAlgebra.ι R (b default) := by
  have hX : (MvPolynomial.uniqueAlgEquiv R κ) (MvPolynomial.X default) = Polynomial.X := by
    simp
  rw [polynomialEquiv, AlgEquiv.trans_apply, ← hX, AlgEquiv.symm_apply_apply, mvPolynomialEquiv_X]

/-- The polynomial identification is the algebra map on scalars. This is not a {tactic}`simp` lemma:
its left-hand side is not in {tactic}`simp`-normal form, {name}`Polynomial.C_eq_algebraMap`
rewriting {lean}`Polynomial.C r` to $`\operatorname{algebraMap}(r)`, which {name}`AlgEquiv.commutes`
then carries across. -/
theorem polynomialEquiv_C (b : Basis κ R L) (r : R) :
    polynomialEquiv R L b (Polynomial.C r) = algebraMap R U r := by
  rw [Polynomial.C_eq_algebraMap, AlgEquiv.commutes]

/-- *The {lean}`n`-th power of the variable goes to the {lean}`n`-th power of the canonical
generator.* This is the normalization the Poincaré--Birkhoff--Witt monomials of a one-dimensional
Lie algebra are asked for: the monomial basis of $`R[X]` is carried to the powers of
{lean}`_root_.UniversalEnvelopingAlgebra.ι R (b default)`, and not to any other scaling of them. It
is not a {tactic}`simp` lemma: its left-hand side is not in {tactic}`simp`-normal form,
{name}`map_pow` distributing the identification over the power first. -/
theorem polynomialEquiv_X_pow (b : Basis κ R L) (n : ℕ) :
    polynomialEquiv R L b (Polynomial.X ^ n) =
      _root_.UniversalEnvelopingAlgebra.ι R (b default) ^ n := by
  rw [map_pow, polynomialEquiv_X]

/-- The polynomial identification sends a monomial to a scaled power of the canonical generator. -/
theorem polynomialEquiv_monomial (b : Basis κ R L) (n : ℕ) (r : R) :
    polynomialEquiv R L b (Polynomial.monomial n r) =
      r • _root_.UniversalEnvelopingAlgebra.ι R (b default) ^ n := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, polynomialEquiv_C, polynomialEquiv_X_pow,
    Algebra.smul_def]

/-- *The polynomial identification is evaluation at the canonical generator.* -/
theorem polynomialEquiv_toAlgHom (b : Basis κ R L) :
    (polynomialEquiv R L b : Polynomial R →ₐ[R] U) =
      Polynomial.aeval (_root_.UniversalEnvelopingAlgebra.ι R (b default)) :=
  Polynomial.algHom_ext (by simp)

/-- The inverse of the polynomial identification sends the canonical generator
{lean}`_root_.UniversalEnvelopingAlgebra.ι R (b default)` of $`U(L)` back to the variable. This is
the form to quote by hand; the {tactic}`simp`-normal form is
{forward}`TauCeti.UniversalEnvelopingAlgebra.polynomialEquiv_symm_ι'`, because {tactic}`simp`
rewrites $`\iota` to {name (full := UniversalEnvelopingAlgebra.mkAlgHom)}`mkAlgHom` by
{name}`UniversalEnvelopingAlgebra.ι_apply`. -/
theorem polynomialEquiv_symm_ι (b : Basis κ R L) :
    (polynomialEquiv R L b).symm (_root_.UniversalEnvelopingAlgebra.ι R (b default)) =
      Polynomial.X :=
  (polynomialEquiv R L b).symm_apply_eq.mpr (polynomialEquiv_X R L b).symm

/-- {name}`TauCeti.UniversalEnvelopingAlgebra.polynomialEquiv_symm_ι` with its left-hand side in
{tactic}`simp`-normal form: the {tactic}`simp` lemma {name}`UniversalEnvelopingAlgebra.ι_apply`
unfolds {lean}`_root_.UniversalEnvelopingAlgebra.ι R (b default)` to
{lean}`_root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R (b default))`, so this is
the shape {tactic}`simp` actually meets. -/
@[simp]
theorem polynomialEquiv_symm_ι' (b : Basis κ R L) :
    (polynomialEquiv R L b).symm
        (_root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R (b default))) =
      Polynomial.X := by
  simpa using polynomialEquiv_symm_ι R L b

/-- *The powers of the image of a one-element basis are a basis of the enveloping algebra.* This
is the Poincaré--Birkhoff--Witt ordered-monomial theorem for a Lie algebra of rank one: a monomial
in a single generator is recorded by its exponent, and the powers are linearly independent.

This is {name}`TauCeti.UniversalEnvelopingAlgebra.basisMonomials` with its index changed from the
exponent functions {lean}`κ →₀ ℕ` to the exponent itself: a consumer of a rank-one enveloping
algebra reads off degrees, and would otherwise have to transport every statement along
{name}`Finsupp.uniqueEquiv`. -/
noncomputable def basisPow (b : Basis κ R L) : Basis ℕ R U :=
  (basisMonomials R L b).reindex (Finsupp.uniqueEquiv default)

/-- The {lean}`n`-th vector of {name}`TauCeti.UniversalEnvelopingAlgebra.basisPow` is the
{lean}`n`-th power of the canonical generator. -/
@[simp]
theorem basisPow_apply (b : Basis κ R L) (n : ℕ) :
    basisPow R L b n = _root_.UniversalEnvelopingAlgebra.ι R (b default) ^ n := by
  rw [basisPow, Basis.reindex_apply, Finsupp.uniqueEquiv_symm_apply, basisMonomials_apply]
  exact Finsupp.prod_single_index (pow_zero _)

end TauCeti.UniversalEnvelopingAlgebra
