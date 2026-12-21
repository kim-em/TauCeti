/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlbertAlgebra.Determinant

set_option doc.verso true

/-!
# The Jordan identity of the split Albert algebra

The split Albert algebra $`J = H_3(\mathbb{O})` of {module}`TauCeti.Algebra.AlbertAlgebra.Basic` is
commutative, and this file proves that it satisfies the *Jordan identity*

$`(A \circ B) \circ A^2 = A \circ (B \circ A^2)`,

that is, {name}`IsCommJordan` holds for {name}`TauCeti.AlbertAlgebra` over every commutative ring
$`R` in which $`2` is invertible. So $`H_3(\mathbb{O})` is a Jordan algebra, the exceptional one,
and Mathlib's Jordan-algebra API ({name}`IsJordan`, {name}`commute_lmul_lmul_sq` and the
linearized Jordan identities) applies to it. In a Jordan algebra the commutator $`[L_A, L_B]` of
two multiplication operators is a derivation, so the Jordan identity is what produces
derivations of $`J` beyond those induced from the octonions.

No coordinate computation of the identity itself is needed. The instance is
{name}`TauCeti.Jordan.IsCubicMinimalPolynomial.isCommJordan` of
{module}`TauCeti.Algebra.Jordan.CubicMinimalPolynomial`, applied to
{name}`TauCeti.AlbertAlgebra.isCubicMinimalPolynomial`, and so comes from four facts:

* the *cubic equation* $`A^3 = T(A) A^2 - S(A) A + \det A \cdot 1` of
  {module}`TauCeti.Algebra.AlbertAlgebra.Determinant` ({name}`TauCeti.AlbertAlgebra.mul_mul_self`),
  with $`T` the trace, $`S` the spur and $`A^3 = A \circ A^2`;
* the *spur formula* $`2 S(A) = T(A)^2 - T(A \circ A)` ({name}`TauCeti.AlbertAlgebra.two_mul_spur`);
* the *associativity of the trace form*, $`T((A \circ B) \circ C) = T(A \circ (B \circ C))`
  ({name}`TauCeti.AlbertAlgebra.trace_mul_assoc`);
* the *gradient of the determinant*: its derivative at $`A` in the direction $`B` is
  $`T(A^\# \circ B)`, where $`A^\# = A^2 - T(A) A + S(A) 1` is the adjoint of $`A`
  ({name}`TauCeti.AlbertAlgebra.det_add_sub_det_sub`).

The cubic equation holds for every element, so it can be polarized: comparing it at $`A + B`,
$`A - B` and $`B` gives the *linearized cubic equation*
({name}`TauCeti.AlbertAlgebra.mul_mul_self_add_two_smul_mul_mul`)

$`B \circ A^2 + 2 A \circ (A \circ B) = T(B) A^2 + 2 T(A) A \circ B - (T(A) T(B) - T(A \circ B)) A - S(A) B + T(A^\# \circ B) 1`.

Solving it for $`B \circ A^2` writes the multiplication operator $`L_{A^2}` as a polynomial in
$`L_A` plus an operator with values in the span of $`1`, $`A` and $`A^2`. The commutator
$`[L_A, L_{A^2}]` therefore takes values in that span, and its three coefficients vanish by the
cubic equation and the associativity of the trace form.

## Main results

* the {name}`IsCommJordan` for {name}`TauCeti.AlbertAlgebra` over $`R` instance: the Jordan
  identity.

## References

* T. A. Springer and F. D. Veldkamp, _Octonions, Jordan Algebras and Exceptional Groups_,
  Springer (2000), Chapter 5, for $`H_3(\mathbb{O})` as a Jordan algebra.
* K. McCrimmon, _A Taste of Jordan Algebras_, Springer (2004), the chapter on Jordan algebras of
  cubic forms, for the generic minimal polynomial, the trace form and the adjoint $`A^\#`.
-/

public section

namespace TauCeti

namespace AlbertAlgebra

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- *The split Albert algebra is a Jordan algebra*:
$`(A \circ B) \circ A^2 = A \circ (B \circ A^2)`. -/
instance : IsCommJordan (AlbertAlgebra R) :=
  isCubicMinimalPolynomial.isCommJordan

end AlbertAlgebra

end TauCeti
