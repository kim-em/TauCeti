/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlbertAlgebra.Compact.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jordan identity of the compact Albert algebra

The compact Albert algebra $`J = H_3(\mathbb{O})` of
{module}`TauCeti.Algebra.AlbertAlgebra.Compact`, the Hermitian $`3 \times 3` matrices over the
Cayley–Dickson double of the quaternions under the symmetrized product, is commutative, and this
file proves that it satisfies the *Jordan identity*

$`(A \circ B) \circ A^2 = A \circ (B \circ A^2)`,

that is,
{lean}`∀ (R : Type*) [CommRing R] [Invertible (2 : R)], IsCommJordan (TauCeti.CompactAlbertAlgebra R)`:
the identity holds over every commutative ring $`R` in which $`2` is invertible. Over
$`\mathbb{R}` this makes
{forward_lean (ns := TauCeti.CompactAlbertAlgebra)}`CompactAlbertAlgebra ℝ` the exceptional formally
real Jordan algebra of Jordan, von Neumann and Wigner, and Mathlib's Jordan-algebra API
({name}`IsJordan`, {name}`commute_lmul_lmul_sq` and the linearized Jordan identities) applies to it.

As for the split Albert algebra in {module -checked}`TauCeti.Algebra.AlbertAlgebra.Jordan`, no
coordinate computation of the identity itself is needed. The instance is
{name}`TauCeti.Jordan.IsCubicMinimalPolynomial.isCommJordan` of
{module}`TauCeti.Algebra.Jordan.CubicMinimalPolynomial`, applied to
{name}`TauCeti.CompactAlbertAlgebra.isCubicMinimalPolynomial`, and so follows from four facts of
{module}`TauCeti.Algebra.AlbertAlgebra.Compact.Determinant` and
{module}`TauCeti.Algebra.AlbertAlgebra.Compact`:

* the *cubic equation* $`A^3 = T(A) A^2 - S(A) A + \det A \cdot 1`
  ({name}`TauCeti.CompactAlbertAlgebra.mul_mul_self`), with $`T` the trace, $`S` the spur and
  $`A^3 = A \circ A^2`;
* the *spur formula* $`2 S(A) = T(A)^2 - T(A \circ A)`
  ({name}`TauCeti.CompactAlbertAlgebra.two_mul_spur`);
* the *associativity of the trace form*, $`T((A \circ B) \circ C) = T(A \circ (B \circ C))`
  ({name}`TauCeti.CompactAlbertAlgebra.trace_mul_assoc`);
* the *gradient of the determinant*: its derivative at $`A` in the direction $`B` is
  $`T(A^\# \circ B)`, where $`A^\# = A^2 - T(A) A + S(A) 1` is the adjoint of $`A`
  ({name}`TauCeti.CompactAlbertAlgebra.det_add_sub_det_sub`).

The cubic equation holds for every element, so it can be polarized, and the gradient of the
determinant identifies the coefficient of $`1`; this gives the *linearized cubic equation*
({name}`TauCeti.CompactAlbertAlgebra.mul_mul_self_add_two_smul_mul_mul`). Solving it for
$`B \circ A^2` writes the multiplication operator $`L_{A^2}` as a polynomial in $`L_A` plus an
operator with values in the span of $`1`, $`A` and $`A^2`. The commutator $`[L_A, L_{A^2}]`
therefore takes values in that span, and its three coefficients vanish by the cubic equation and the
associativity of the trace form.

## Main results

* the {name}`IsCommJordan` for {forward}`TauCeti.CompactAlbertAlgebra` over $`R` instance: the
  Jordan identity.

## References

* P. Jordan, J. von Neumann and E. Wigner, *On an algebraic generalization of the quantum
  mechanical formalism*, Ann. of Math. *35* (1934), 29–64.
* K. McCrimmon, _A Taste of Jordan Algebras_, Springer (2004), the chapter on Jordan algebras of
  cubic forms, for the derivation of the Jordan identity from the cubic equation.
* T. A. Springer and F. D. Veldkamp, _Octonions, Jordan Algebras and Exceptional Groups_,
  Springer (2000), Chapter 5.
-/

public section

namespace TauCeti

namespace CompactAlbertAlgebra

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- *The compact Albert algebra is a Jordan algebra*:
$`(A \circ B) \circ A^2 = A \circ (B \circ A^2)`. -/
instance : IsCommJordan (CompactAlbertAlgebra R) :=
  isCubicMinimalPolynomial.isCommJordan

end CompactAlbertAlgebra

end TauCeti
