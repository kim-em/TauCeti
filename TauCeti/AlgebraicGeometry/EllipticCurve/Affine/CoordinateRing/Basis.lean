/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
-- Body-only: the monomial basis of the polynomial ring, used to define `basisMonomials`.
import Mathlib.Algebra.Polynomial.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# The monomial basis of the coordinate ring of a Weierstrass curve

Let $`W` be a Weierstrass curve over a commutative ring $`R`, and let $`x` and $`y` be the
coordinate functions of its affine coordinate ring $`R[W] = R[X, Y] / (W(X, Y))`. Mathlib provides
the basis $`\{1, y\}` of $`R[W]` over $`R[X]`, {name}`WeierstrassCurve.Affine.CoordinateRing.basis`.
Together with the monomial basis of $`R[X]` over $`R` it gives a basis of $`R[W]` over $`R` itself:
the monomials $`x^i` and $`x^iy`.

## Main definitions

* {forward}`WeierstrassCurve.Affine.CoordinateRing.basisMonomials`: the basis of $`R[W]` over $`R`
  formed by the monomials $`x^i` and $`x^iy`.

## Main results

* {forward}`WeierstrassCurve.Affine.CoordinateRing.basisMonomials_apply`: the basis vector at
  $`(i, j)` is the monomial $`x^iy^j`.

## Provenance

Adapted from AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3], file
[projects/ModularCurves/ModularCurves/EllipticCurve/PoleFiltration.lean][PoleFiltration].
{forward (full := WeierstrassCurve.Affine.CoordinateRing.basisMonomials)}`basisMonomials` is the
definition of the private
[coordinateRingMonomialBasis][PoleFiltration-238] of that file; the source has no lemma for
its general value.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[PoleFiltration]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/PoleFiltration.lean
[PoleFiltration-238]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/PoleFiltration.lean#L238
-/

public section

open Polynomial

namespace WeierstrassCurve.Affine.CoordinateRing

variable {R : Type*} [CommRing R] (W : Affine R)

/-- The monomials $`x^i` and $`x^iy` in the coordinate functions $`x` and $`y` form a basis of the
coordinate ring $`R[W]` over the base ring {lean}`R`: the basis vector at $`(i, j)` of type
{lean}`ℕ × Fin 2` is $`x^iy^j`. See {name}`WeierstrassCurve.Affine.CoordinateRing.basis` for the
basis $`\{1, y\}` of $`R[W]` over $`R[X]`. -/
protected noncomputable def basisMonomials : Module.Basis (ℕ × Fin 2) R W.CoordinateRing :=
  (Polynomial.basisMonomials R).smulTower (CoordinateRing.basis W)

/-- The basis vector of {name}`CoordinateRing.basisMonomials` at $`(i, j)` is the monomial
$`x^iy^j`. The coordinate functions $`x` and $`y` are written {lean}`AdjoinRoot.of W.polynomial X`
and {lean}`AdjoinRoot.root W.polynomial`, the {tactic}`simp` normal forms of
{lean}`CoordinateRing.mk W (C X)` and {lean}`CoordinateRing.mk W (X : R[X][X])` (that is, $`Y`). -/
@[simp]
theorem basisMonomials_apply (i : ℕ) (j : Fin 2) :
    CoordinateRing.basisMonomials W (i, j) =
      AdjoinRoot.of W.polynomial X ^ i * AdjoinRoot.root W.polynomial ^ (j : ℕ) := by
  simp [CoordinateRing.basisMonomials, basis_apply, smul, monomial_one_right_eq_X_pow]

end WeierstrassCurve.Affine.CoordinateRing

end
