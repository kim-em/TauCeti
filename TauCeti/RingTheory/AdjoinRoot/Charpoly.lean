/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.PowerBasis

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.AdjoinRoot.Minpoly
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic polynomial of multiplication by an adjoined root

For a monic polynomial $`f` of degree $`d` over a commutative ring $`R`, the algebra
{name}`AdjoinRoot` of $`f` is free over $`R` with power basis $`1, \alpha, \ldots, \alpha^{d - 1}`,
where $`\alpha = \operatorname{root}(f)`. In this basis the matrix of multiplication by $`\alpha` is
the companion matrix of $`f`, and its characteristic polynomial is $`f`. This holds for every monic
$`f`, including $`f = 1`, where {name}`AdjoinRoot` of $`f` is the zero module and the characteristic
polynomial is $`1`.

Both this identity and its transport to a quotient of a power series ring along a Weierstrass
factorization
({name (scope := "TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly")}`PowerSeries.IsWeierstrassFactorizationAt.charpoly_lmul_mk_X`)
are instances of {name}`PowerBasis.charpoly_lmul_gen`.

In the other direction, the adjoined root of the characteristic polynomial of an invertible matrix
is a unit, since the constant coefficient of the characteristic polynomial is $`\pm \det`.

## Main results

* {forward}`AdjoinRoot.charpoly_lmul_root`: multiplication by the adjoined root of a monic $`f` has
  characteristic polynomial $`f`.
* {forward}`AdjoinRoot.isUnit_root_charpoly`: the adjoined root of the characteristic polynomial of
  an invertible matrix is a unit.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {f : R[X]}

/-- Multiplication by the adjoined root of a monic polynomial {lean}`f` has characteristic
polynomial {lean}`f`. The freeness and finiteness of {lean}`AdjoinRoot f` over {lean}`R` follow from
monicity ({name}`Polynomial.Monic.free_adjoinRoot`, {name}`Polynomial.Monic.finite_adjoinRoot`). -/
theorem charpoly_lmul_root [Module.Free R (AdjoinRoot f)] [Module.Finite R (AdjoinRoot f)]
    (hf : f.Monic) : (Algebra.lmul R (AdjoinRoot f) (root f)).charpoly = f := by
  rw [← powerBasis'_gen hf, PowerBasis.charpoly_lmul_gen, powerBasis'_gen,
    minpoly_root_of_monic hf]

/-- The root of the characteristic polynomial of an invertible matrix {lean}`h` is a unit of
{lean}`AdjoinRoot h.charpoly`: its constant coefficient is $`\pm \det h`. -/
theorem isUnit_root_charpoly {n : Type*} [Fintype n] [DecidableEq n] {h : Matrix n n R}
    (hh : IsUnit h) : IsUnit (root h.charpoly) := by
  refine isUnit_root_of_isUnit_coeff_zero
    (isUnit_of_mul_isUnit_right (x := (-1 : R) ^ Fintype.card n) ?_)
  rw [← Matrix.det_eq_sign_charpoly_coeff]
  exact (Matrix.isUnit_iff_isUnit_det h).mp hh

end AdjoinRoot
