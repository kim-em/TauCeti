/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant pairing of a basis of rank two

For a basis $`b` of a module $`M` of rank two over a commutative ring $`R`, the determinant
$`(x, y) \mapsto \det_b [x, y]` of a pair of vectors is the bilinear pairing of $`M` with itself
that {name}`MultilinearMap.toBilinMap` makes of the determinant {name}`Module.Basis.det` of $`b`
(read as a multilinear map). In the coordinates $`x = x_0 b_0 + x_1 b_1` it is
$`x_0 y_1 - x_1 y_0`, so its Gram matrix in $`b` is $`[[0, 1], [-1, 0]]`, of determinant one,
and it is a perfect pairing over every commutative ring
({forward}`Module.Basis.isPerfPair_toBilinMap_det`). It is alternating by
{name}`AlternatingMap.isAlt_toBilinMap`, and another basis $`b'` gives the pairing multiplied by the
unit $`\det_b' b` by {name}`AlternatingMap.eq_smul_basis_det`.

For the lattice $`\Lambda = H_1(C; \mathbb{Z})` of a closed oriented surface $`C` of genus one,
written in a basis positive for the orientation, this is the intersection pairing of $`C`.

## Main results

* {forward}`Module.Basis.isPerfPair_toBilinMap_det`: the determinant pairing of a basis of rank two
  is a perfect pairing.
-/

public section

namespace Module.Basis

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- *The determinant pairing $`(x, y) \mapsto \det_b [x, y]` of a basis of rank two is a perfect
pairing*: its Gram matrix $`[[0, 1], [-1, 0]]` has determinant one. -/
instance isPerfPair_toBilinMap_det (b : Basis (Fin 2) R M) :
    b.det.toMultilinearMap.toBilinMap.IsPerfPair := by
  refine isPerfPair_of_isUnit_det b b _ ?_
  rw [Matrix.det_fin_two]
  simp [LinearMap.toMatrix₂_apply, det_apply, Matrix.det_fin_two, toMatrix_apply]

end Module.Basis
