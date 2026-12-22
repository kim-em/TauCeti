/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import scripts.DocRoles

set_option doc.verso true

/-!
# Quaternion algebras attached to binary quadratic forms

The Clifford algebra of the diagonal binary form $`\langle a, b\rangle` is the quaternion algebra
$`\mathbb{H}[R,a,b]`. Consequently, an isometry between two binary diagonal forms induces an algebra
equivalence between the corresponding quaternion algebras. This is the binary quaternion lemma
used to prove that Hasse invariants are independent of a diagonalization.

The result is stated over a commutative ring: Mathlib's Clifford-algebra construction and its
quaternion equivalence require neither a field nor invertibility of two.

## Main definitions

* {forward}`TauCeti.QuaternionAlgebra.weightedSumSquaresIsometryEquivQ`: the diagonal binary form
  $`\langle w 0, w 1\rangle` is isometric to Mathlib's quaternion plane form
  {name}`CliffordAlgebraQuaternion.Q`.

## Main result

* {forward}`TauCeti.QuaternionAlgebra.nonempty_algEquiv_of_equivalent_binary`: equivalent binary
  diagonal forms have isomorphic quaternion algebras.

## Reference

* T. Y. Lam, _Introduction to Quadratic Forms over Fields_ (2005), Chapter III, §2.11.
-/

public section

open QuadraticMap
open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

variable {R : Type*} [CommRing R]

/-- The diagonal binary form $`\langle w 0, w 1\rangle` is isometric to Mathlib's quaternion plane
form {lean}`CliffordAlgebraQuaternion.Q (w 0) (w 1)`, whose Clifford algebra is
{lean}`ℍ[R, w 0, w 1]`, through the coordinate identification {lean}`(Fin 2 → R) ≃ R × R`. -/
def weightedSumSquaresIsometryEquivQ (w : Fin 2 → R) :
    (weightedSumSquares R w).IsometryEquiv (CliffordAlgebraQuaternion.Q (w 0) (w 1)) :=
  ⟨LinearEquiv.finTwoArrow R R, fun v ↦ by
    simp [weightedSumSquares_apply, CliffordAlgebraQuaternion.Q_apply, Fin.sum_univ_two]⟩

/-- *The binary quaternion lemma.* If the diagonal binary forms $`\langle a, b\rangle` and
$`\langle c, d\rangle` are equivalent, then the quaternion algebras $`\mathbb{H}[R,a,b]` and
$`\mathbb{H}[R,c,d]` are isomorphic as {lean}`R`-algebras.

This follows by functoriality of Clifford algebras under isometries and Mathlib's identification
of the Clifford algebra of a binary diagonal form with the corresponding quaternion algebra. -/
theorem nonempty_algEquiv_of_equivalent_binary {a b c d : R}
    (h : (weightedSumSquares R ![a, b]).Equivalent (weightedSumSquares R ![c, d])) :
    Nonempty (ℍ[R,a,b] ≃ₐ[R] ℍ[R,c,d]) :=
  h.map fun e ↦ CliffordAlgebraQuaternion.equiv.symm.trans <|
    (CliffordAlgebra.equivOfIsometry ((weightedSumSquaresIsometryEquivQ ![a, b]).symm.trans
      (e.trans (weightedSumSquaresIsometryEquivQ ![c, d])))).trans CliffordAlgebraQuaternion.equiv

end TauCeti.QuaternionAlgebra
