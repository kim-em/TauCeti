/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Matrix
public import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan involution of the quaternionic unitary Lie algebras

The real Lie algebra $`\mathfrak{sp}(p, q)` is closed under conjugate transpose
({name}`TauCeti.conjTranspose_mem_quaternionicUnitaryLieAlgebra`) and has trivial centre
({name}`TauCeti.center_quaternionicUnitaryLieAlgebra_eq_bot`). So the matrix Cartan criterion
{name}`LieSubalgebra.isCartanInvolution_restrictNegConjTranspose_iff` makes $`\theta(X) = -X^{H}` a
Cartan involution of $`\mathfrak{sp}(p, q)` (Knapp, Prop. 6.28).

## Main results

* {forward}`TauCeti.isCartanInvolution_restrictNegConjTranspose_quaternionicUnitaryLieAlgebra`:
  $`X \mapsto -X^{H}` is a Cartan involution of $`\mathfrak{sp}(p, q)`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §2, Proposition 6.28.
-/

public section

namespace TauCeti

variable (p q : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- *$`X \mapsto -X^{H}` is a Cartan involution of $`\mathfrak{sp}(p, q)`.* -/
theorem isCartanInvolution_restrictNegConjTranspose_quaternionicUnitaryLieAlgebra :
    ((quaternionicUnitaryLieAlgebra p q).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_quaternionicUnitaryLieAlgebra).IsCartanInvolution :=
  (LieSubalgebra.isCartanInvolution_restrictNegConjTranspose_iff _ _).mpr
    (center_quaternionicUnitaryLieAlgebra_eq_bot p q)

end TauCeti
