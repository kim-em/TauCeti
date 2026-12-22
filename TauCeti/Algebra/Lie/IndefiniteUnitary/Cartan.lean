/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Matrix
public import TauCeti.Algebra.Lie.IndefiniteUnitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan involution of the special indefinite unitary Lie algebras

The real Lie algebra $`\mathfrak{su}(p, q)` is closed under conjugate transpose
({name}`TauCeti.conjTranspose_mem_specialIndefiniteUnitaryLieAlgebra`) and semisimple
({name}`TauCeti.isSemisimple_specialIndefiniteUnitaryLieAlgebra`). So the matrix Cartan criterion
{name}`LieSubalgebra.isCartanInvolution_restrictNegConjTranspose` makes
$`\theta(X) = -X^{\mathsf{H}}` a Cartan involution of $`\mathfrak{su}(p, q)` (Knapp, Prop. 6.28).

## Main results

* {forward}`TauCeti.isCartanInvolution_restrictNegConjTranspose_specialIndefiniteUnitaryLieAlgebra`:
  $`X \mapsto -X^{\mathsf{H}}` is a Cartan involution of $`\mathfrak{su}(p, q)`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §2, Proposition 6.28.
-/

public section

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- *$`X \mapsto -X^{\mathsf{H}}` is a Cartan involution of $`\mathfrak{su}(p, q)`.* -/
theorem isCartanInvolution_restrictNegConjTranspose_specialIndefiniteUnitaryLieAlgebra :
    ((specialIndefiniteUnitaryLieAlgebra p q).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_specialIndefiniteUnitaryLieAlgebra).IsCartanInvolution :=
  LieSubalgebra.isCartanInvolution_restrictNegConjTranspose _ _

end TauCeti
