/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient
import scripts.DocRoles

set_option doc.verso true

/-!
# Numbered simple-root coefficients in type E₆

Since E₆ is simply laced, the numbered simple-root coefficients of its pinned root datum are the
simple-coroot coordinates in {forward_lean (ns := TauCeti.DynkinType)}`e6Coroot`. The numbering is
Bourbaki's, as in Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate V.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- The numbered simple-root coefficients of E₆ agree with its simple-coroot table. -/
theorem simpleRootCoefficients_E6 (ht : E6.Valid) (k : Fin 72) :
    E6.simpleRootCoefficients ht k = e6Coroot k := by
  apply (E6.simpleRootCoefficients_eq_iff ht).2
  have h : Matrix.vecMul (e6Coroot k) (CartanMatrix.E 6) = e6Root k := by
    rw [e6Root_eq_mulVec, ← Matrix.vecMul_transpose, (CartanMatrix.E_isSymm 6).eq]
  simpa +instances only [rank, numRoots, cartanMatrix_E6, simplyConnectedRootDatum_E6,
    e6SimplyConnectedRootDatum_root] using h

end TauCeti.DynkinType
