/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Flag
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: the regular coadjoint orbit of $`U(3)` through $`\operatorname{diag}(1, 0, -1)`

Identify $`\mathfrak{u}(3)^*` with the Hermitian $`3 \times 3` matrices by the trace pairing
$`\langle H, X\rangle = -i tr(H X)`. The weights $`s = (1, 0, -1)`
({forward}`TauCeti.Examples.UnitaryThreeFlag.regularWeight`) are pairwise distinct, so the coadjoint
orbit of $`\langle\operatorname{diag}(1, 0, -1), \cdot\rangle` is regular. This file checks the two
predictions for it:

* *It is the full flag manifold of $`\mathbb{C}^3`*: the covector
  $`\langle\Pi_0 - \Pi_2, \cdot\rangle` of an orthogonal decomposition
  $`\mathbb{C}^3 = L_0 \oplus L_1 \oplus L_2` into lines, with projectors $`\Pi_i`, is a bijection
  of these decompositions onto the orbit
  ({forward}`TauCeti.Examples.UnitaryThreeFlag.bijOn_unitaryCovector_regularWeight`).
* *It has dimension $`6 = 2 \cdot 3`*, twice the number of positive roots $`x_j - x_k`, $`j < k`, of
  $`U(3)`: the tangent model $`\mathfrak{u}(3)/\mathfrak{u}(3)_{\nu}` of the orbit is
  six-dimensional
  ({forward}`TauCeti.Examples.UnitaryThreeFlag.finrank_quotient_lieAnnihilator_regularWeight`).

For comparison, the orbit of $`\langle\operatorname{diag}(1, 0, 0), \cdot\rangle` is the projective
plane $`\mathbb{C}P^2`, of dimension $`4`
({name}`TauCeti.finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_single`).
-/

public section

noncomputable section

open Module Set Euclidean grassmannian

namespace TauCeti.Examples.UnitaryThreeFlag

/-- The weights $`(1, 0, -1)` of the diagonal matrix $`\operatorname{diag}(1, 0, -1)`. -/
def regularWeight : Fin 3 → ℝ := ![1, 0, -1]

/-- The weights $`(1, 0, -1)` are pairwise distinct. -/
theorem regularWeight_injective : Function.Injective regularWeight := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [regularWeight] at h

/-- *The regular orbit of $`U(3)` through $`\operatorname{diag}(1, 0, -1)` is the full flag manifold
of $`\mathbb{C}^3`*: the covector $`\langle\Pi_0 - \Pi_2, \cdot\rangle` maps the orthogonal
decompositions $`\mathbb{C}^3 = L_0 \oplus L_1 \oplus L_2` bijectively onto the coadjoint orbit of
$`\langle\operatorname{diag}(1, 0, -1), \cdot\rangle`. -/
theorem bijOn_unitaryCovector_regularWeight :
    BijOn (orthogonalLines.unitaryCovector regularWeight)
      (orthogonalLines ℂ (EuclideanSpace ℂ (Fin 3)) (Fin 3))
      (range fun A : Matrix.unitaryGroup (Fin 3) ℂ ↦
        unitaryCoadjointRepresentation (Fin 3) A
          (unitaryTorusDualInclusion (Fin 3) regularWeight)) :=
  orthogonalLines.bijOn_unitaryCovector regularWeight_injective

/-- *The regular orbit of $`U(3)` through $`\operatorname{diag}(1, 0, -1)` has dimension $`6`*: its
tangent model $`\mathfrak{u}(3)/\mathfrak{u}(3)_{\nu}` is six-dimensional, twice the number of
positive roots of $`U(3)`. -/
theorem finrank_quotient_lieAnnihilator_regularWeight :
    finrank ℝ (unitaryLieAlgebra (Fin 3) ⧸
        (lieAnnihilator ℝ (unitaryLieAlgebra (Fin 3))
          (unitaryTorusDualInclusion (Fin 3) regularWeight)).toSubmodule) = 6 := by
  rw [finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_of_injective regularWeight
    regularWeight_injective]
  simp

end TauCeti.Examples.UnitaryThreeFlag
