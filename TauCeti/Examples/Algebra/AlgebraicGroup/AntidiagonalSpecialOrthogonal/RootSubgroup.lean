/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.RootSubgroup

set_option doc.verso true

/-!
# Examples of root subgroups of $`\operatorname{SO}_l^J`

The root matrices of {name}`TauCeti.AntidiagonalSpecialOrthogonal.rootMatrix` for $`l = 4` and the
pair $`(0, 1)`, the root $`\varepsilon_1 - \varepsilon_2`, are $`I + a(E_{01} - E_{23})`, and they
lie in $`\operatorname{SO}_4^J`.
-/

public section

open Matrix

namespace TauCeti.AntidiagonalSpecialOrthogonal

variable {A : Type*} [CommRing A]

/-- The root index $`(0, 1)` of $`\operatorname{SO}_4^J`, of the root
$`\varepsilon_1 - \varepsilon_2`. -/
def rootSubgroupIndexFour : RootSubgroupIndex 4 :=
  ⟨0, 1, by decide, by decide, by decide, by decide⟩

/-- For `l = 4`, the root matrix of `(0, 1)` is `I + a(E₀₁ - E₂₃)`. -/
example (a : A) :
    rootMatrix rootSubgroupIndexFour a = 1 + a • (single 0 1 1 - single 2 3 1) := by
  rw [rootMatrix_def, rootNilpotent_def]
  congr

/-- The root matrix of `(0, 1)` lies in `SO_4^J`. -/
example (a : A) :
    rootHom rootSubgroupIndexFour A (Multiplicative.ofAdd a) ∈ pointsSubgroup 4 A :=
  rootHom_mem_pointsSubgroup _ _

end TauCeti.AntidiagonalSpecialOrthogonal
