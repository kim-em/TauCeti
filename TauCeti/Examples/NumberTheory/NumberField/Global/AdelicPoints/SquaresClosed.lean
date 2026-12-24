/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Powers
import scripts.DocRoles

set_option doc.verso true

/-!
# The squares in the ideles of $`\mathbb{Q}` are closed

The squaring map $`x \mapsto x^2` of $`\mathbb{G}_m` induces on adelic points the squaring map of
the ideles $`\mathbb{A}_{\mathbb{Q}}^\times`. Its image $`(\mathbb{A}_{\mathbb{Q}}^\times)^2` is
closed: an idele is a square exactly when each of its coordinates is, and the squares of each local
unit group form an open, hence closed, subgroup
({name}`NumberField.IdeleGroup.isClosed_range_powMonoidHom`).

## Main results

* {forward}`TauCeti.Examples.AdelicSquares.isClosed_range_sq`: $`(\mathbb{A}_{\mathbb{Q}}^\times)^2`
  is closed.
-/

public section

open NumberField

namespace TauCeti.Examples.AdelicSquares

/-- *The squares are closed in the ideles of $`\mathbb{Q}`.* -/
theorem isClosed_range_sq :
    IsClosed ((powMonoidHom 2 : IdeleGroup (𝓞 ℚ) ℚ →* IdeleGroup (𝓞 ℚ) ℚ).range :
      Set (IdeleGroup (𝓞 ℚ) ℚ)) :=
  IdeleGroup.isClosed_range_powMonoidHom 2

end TauCeti.Examples.AdelicSquares
