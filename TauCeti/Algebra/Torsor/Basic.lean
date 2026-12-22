/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic identities for torsors

Elementary identities for a torsor $`P` under a group $`G` (Mathlib's {name}`Torsor` with $`G`
acting on $`P`) that are not in Mathlib.

## Main results

* {forward}`TauCeti.inv_sdiv_smul`: acting on $`p_1` by the inverse of $`p_1 /_s p_2` gives $`p_2`.
-/

public section

namespace TauCeti

variable {G P : Type*} [Group G] [Torsor G P]

/-- Acting on {lean}`p₁` by the inverse of {lean}`p₁ /ₛ p₂` gives {lean}`p₂`. -/
@[to_additive /-- Adding the negation of {lean}`p₁ -ᵥ p₂` to {lean}`p₁` gives {lean}`p₂`. -/]
theorem inv_sdiv_smul (p₁ p₂ : P) : (p₁ /ₛ p₂)⁻¹ • p₁ = p₂ := by
  rw [inv_sdiv_eq_sdiv_rev, sdiv_smul]

end TauCeti
