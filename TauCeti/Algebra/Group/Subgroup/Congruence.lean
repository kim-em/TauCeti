/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subsemigroup.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps congruent to the identity modulo a subgroup

A map $`\theta : G \to G` is congruent to the identity modulo a subgroup $`N` when
$`g^{-1} \cdot \theta(g) \in N` for every $`g`, that is when $`\theta g` lies in the left coset
$`gN` of every $`g`. This file records that the composite of two such maps is again one. Only
closure of $`N` under multiplication is used, so the result is stated for any multiplicatively
closed $`N` (a subgroup, a submonoid, ...).

## Main results

* {forward}`TauCeti.inv_mul_apply_apply_mem`: maps congruent to the identity modulo a subgroup
  compose.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] {S : Type*} [SetLike S G] [MulMemClass S G]

/-- *Maps congruent to the identity modulo a subgroup compose.* If {lean}`g⁻¹ * θ g ∈ N` and
{lean}`g⁻¹ * φ g ∈ N` for every {lean}`g`, then {lean}`g⁻¹ * θ (φ g) ∈ N` for every {lean}`g`. Here
{lean}`N` need only be closed under multiplication. -/
theorem inv_mul_apply_apply_mem {N : S} {θ φ : G → G} (hθ : ∀ g, g⁻¹ * θ g ∈ N)
    (hφ : ∀ g, g⁻¹ * φ g ∈ N) (g : G) : g⁻¹ * θ (φ g) ∈ N := by
  -- `g⁻¹ * θ (φ g) = (g⁻¹ * φ g) * ((φ g)⁻¹ * θ (φ g))`.
  simpa [mul_assoc] using mul_mem (hφ g) (hθ (φ g))

end TauCeti
