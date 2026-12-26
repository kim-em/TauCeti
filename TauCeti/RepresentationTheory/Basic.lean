/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about representations of groups

For a representation $`\rho` of a group $`G`, every $`\rho g` is bijective
({name}`Representation.apply_bijective`), so it sends only $`0` to $`0`
({forward}`Representation.apply_eq_zero_iff`): $`\rho g v \ne 0` for $`v \ne 0`
({forward}`Representation.apply_ne_zero`).
-/

public section

namespace Representation

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- *{lean}`ρ g` sends only $`0` to $`0`*, as it is bijective. -/
@[simp]
theorem apply_eq_zero_iff (g : G) {v : V} : ρ g v = 0 ↔ v = 0 :=
  map_eq_zero_iff (ρ g) (ρ.apply_bijective g).injective

/-- {lean}`ρ g v ≠ 0` for $`v \ne 0`. -/
theorem apply_ne_zero (g : G) {v : V} (hv : v ≠ 0) : ρ g v ≠ 0 :=
  (ρ.apply_eq_zero_iff g).not.mpr hv

/-- The restriction of a representation to a subgroup is trivial exactly when the subgroup
lies in the kernel. -/
theorem comp_subtype_eq_trivial_iff (P : Subgroup G) :
    ρ.comp P.subtype = trivial k P V ↔ P ≤ ρ.ker := by
  rw [trivial, ← MonoidHom.range_le_ker_iff, Subgroup.range_subtype]

end Representation

end
