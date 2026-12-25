/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The derived subgroup of a subgroup

A subgroup $`H` of a group $`G` has two derived subgroups: {name}`commutator` of the group
$`\uparrow H`, a subgroup of the group $`\uparrow H`, and $`[H, H]`, a subgroup of $`G`. Mathlib's
{name}`Subgroup.map_subtype_commutator` says that the inclusion of $`H` in $`G` carries the first
onto the second. This file records the resulting isomorphism, so that a statement about the derived
subgroup of the group $`\uparrow H` can be read on a subgroup of $`G`.

## Main definitions

* {forward}`TauCeti.Subgroup.commutatorEquivOfEq`: if $`[H, H] = N`, then the derived subgroup of
  the group $`\uparrow H` is isomorphic to $`N`, by the inclusion of $`H` in $`G`.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G]

/-- The derived subgroup of a subgroup {lean}`H` of {lean}`G`, formed inside the group {lean}`↥H`,
is isomorphic to the subgroup {lean}`⁅H, H⁆` of {lean}`G`. The isomorphism is stated for a subgroup
{lean}`N` equal to {lean}`⁅H, H⁆`, so that a use site names the derived subgroup in the form in
which it was computed. On elements it is the inclusion of {lean}`H` in {lean}`G`. -/
noncomputable def Subgroup.commutatorEquivOfEq {H N : Subgroup G} (h : ⁅H, H⁆ = N) :
    ↥(commutator ↥H) ≃* ↥N :=
  ((commutator ↥H).equivMapOfInjective H.subtype H.subtype_injective).trans
    (MulEquiv.subgroupCongr (H.map_subtype_commutator.trans h))

@[simp]
theorem Subgroup.coe_commutatorEquivOfEq_apply {H N : Subgroup G} (h : ⁅H, H⁆ = N)
    (x : ↥(commutator ↥H)) : (Subgroup.commutatorEquivOfEq h x : G) = ((x : ↥H) : G) :=
  (rfl)

@[simp]
theorem Subgroup.coe_coe_commutatorEquivOfEq_symm_apply {H N : Subgroup G} (h : ⁅H, H⁆ = N)
    (y : ↥N) : ((((Subgroup.commutatorEquivOfEq h).symm y : ↥(commutator ↥H)) : ↥H) : G) = y := by
  rw [← Subgroup.coe_commutatorEquivOfEq_apply h, MulEquiv.apply_symm_apply]

end TauCeti
