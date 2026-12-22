/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Order.Atoms
import Mathlib.Order.LatticeIntervals
import scripts.DocRoles

set_option doc.verso true

/-!
# Covering subgroups

The subgroups of $`G` contained in a subgroup $`K` are order-isomorphic to the subgroups of $`K`
({name}`Subgroup.MapSubtype.orderIso`). Under that isomorphism, a subgroup $`H \le K` is covered by
$`K` in the subgroup lattice of $`G` exactly when it becomes a maximal subgroup of $`K`.

## Main results

* {forward}`Subgroup.covBy_iff_isCoatom_subgroupOf`: for $`H \le K`, $`H \lessdot K` if and only if
  {name}`Subgroup.subgroupOf` of $`H` in $`K` is a coatom in the subgroup lattice of $`K`.
* {forward}`CovBy.isCoatom_subgroupOf`: if $`H \lessdot K`, then {name}`Subgroup.subgroupOf` of $`H`
  in $`K` is a coatom in the subgroup lattice of $`K`.

Both results also hold for additive subgroups.
-/

public section

variable {G : Type*} [Group G] {H K : Subgroup G}

namespace Subgroup

/-- For $`H \le K`, {lean}`H` is covered by {lean}`K` in the subgroup lattice of {lean}`G` if and
only if {lean}`H`, regarded as a subgroup of {lean}`K`, is a maximal subgroup of {lean}`K`. -/
@[to_additive /-- For $`H \le K`, {lean}`H` is covered by {lean}`K` in the additive subgroup lattice
of {lean}`G` if and only if {lean}`H`, regarded as an additive subgroup of {lean}`K`, is a maximal
additive subgroup of {lean}`K`. -/]
theorem covBy_iff_isCoatom_subgroupOf (hHK : H ≤ K) :
    H ⋖ K ↔ IsCoatom (H.subgroupOf K) :=
  -- The codomain `{H' // H' ≤ K}` of `MapSubtype.orderIso K` is definitionally `Set.Iic K`;
  -- reading it as `Set.Iic K` supplies its `OrderTop` instance.
  (covBy_iff_coatom_Iic hHK).trans
    ((Subgroup.MapSubtype.orderIso K).symm.isCoatom_iff (α := Set.Iic K) _).symm

end Subgroup

namespace CovBy

/-- If {lean}`H` is covered by {lean}`K` in the subgroup lattice of {lean}`G`, then {lean}`H`,
regarded as a subgroup of {lean}`K`, is a maximal subgroup of {lean}`K`. -/
@[to_additive /-- If {lean}`H` is covered by {lean}`K` in the additive subgroup lattice of
{lean}`G`, then {lean}`H`, regarded as an additive subgroup of {lean}`K`, is a maximal additive
subgroup of {lean}`K`. -/]
theorem isCoatom_subgroupOf (hHK : H ⋖ K) :
    IsCoatom (H.subgroupOf K) :=
  (Subgroup.covBy_iff_isCoatom_subgroupOf hHK.le).mp hHK

end CovBy
