/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# A relative index that is a unit is finite

An infinite relative index is $`0` in Mathlib's convention, and $`0` is not a unit of a nontrivial
semiring. So a hypothesis that $`[K : H]` is invertible in a nontrivial coefficient semiring, the
usual condition for dividing by an index, already makes the index finite.

## Main results

* {forward}`Subgroup.isFiniteRelIndex_of_isUnit_relIndex`: if {name}`Subgroup.relIndex` $`H` $`K`
  cast to $`A` is a unit of a nontrivial semiring $`A`, then {name}`Subgroup.IsFiniteRelIndex` $`H`
  $`K`.
-/

public section

namespace Subgroup

variable {G A : Type*} [Group G] [Semiring A] [Nontrivial A] {H K : Subgroup G}

/-- *A unit relative index is finite.* If the index of $`H \cap K` in {lean}`K`, cast to a
nontrivial semiring {lean}`A`, is a unit, then {lean}`H` has finite index relative to {lean}`K`. -/
theorem isFiniteRelIndex_of_isUnit_relIndex (hu : IsUnit (H.relIndex K : A)) :
    H.IsFiniteRelIndex K :=
  isFiniteRelIndex_iff_relIndex_ne_zero.2 fun h ↦ not_isUnit_zero (by rwa [h, Nat.cast_zero] at hu)

end Subgroup
