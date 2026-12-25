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
# Finite index of a supremum of subgroups

A subgroup containing a subgroup of finite index has finite index (Mathlib's
{name}`Subgroup.finiteIndex_of_le`), so $`H \sqcup K` has finite index as soon as $`H` or $`K` does.
Mathlib registers the corresponding instance for $`H \sqcap K`, which needs both; this file
registers the two for $`H \sqcup K`. They let instance search supply hypotheses such as "every
$`G(t) \sqcup H` has finite index", for the steps $`G(t)` of a filtration, from $`H` having finite
index.

## Main results

* {forward}`Subgroup.finiteIndex_sup_left`, {forward}`Subgroup.finiteIndex_sup_right`: $`H \sqcup K`
  has finite index when $`H` or $`K` does, with additive forms
  {forward}`AddSubgroup.finiteIndex_sup_left` and {forward}`AddSubgroup.finiteIndex_sup_right`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] (H K : Subgroup G)

/-- $`H \sqcup K` has finite index when {lean}`H` does, since it contains {lean}`H`. -/
@[to_additive /-- $`H \sqcup K` has finite index when {lean}`H` does, since it contains {lean}`H`.
-/]
instance finiteIndex_sup_left [H.FiniteIndex] : (H ⊔ K).FiniteIndex :=
  finiteIndex_of_le le_sup_left

/-- $`H \sqcup K` has finite index when {lean}`K` does, since it contains {lean}`K`. -/
@[to_additive /-- $`H \sqcup K` has finite index when {lean}`K` does, since it contains {lean}`K`.
-/]
instance finiteIndex_sup_right [K.FiniteIndex] : (H ⊔ K).FiniteIndex :=
  finiteIndex_of_le le_sup_right

end Subgroup
