/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Sets.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# The inclusion of an open set as a continuous map

An open set $`U`, an element of {name}`TopologicalSpace.Opens` $`X`, coerces to the type of its
points, and the inclusion of that type into $`X` is continuous. Mathlib bundles the inclusion of a
set $`s` as {name}`ContinuousMap.subtypeVal` $`s`, but for {forward_lean}`s = ↑U` its source is the
subtype of the set {forward_lean}`↑U`, not the coerced type $`U`, so its simp lemma does not fire on
points of $`U`. This file bundles the inclusion with source $`U`.

## Main declarations

* {forward}`TopologicalSpace.Opens.subtypeVal` $`U`: the inclusion $`U \to X` of an open set, as a
  continuous map, with the simp lemma {forward}`TopologicalSpace.Opens.subtypeVal_apply`.
-/

public section

namespace TopologicalSpace.Opens

variable {X : Type*} [TopologicalSpace X]

/-- The inclusion of an open set {lean}`U` into {lean}`X`, as a continuous map on the subtype of
{lean}`U`. Unlike {name}`ContinuousMap.subtypeVal`, whose source is the subtype of the set
{lean}`↑U`, its simp lemma {forward}`TopologicalSpace.Opens.subtypeVal_apply` applies to points of
{lean}`U`. Its body is exposed so that {lean}`⇑U.subtypeVal` is definitionally {name}`Subtype.val`,
the map along which {name}`TopologicalSpace.Opens.isOpenEmbedding'` and the constructions built on
it are stated. -/
@[expose] def subtypeVal (U : Opens X) : C(U, X) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

@[simp]
theorem subtypeVal_apply (U : Opens X) (z : U) : U.subtypeVal z = z :=
  rfl

end TopologicalSpace.Opens
