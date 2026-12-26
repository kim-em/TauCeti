/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting the codomain of a continuous map

A continuous map $`f : C(X, Y)` taking all its values in a set $`s \subseteq Y` restricts to a
continuous map {name}`ContinuousMap.codRestrict` applied to $`f`, $`s` and $`hs`, of type
$`C(X, s)`, the bundled form of {name}`Set.codRestrict` and {name}`Continuous.codRestrict`. Followed
by the inclusion {forward}`ContinuousMap.subtypeVal` for $`s`, it is $`f` again.

## Main declarations

* {forward}`ContinuousMap.codRestrict`: the restriction of the codomain of a continuous map to a set
  containing its range.
* {forward}`ContinuousMap.subtypeVal_comp_codRestrict`: the restriction followed by the inclusion of
  the set is the original map.
-/

public section

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The restriction of the codomain of a continuous map $`f : C(X, Y)` to a set {lean}`s` containing
all its values. -/
def codRestrict (f : C(X, Y)) (s : Set Y) (hs : ∀ x, f x ∈ s) : C(X, s) :=
  ⟨s.codRestrict f hs, f.continuous.codRestrict hs⟩

/-- The values of the restriction of the codomain of {lean}`f` are those of {lean}`f`. -/
@[simp]
theorem coe_codRestrict_apply (f : C(X, Y)) (s : Set Y) (hs : ∀ x, f x ∈ s) (x : X) :
    (f.codRestrict s hs x : Y) = f x :=
  (rfl)

/-- The restriction of the codomain of {lean}`f`, followed by the inclusion of the set, is
{lean}`f`. -/
@[simp]
theorem subtypeVal_comp_codRestrict (f : C(X, Y)) (s : Set Y) (hs : ∀ x, f x ∈ s) :
    (subtypeVal s).comp (f.codRestrict s hs) = f :=
  ext fun _ ↦ rfl

end ContinuousMap
