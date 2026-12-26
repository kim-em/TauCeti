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
# Basic facts about continuous maps

For a nontrivial space $`Y`, the space $`C(X, Y)` of continuous maps is a subsingleton exactly when
$`X` is empty ({forward}`TauCeti.subsingleton_continuousMap_iff_isEmpty`). In particular, for a
nontrivial topological ring $`R`, the ring $`C(X, R)` is the zero ring exactly when $`X` is empty.

The iterates $`\varphi^n` of a continuous self-map $`\varphi`, as continuous maps, compose by adding
the numbers of iterations ({forward}`ContinuousMap.mk_iterate_comp_mk_iterate`).
-/

public section

namespace TauCeti

/-- For a nontrivial space {lean}`Y`, the continuous maps $`X \to Y` form a subsingleton exactly
when {lean}`X` is empty. -/
@[simp]
theorem subsingleton_continuousMap_iff_isEmpty {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nontrivial Y] : Subsingleton C(X, Y) ↔ IsEmpty X :=
  ⟨fun _ ↦ not_nonempty_iff.1 fun _ ↦ not_nontrivial C(X, Y) inferInstance,
    fun _ ↦ inferInstance⟩

end TauCeti

namespace ContinuousMap

/-- The composite of the iterates $`\varphi^m` and $`\varphi^n` of a continuous self-map {lean}`φ`,
as continuous maps, is the iterate {lean}`φ^[m + n]`. -/
theorem mk_iterate_comp_mk_iterate {X : Type*} [TopologicalSpace X] (φ : C(X, X)) (m n : ℕ) :
    (⟨φ^[m], φ.continuous.iterate m⟩ : C(X, X)).comp ⟨φ^[n], φ.continuous.iterate n⟩ =
      ⟨φ^[m + n], φ.continuous.iterate (m + n)⟩ :=
  ext fun z ↦ (Function.iterate_add_apply φ m n z).symm

end ContinuousMap
