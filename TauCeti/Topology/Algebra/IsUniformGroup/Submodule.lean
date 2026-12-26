/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The uniform structure on a submodule

A submodule carries the subspace uniformity, and both facts one needs about it hold for the
underlying subobject: {name}`Subgroup.isUniformGroup` gives the additive version for an
{name}`AddSubgroup`, and the countably generated uniformity is inherited by any subtype. Neither is
keyed on {name}`Submodule`, so typeclass search does not find either at $`\uparrow p`.

Mathlib works around the first by hand:
{module -checked}`Mathlib.Topology.Algebra.Module.FiniteDimension` installs
{name}`AddSubgroup.isUniformAddGroup` applied to {name}`Submodule.toAddSubgroup` of $`s` locally at
two separate proofs, once with {tactic}`let` and once with {tactic}`haveI`.

## Main results

* {forward}`Submodule.isUniformAddGroup`: $`\uparrow p` is a uniform additive group.
* {forward}`Submodule.isCountablyGenerated_uniformity`: $`\uparrow p` inherits a countably generated
  uniformity.

## Use

The open mapping theorems over a ring with a zero sequence of units state metrisability of a module
as a countably generated uniformity on a uniform additive group; for the target, completeness and
these two properties are what make it a Baire space. These instances let the theorems be applied
when one side is a submodule. A strict map is a map that is open onto its image, so strictness is a
statement about the corestriction of $`f` to its range, which is a submodule; this is
{name (scope := "Mathlib.Algebra.Module.Submodule.Range")}`LinearMap.rangeRestrict`
applied to $`f`. A closed submodule is complete by {name}`IsClosed.completeSpace_coe`, and
{name (scope := "TauCeti.RingTheory.Huber.ClosedSubmodule")}`TauCeti.Huber.isClosed_of_module_finite_topologicalClosure`
works inside the topological closure of a submodule to show that a submodule with module-finite
closure is closed, which gives the closedness of every submodule of a noetherian module over a
complete Tate ring (Wedhorn, *Adic Spaces*, Proposition 6.17).
-/

public section

open scoped Uniformity

namespace Submodule

/-- *A submodule of a uniform additive group is a uniform additive group.* This is
{name}`AddSubgroup.isUniformAddGroup` at {lean}`p.toAddSubgroup`, which typeclass search does not
reach from a {name}`Submodule`; Mathlib's
{Lean.Doc.module -checked}`Mathlib.Topology.Algebra.Module.FiniteDimension` supplies it by hand
twice. -/
instance isUniformAddGroup {A M : Type*} [Ring A] [AddCommGroup M] [UniformSpace M]
    [IsUniformAddGroup M] [Module A M] (p : Submodule A M) : IsUniformAddGroup p :=
  inferInstanceAs (IsUniformAddGroup p.toAddSubgroup)

/-- *A submodule inherits a countably generated uniformity*, since its uniformity is the one
comapped along the inclusion. This is the hypothesis the open mapping theorem states
metrisability as. -/
instance isCountablyGenerated_uniformity {A M : Type*} [Semiring A] [AddCommMonoid M]
    [UniformSpace M] [(𝓤 M).IsCountablyGenerated] [Module A M] (p : Submodule A M) :
    (𝓤 p).IsCountablyGenerated :=
  inferInstanceAs ((𝓤 (p : Set M)).IsCountablyGenerated)

end Submodule
