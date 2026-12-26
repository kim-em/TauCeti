/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Homeomorphisms between members of a family at equal indices

For a family of topological spaces $`X : \iota \to \mathrm{Type}^*` and an equality of indices
$`h : i = j`, the cast $`X i \to X j` along {forward_lean}`congrArg X h` is a homeomorphism,
{forward}`Homeomorph.cast` applied to $`X` and $`h`. As for Mathlib's
{name (scope := "Mathlib.Topology.Algebra.Algebra.Equiv")}`ContinuousAlgEquiv.cast`, it takes an
equality of indices rather than an equality of types, so that the topologies on $`X(i)` and $`X(j)`
need not be compared.

These homeomorphisms are the identity at $`i = i` and compose and invert like the equalities they
are built from.

## Main definitions

* {forward}`Homeomorph.cast`: the homeomorphism $`X(i) \simeq_t X(j)` along an equality $`i = j` of
  indices.
-/

public section

namespace Homeomorph

variable {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)]

/-- {lean}`Equiv.cast (congrArg X h)` as a homeomorphism {lean}`X i ≃ₜ X j`, for an equality
$`h : i = j` of indices of a family of topological spaces. -/
def cast {i j : ι} (h : i = j) : X i ≃ₜ X j where
  toEquiv := Equiv.cast (congrArg X h)
  continuous_toFun := by cases h; exact continuous_id
  continuous_invFun := by cases h; exact continuous_id

@[simp]
theorem cast_toEquiv {i j : ι} (h : i = j) : (cast X h).toEquiv = Equiv.cast (congrArg X h) :=
  (rfl)

theorem cast_apply {i j : ι} (h : i = j) (x : X i) : cast X h x = _root_.cast (congrArg X h) x :=
  (rfl)

@[simp]
theorem cast_refl {i : ι} (h : i = i := rfl) : cast X h = Homeomorph.refl (X i) :=
  (rfl)

@[simp]
theorem cast_symm {i j : ι} (h : i = j) : (cast X h).symm = cast X h.symm := by
  cases h
  rfl

@[simp]
theorem cast_trans {i j k : ι} (h : i = j) (h' : j = k) :
    (cast X h).trans (cast X h') = cast X (h.trans h') := by
  cases h
  cases h'
  rfl

end Homeomorph
