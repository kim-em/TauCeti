/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Morphisms from affine schemes into basic opens

A morphism `x : T ⟶ X` from an affine scheme lands in the basic open `D(t)` of a global function
`t` of `X` exactly when the pullback of `t` is a unit of `Γ(T, ⊤)`
(`AlgebraicGeometry.Scheme.Hom.range_subset_basicOpen_iff`): the preimage of `D(t)` is the basic
open of the pullback, and on an affine scheme a basic open is everything only for a unit.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism from an affine scheme `T` lands in the basic open `D(t)` of a global function `t`
exactly when the pullback of `t` is a unit. -/
theorem range_subset_basicOpen_iff {T X : Scheme.{u}}
    [IsAffine T] (x : T ⟶ X) (t : Γ(X, ⊤)) :
    Set.range x ⊆ X.basicOpen t ↔ IsUnit (x.appTop t) := by
  have h := (isAffineOpen_top T).iSup_basicOpen_eq_self_iff (s := {x.appTop t})
  simp only [Set.mem_singleton_iff, iSup_subtype, iSup_iSup_eq_left,
    Ideal.span_singleton_eq_top] at h
  rw [← h, ← Scheme.preimage_basicOpen_top, Set.range_subset_iff, eq_top_iff]
  exact ⟨fun H y _ ↦ H y, fun H y ↦ H (Set.mem_univ y)⟩

end AlgebraicGeometry.Scheme.Hom
