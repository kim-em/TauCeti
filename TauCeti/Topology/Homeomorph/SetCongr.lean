/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Homeomorphisms that retype points of subspaces

This file records how Mathlib's {name}`Homeomorph.setCongr`, the homeomorphism between the subtypes
of two equal sets, acts on points in both directions. It also identifies a subspace $`t` of $`X`
contained in $`s` with the subspace {forward_lean}`Subtype.val ⁻¹' t` of $`s`, and the fibre
{forward_lean}`f ⁻¹' {y}` of a map with the subtype $`\{x \mid f(x) = y\}`.

## Main results

* {forward}`Homeomorph.setCongr_apply`: {name (full := Homeomorph.setCongr)}`setCongr` retypes a
  point without moving it.
* {forward}`Homeomorph.setCongr_symm_apply`: its inverse also retypes a point without moving it.
* {forward}`Homeomorph.Set.preimageVal`: for $`t \subseteq s`, the subspace
  {forward_lean}`Subtype.val ⁻¹' t` of $`s` is homeomorphic to $`t`.
* {forward}`Homeomorph.Set.preimageSingleton`: the fibre {forward_lean}`f ⁻¹' {y}` of a map from a
  topological space is homeomorphic to the subtype $`\{x \mid f(x) = y\}`.
-/

public section

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X]

/-- {name}`Homeomorph.setCongr` retypes a point without moving it. This is the homeomorphism
counterpart of Mathlib's {name}`Set.equivOfEq_apply`, which does not match through the homeomorphism
constructor. -/
@[simp]
theorem setCongr_apply {s t : Set X} (h : s = t) (x : s) :
    setCongr h x = ⟨x, h ▸ x.property⟩ :=
  rfl

/-- The inverse of {name}`Homeomorph.setCongr` retypes a point without moving it. This is the
homeomorphism counterpart of Mathlib's {name}`Set.equivOfEq_symm_apply`. -/
@[simp]
theorem setCongr_symm_apply {s t : Set X} (h : s = t) (x : t) :
    (setCongr h).symm x = ⟨x, h.symm ▸ x.property⟩ :=
  rfl

/-- For $`t \subseteq s`, the subspace {lean}`Subtype.val ⁻¹' t` of {lean}`s` is homeomorphic to
{lean}`t`. This is the homeomorphism counterpart of Mathlib's
{name}`Equiv.subtypeSubtypeEquivSubtype`. -/
def Set.preimageVal {s t : Set X} (h : t ⊆ s) : (Subtype.val ⁻¹' t : Set s) ≃ₜ t where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- {name}`Homeomorph.Set.preimageVal` forgets the larger set {lean}`s`. -/
@[simp]
theorem Set.preimageVal_apply {s t : Set X} (h : t ⊆ s) (x : (Subtype.val ⁻¹' t : Set s)) :
    Set.preimageVal h x = ⟨x.val.val, x.property⟩ :=
  (rfl)

/-- The inverse of {name}`Homeomorph.Set.preimageVal` views a point of {lean}`t` as a point of
{lean}`s`. -/
@[simp]
theorem Set.preimageVal_symm_apply {s t : Set X} (h : t ⊆ s) (x : t) :
    (Set.preimageVal h).symm x = ⟨⟨x.val, h x.property⟩, x.property⟩ :=
  (rfl)

/-- The fibre {lean}`f ⁻¹' {y}` of a map from a topological space, with its subspace topology, is
homeomorphic to the subtype {lean}`{x // f x = y}`. -/
def Set.preimageSingleton {Y : Type*} (f : X → Y) (y : Y) : (f ⁻¹' {y}) ≃ₜ {x // f x = y} :=
  (Homeomorph.refl X).subtype fun _ ↦ Set.mem_singleton_iff

/-- {name}`Homeomorph.Set.preimageSingleton` does not move points. -/
@[simp]
theorem Set.preimageSingleton_apply_coe {Y : Type*} (f : X → Y) (y : Y) (x : f ⁻¹' {y}) :
    (Set.preimageSingleton f y x : X) = x :=
  (rfl)

/-- The inverse of {name}`Homeomorph.Set.preimageSingleton` does not move points. -/
@[simp]
theorem Set.preimageSingleton_symm_apply_coe {Y : Type*} (f : X → Y) (y : Y)
    (x : {x // f x = y}) : ((Set.preimageSingleton f y).symm x : X) = x :=
  (rfl)

end Homeomorph
