/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Separation.Hausdorff
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of open sets

The product {forward_lean}`U ×ˢ V` of open sets $`U` of $`X` and $`V` of $`Y` is open in
$`X \times Y` ({name}`IsOpen.prod`). This file bundles it as an element of
{name (full := TopologicalSpace.Opens)}`Opens` of $`X \times Y` through an {name}`SProd` instance,
as Mathlib does for
{name (full := TopologicalSpace.Closeds) (scope := "Mathlib.Topology.Sets.Closeds")}`Closeds`,
{name (full := TopologicalSpace.Clopens) (scope := "Mathlib.Topology.Sets.Closeds")}`Clopens`,
{name (full := TopologicalSpace.Compacts) (scope := "Mathlib.Topology.Sets.Compacts")}`Compacts` and
{name (full := TopologicalSpace.CompactOpens) (scope := "Mathlib.Topology.Sets.Compacts")}`CompactOpens`.

## Main declarations

* {forward}`TopologicalSpace.Opens.instSProd`: the open set {forward_lean}`U ×ˢ V` of $`X \times Y`,
  with {forward (full := TopologicalSpace.Opens.coe_prod)}`coe_prod` and
  {forward (full := TopologicalSpace.Opens.mem_prod)}`mem_prod`.
* {forward}`TopologicalSpace.Opens.diagonalCompl`: the complement of the diagonal of a Hausdorff
  space $`X`, as an open set of $`X \times X`, with
  {forward (full := TopologicalSpace.Opens.coe_diagonalCompl)}`coe_diagonalCompl` and
  {forward (full := TopologicalSpace.Opens.mem_diagonalCompl)}`mem_diagonalCompl`.
* {forward}`TopologicalSpace.Opens.coe_top_prod`: the whole open set of $`X \times Y` is the product
  of the whole open sets.
* {forward}`TauCeti.prodIooOpens`: the product of a space with an open real interval.
-/

@[expose] public section

namespace TopologicalSpace.Opens

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The product {forward_lean}`U ×ˢ V` of open sets $`U` of {lean}`X` and $`V` of {lean}`Y`, as an
open set of $`X \times Y`. -/
instance instSProd : SProd (Opens X) (Opens Y) (Opens (X × Y)) where
  sprod U V := ⟨(U : Set X) ×ˢ (V : Set Y), U.isOpen.prod V.isOpen⟩

@[simp, norm_cast]
theorem coe_prod (U : Opens X) (V : Opens Y) :
    (U ×ˢ V : Opens (X × Y)) = (U : Set X) ×ˢ (V : Set Y) :=
  rfl

@[simp]
theorem mem_prod {U : Opens X} {V : Opens Y} {p : X × Y} : p ∈ U ×ˢ V ↔ p.1 ∈ U ∧ p.2 ∈ V :=
  Iff.rfl

/-- The complement of the diagonal of a Hausdorff space {lean}`X`, the pairs $`(x, y)` with
$`x \ne y`, as an open set of $`X \times X`. -/
def diagonalCompl (X : Type*) [TopologicalSpace X] [T2Space X] : Opens (X × X) :=
  ⟨(Set.diagonal X)ᶜ, isClosed_diagonal.isOpen_compl⟩

@[simp, norm_cast]
theorem coe_diagonalCompl (X : Type*) [TopologicalSpace X] [T2Space X] :
    (diagonalCompl X : Set (X × X)) = (Set.diagonal X)ᶜ :=
  rfl

@[simp]
theorem mem_diagonalCompl [T2Space X] {p : X × X} : p ∈ diagonalCompl X ↔ p.1 ≠ p.2 :=
  Iff.rfl

/-- The whole open set of $`X \times Y` is the product of the whole open sets of {lean}`X` and
{lean}`Y`. This is the hypothesis about the open set $`V` of the Schwartz kernel API for
distributions on the whole product space. -/
theorem coe_top_prod :
    ((⊤ : Opens (X × Y)) : Set (X × Y)) = ((⊤ : Opens X) : Set X) ×ˢ ((⊤ : Opens Y) : Set Y) := by
  simp

end TopologicalSpace.Opens

namespace TauCeti

open Set

/-- The product of a space with an open real interval, as an open subset of the product. -/
def prodIooOpens (M : Type*) [TopologicalSpace M] (a b : ℝ) : TopologicalSpace.Opens (M × ℝ) :=
  ⟨univ ×ˢ Ioo a b, isOpen_univ.prod isOpen_Ioo⟩

/-- Membership in a product strip depends only on the real coordinate. -/
@[simp]
theorem mem_prodIooOpens {M : Type*} [TopologicalSpace M] {a b : ℝ} {p : M × ℝ} :
    p ∈ prodIooOpens M a b ↔ a < p.2 ∧ p.2 < b := by
  simp [prodIooOpens]

end TauCeti
