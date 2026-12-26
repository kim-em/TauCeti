/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Path
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopies inside a union of path components

Let $`S` be a union of path components of a space $`Y`: with every point it contains its path
component. A homotopy $`F` whose initial map lands in $`S` runs inside $`S` at all times, since each
point $`F(t, x)` is joined to $`F(0, x)` by the track of $`x`
({forward}`ContinuousMap.Homotopy.apply_mem`), and in particular a map homotopic to a map into $`S`
lands in $`S` ({forward}`ContinuousMap.Homotopic.apply_mem`). So two maps into $`S` that are
homotopic as maps into $`Y` are homotopic as maps into $`S`
({forward}`ContinuousMap.Homotopic.codRestrict`). For instance, the contractible free loops of a
space are the union of the path components of the constant loops, and a homotopy of families of free
loops starting at contractible loops is a homotopy of families of contractible loops. The analogue
for homotopies of paths in a single path component is
{name (scope := "TauCeti.Topology.PathComponent")}`TauCeti.homotopic_pathComponent_of_map_subtypeVal_homotopic`.

## Main definitions

* {forward}`ContinuousMap.Homotopy.codRestrict`: a homotopy between maps into $`S`, read in $`S`.

## Main results

* {forward}`ContinuousMap.Homotopy.apply_mem`: a homotopy starting in $`S` stays in $`S`.
* {forward}`ContinuousMap.Homotopic.apply_mem`: a map homotopic to a map with values in $`S` takes
  its values in $`S` as well.
* {forward}`ContinuousMap.Homotopic.codRestrict`: homotopic maps into $`Y` with values in $`S` are
  homotopic as maps into $`S`.
-/

public section

open unitInterval

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y}

namespace Homotopy

/-- *A homotopy starting in a union of path components stays there.* If {lean}`S` contains the path
component of each of its points and {lean}`f₀ x` lies in {lean}`S`, then so does {lean}`F (t, x)` at
every time {lean}`t` of a homotopy {lean}`F` from {lean}`f₀`. -/
theorem apply_mem {f₀ f₁ : C(X, Y)} (F : f₀.Homotopy f₁) (hS : ∀ y ∈ S, pathComponent y ⊆ S)
    {x : X} (hx : f₀ x ∈ S) (t : I) : F (t, x) ∈ S :=
  hS _ hx ((F.evalAt x).mem_pathComponent t)

/-- *A homotopy between maps into a union of path components, read in it.* For {lean}`S` containing
the path component of each of its points, a homotopy between the composites of $`f_0, f_1 : X \to S`
with the inclusion of {lean}`S` is a homotopy from {lean}`f₀` to {lean}`f₁`. -/
def codRestrict (hS : ∀ y ∈ S, pathComponent y ⊆ S) {f₀ f₁ : C(X, S)}
    (F : ((ContinuousMap.subtypeVal S).comp f₀).Homotopy ((ContinuousMap.subtypeVal S).comp f₁)) :
    f₀.Homotopy f₁ where
  toFun p := ⟨F p, F.apply_mem hS (f₀ p.2).property p.1⟩
  continuous_toFun := F.continuous.subtype_mk _
  map_zero_left x := Subtype.ext (F.apply_zero x)
  map_one_left x := Subtype.ext (F.apply_one x)

@[simp]
theorem coe_codRestrict_apply (hS : ∀ y ∈ S, pathComponent y ⊆ S) {f₀ f₁ : C(X, S)}
    (F : ((ContinuousMap.subtypeVal S).comp f₀).Homotopy ((ContinuousMap.subtypeVal S).comp f₁))
    (p : I × X) : (F.codRestrict hS p : Y) = F p :=
  (rfl)

end Homotopy

/-- *Homotopic maps take values in the same unions of path components.* If {lean}`f₀` is homotopic
to {lean}`f₁` and {lean}`f₀ x` lies in a set {lean}`S` containing the path component of each of its
points, then so does {lean}`f₁ x`. -/
theorem Homotopic.apply_mem {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁)
    (hS : ∀ y ∈ S, pathComponent y ⊆ S) {x : X} (hx : f₀ x ∈ S) : f₁ x ∈ S := by
  obtain ⟨F⟩ := h
  simpa using F.apply_mem hS hx 1

/-- *Homotopic maps into a union of path components are homotopic in it.* For {lean}`S` containing
the path component of each of its points, two maps $`X \to S` whose composites with the inclusion of
{lean}`S` are homotopic are homotopic. -/
theorem Homotopic.codRestrict (hS : ∀ y ∈ S, pathComponent y ⊆ S) {f₀ f₁ : C(X, S)}
    (h : ((ContinuousMap.subtypeVal S).comp f₀).Homotopic ((ContinuousMap.subtypeVal S).comp f₁)) :
    f₀.Homotopic f₁ :=
  h.map fun F ↦ F.codRestrict hS

end ContinuousMap
