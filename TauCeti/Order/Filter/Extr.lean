/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Extr
import scripts.DocRoles

set_option doc.verso true

/-!
# Minima on sublevels and images, infimum values, and maxima attaining a bound

A minimum on a sublevel transfers to the full admissible set. At an admissible minimizer, the
sublevel at the minimum value is the set of all minimizers, and in a conditionally complete lattice
that value equals $`\operatorname{sInf}(f '' S)`. When an upper bound of a function is attained, the
global maximizers are exactly the points attaining it ({forward}`TauCeti.isMaxOn_univ_iff_eq`).
Pullback objectives along a map $`p` also transfer {name}`IsMinOn`, feasible minimizers, and
attained-minimum existence identically between $`s` and $`p '' s`, and adding a constant preserves
{name}`IsMinOn` ({forward}`TauCeti.isMinOn_add_const`).
-/

public section

open Set

namespace TauCeti

/-- A minimum on a sublevel is a minimum on the whole set, provided its value is
below the sublevel threshold. -/
theorem isMinOn_sublevel_iff {X β : Type*} [LinearOrder β] {f : X → β}
    {S : Set X} {u : X} {b : β} (hu : f u ≤ b) :
    IsMinOn f {x ∈ S | f x ≤ b} u ↔ IsMinOn f S u := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ h hx.1⟩
  by_cases hb : f x ≤ b
  · exact h ⟨hx, hb⟩
  · exact hu.trans (le_of_not_ge hb)

/-- If some point attains an upper bound {lean}`M` of {lean}`f`, then {lean}`s` is a global
maximizer of {lean}`f` exactly when it attains {lean}`M`. -/
theorem isMaxOn_univ_iff_eq {X β : Type*} [PartialOrder β] {f : X → β} {M : β} {s : X}
    (hle : ∀ t, f t ≤ M) (hM : ∃ d, f d = M) : IsMaxOn f univ s ↔ f s = M :=
  ⟨fun h ↦ hM.elim fun d hd ↦ le_antisymm (hle s) (hd ▸ h (mem_univ d)), fun h t _ ↦ h ▸ hle t⟩

/-- At an admissible point of a set where {lean}`f` is bounded below, {lean}`IsMinOn f S u` holds
if and only if {lean}`f u` equals {lean}`sInf (f '' S)`. -/
theorem isMinOn_iff_eq_csInf {X β : Type*} [ConditionallyCompleteLattice β] {f : X → β}
    {S : Set X} {u : X} (hu : u ∈ S) (hb : BddBelow (f '' S)) :
    IsMinOn f S u ↔ f u = sInf (f '' S) :=
  ⟨fun h ↦ (h.isGLB hu).sInf_eq.symm,
    fun h _ hx ↦ h ▸ csInf_le hb (mem_image_of_mem f hx)⟩

/-- Adding a constant preserves {name}`IsMinOn`. -/
theorem isMinOn_add_const {X β : Type*} [Add β] [Preorder β] [AddRightMono β]
    [AddRightReflectLE β] (f : X → β) (c : β) (s : Set X) (a : X) :
    IsMinOn (fun x ↦ f x + c) s a ↔ IsMinOn f s a := by
  simp only [isMinOn_iff, add_le_add_iff_right]

/-- A point {lean}`p z` minimizes {lean}`f` on $`p '' s` if and only if {lean}`z` minimizes
$`f \circ p` on {lean}`s`. -/
theorem isMinOn_image_iff {X Y β : Type*} [Preorder β] {p : X → Y} {f : Y → β}
    {s : Set X} {z : X} :
    IsMinOn f (p '' s) (p z) ↔ IsMinOn (f ∘ p) s z := by
  simp only [isMinOn_iff, forall_mem_image, Function.comp_apply]

/-- A point {lean}`z` is a feasible minimizer of $`f \circ p` on {lean}`s` if and only if $`z \in s`
and {lean}`p z` is a feasible minimizer of {lean}`f` on $`p '' s`. -/
theorem mem_and_isMinOn_comp_iff {X Y β : Type*} [Preorder β] {p : X → Y} {f : Y → β}
    {s : Set X} {z : X} :
    (z ∈ s ∧ IsMinOn (f ∘ p) s z) ↔ z ∈ s ∧ p z ∈ p '' s ∧ IsMinOn f (p '' s) (p z) := by
  rw [isMinOn_image_iff]
  exact ⟨fun ⟨hz, hmin⟩ ↦ ⟨hz, mem_image_of_mem p hz, hmin⟩, fun ⟨hz, _, hmin⟩ ↦ ⟨hz, hmin⟩⟩

/-- An attained minimum of {lean}`f` on $`p '' s` exists if and only if an attained minimum of
$`f \circ p` on {lean}`s` exists. -/
theorem exists_mem_image_isMinOn_iff {X Y β : Type*} [Preorder β] {p : X → Y} {f : Y → β}
    {s : Set X} :
    (∃ y ∈ p '' s, IsMinOn f (p '' s) y) ↔ ∃ z ∈ s, IsMinOn (f ∘ p) s z := by
  simp only [exists_mem_image, isMinOn_image_iff]

end TauCeti

/-- Along a surjection {lean}`p`, {lean}`z` minimizes $`f \circ p` on {name}`univ` if and only if
{lean}`p z` minimizes {lean}`f` on {name}`univ`. -/
theorem Function.Surjective.isMinOn_univ_comp_iff {X Y β : Type*} [Preorder β] {p : X → Y}
    (hp : Function.Surjective p) (f : Y → β) (z : X) :
    IsMinOn (f ∘ p) univ z ↔ IsMinOn f univ (p z) := by
  rw [← TauCeti.isMinOn_image_iff, image_univ, hp.range_eq]

/-- At an admissible minimizer, the sublevel at its value is the full minimizer set. -/
theorem IsMinOn.minimizers_eq_sublevel {X β : Type*} [Preorder β] {f : X → β}
    {S : Set X} {u : X} (h : IsMinOn f S u) (hu : u ∈ S) :
    {x ∈ S | IsMinOn f S x} = {x ∈ S | f x ≤ f u} := by
  ext x
  exact ⟨fun hx ↦ ⟨hx.1, hx.2 hu⟩,
    fun hx ↦ ⟨hx.1, fun y hy ↦ hx.2.trans (h hy)⟩⟩

/-- At an admissible minimizer, the infimum {lean}`sInf (f '' S)` equals its value. -/
theorem IsMinOn.csInf_eq {X β : Type*} [ConditionallyCompleteLattice β] {f : X → β}
    {S : Set X} {u : X} (h : IsMinOn f S u) (hu : u ∈ S) :
    sInf (f '' S) = f u :=
  (h.isGLB hu).sInf_eq
