/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about filters

A filter is closed under binary intersections, so its members, ordered by inclusion, are codirected.
Together with Mathlib's {name}`Filter.inhabitedMem`, this lets the members of a filter index a
colimit, for instance the neighbourhoods $`\{U \mid U \in \mathcal{N}^{s}(A)\}^{\mathrm{od}}` of a
set ordered by reverse inclusion.

## Main results

* {forward}`Filter.isCodirectedOrder_mem`: the members of a filter are codirected under inclusion.
* {forward}`Filter.le_of_eventually_le_and_le`: bounds $`a \le f x \le b` holding eventually along a
  nontrivial filter force $`a \le b`.
* {forward}`Filter.eventually_mem_map_val`: along the image of a filter on a subtype $`s`, points
  eventually lie in $`s`.
* {forward}`Equiv.symm_comp_eventuallyEq_iff`: the eventual form of {name}`Equiv.symm_comp_eq`,
  which moves an equivalence to the other side of an eventual equality.
-/

public section

namespace Filter

variable {α : Type*}

/-- The members of a filter are codirected under inclusion: the intersection of two members is a
member contained in both. -/
instance isCodirectedOrder_mem (f : Filter α) : IsCodirectedOrder {s : Set α // s ∈ f} :=
  ⟨fun s t ↦ ⟨⟨_, inter_mem s.property t.property⟩, Set.inter_subset_left, Set.inter_subset_right⟩⟩

/-- Bounds $`a \le f x \le b` holding eventually along a nontrivial filter force $`a \le b`. -/
theorem le_of_eventually_le_and_le {β : Type*} [Preorder β] {l : Filter α} [l.NeBot]
    {f : α → β} {a b : β} (h : ∀ᶠ x in l, a ≤ f x ∧ f x ≤ b) : a ≤ b :=
  let ⟨_, hx⟩ := h.exists
  hx.1.trans hx.2

/-- Along the image in {lean}`α` of a filter on the subtype {lean}`s`, points eventually lie in
{lean}`s`. -/
theorem eventually_mem_map_val {s : Set α} (l : Filter s) : ∀ᶠ x in map ((↑) : s → α) l, x ∈ s :=
  eventually_map.2 (Eventually.of_forall Subtype.property)

end Filter

namespace Equiv

variable {α β γ : Type*}

/-- The eventual form of {name}`Equiv.symm_comp_eq`: {lean}`e.symm ∘ g` agrees with {lean}`f` along
a filter exactly when {lean}`g` agrees with $`e \circ f` there. -/
theorem symm_comp_eventuallyEq_iff (e : β ≃ γ) {l : Filter α} {f : α → β} {g : α → γ} :
    e.symm ∘ g =ᶠ[l] f ↔ g =ᶠ[l] e ∘ f :=
  Filter.eventually_congr <| .of_forall fun _ ↦ e.symm_apply_eq

end Equiv
