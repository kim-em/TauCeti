/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Order.Monotone.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Strict monotonicity near a point

A function $`f` between orders is _strictly monotone at $`a`_ ({forward}`TauCeti.StrictMonoAt`
applied to $`f` and $`a`) when it is strictly monotone on a neighbourhood of $`a`, and _strictly
antitone at $`a`_ ({forward}`TauCeti.StrictAntiAt` applied to $`f` and $`a`) when it is strictly
antitone on one.

A function cannot be both on a set with two points
({name}`Set.Nontrivial.not_strictMonoOn_and_strictAntiOn`), so it cannot be both at a point that is
not isolated. On a densely ordered conditionally complete linear order, a function continuous and
injective near $`a` is one of the two at $`a`, by {name}`ContinuousOn.strictMonoOn_of_injOn_Icc'`.
If $`g = h \circ \tau` near $`a`, and each of $`\tau` at $`a` and $`h` at $`\tau a` is strictly
monotone or strictly antitone, then $`g` is strictly monotone at $`a` exactly when $`h` and $`\tau`
go in the same direction.

## Main results

* {forward}`TauCeti.strictMonoAt_iff`, {forward}`StrictMonoOn.strictMonoAt`: the definition, and how
  to obtain the predicate from monotonicity on a neighbourhood; likewise for
  {forward (full := TauCeti.StrictAntiAt)}`StrictAntiAt`.
* {forward}`TauCeti.strictMonoAt_toDual_comp_iff`, {forward}`TauCeti.strictAntiAt_toDual_comp_iff`:
  reversing the order of the codomain swaps the two predicates.
* {forward}`Filter.EventuallyEq.strictMonoAt_iff`: functions equal near $`a` have the same direction
  at $`a`.
* {forward}`TauCeti.StrictMonoAt.comp`: the composite of functions strictly monotone at the right
  points is strictly monotone; similarly with one or both strictly antitone.
* {forward}`TauCeti.strictMonoAt_or_strictAntiAt`: a function continuous and injective on a
  neighbourhood of $`a` is strictly monotone or strictly antitone at $`a`.
* {forward}`TauCeti.not_strictMonoAt_and_strictAntiAt`: no function is both at a point that is not
  isolated.
* {forward}`TauCeti.strictMonoAt_iff_of_eventuallyEq_comp`: the direction of a composite.
-/

public section

open Filter OrderDual Set Topology

namespace TauCeti

variable {α β γ : Type*}

section Defs

variable [TopologicalSpace α] [Preorder α] [Preorder β]

/-- {lean}`f` is strictly monotone at {lean}`a`: it is strictly monotone on some neighbourhood of
{lean}`a`. -/
def StrictMonoAt (f : α → β) (a : α) : Prop := ∃ s ∈ 𝓝 a, StrictMonoOn f s

/-- {lean}`f` is strictly antitone at {lean}`a`: it is strictly antitone on some neighbourhood of
{lean}`a`. -/
def StrictAntiAt (f : α → β) (a : α) : Prop := ∃ s ∈ 𝓝 a, StrictAntiOn f s

/-- Unfolds {name}`StrictMonoAt`. -/
theorem strictMonoAt_iff {f : α → β} {a : α} : StrictMonoAt f a ↔ ∃ s ∈ 𝓝 a, StrictMonoOn f s :=
  Iff.rfl

/-- Unfolds {name}`StrictAntiAt`. -/
theorem strictAntiAt_iff {f : α → β} {a : α} : StrictAntiAt f a ↔ ∃ s ∈ 𝓝 a, StrictAntiOn f s :=
  Iff.rfl

/-- {lean}`toDual ∘ f` is strictly monotone at {lean}`a` if and only if {lean}`f` is strictly
antitone at {lean}`a`. -/
@[simp]
theorem strictMonoAt_toDual_comp_iff {f : α → β} {a : α} :
    StrictMonoAt (toDual ∘ f : α → βᵒᵈ) a ↔ StrictAntiAt f a :=
  Iff.rfl

/-- {lean}`toDual ∘ f` is strictly antitone at {lean}`a` if and only if {lean}`f` is strictly
monotone at {lean}`a`. -/
@[simp]
theorem strictAntiAt_toDual_comp_iff {f : α → β} {a : α} :
    StrictAntiAt (toDual ∘ f : α → βᵒᵈ) a ↔ StrictMonoAt f a :=
  Iff.rfl

/-- A function equal near {lean}`a` to one strictly monotone at {lean}`a` is strictly monotone at
{lean}`a`. -/
theorem StrictMonoAt.congr_of_eventuallyEq {f g : α → β} {a : α} (hf : StrictMonoAt f a)
    (hfg : f =ᶠ[𝓝 a] g) : StrictMonoAt g a := by
  obtain ⟨t, ht, hf⟩ := hf
  exact ⟨t ∩ {x | f x = g x}, inter_mem ht hfg, (hf.mono inter_subset_left).congr fun _ hx ↦ hx.2⟩

/-- A function equal near {lean}`a` to one strictly antitone at {lean}`a` is strictly antitone at
{lean}`a`. -/
theorem StrictAntiAt.congr_of_eventuallyEq {f g : α → β} {a : α} (hf : StrictAntiAt f a)
    (hfg : f =ᶠ[𝓝 a] g) : StrictAntiAt g a := by
  obtain ⟨t, ht, hf⟩ := hf
  exact ⟨t ∩ {x | f x = g x}, inter_mem ht hfg, (hf.mono inter_subset_left).congr fun _ hx ↦ hx.2⟩

end Defs

end TauCeti

section Intro

variable {α β : Type*} [TopologicalSpace α] [Preorder α] [Preorder β] {f : α → β} {s : Set α}
  {a : α}

/-- A function strictly monotone on a neighbourhood of {lean}`a` is strictly monotone at {lean}`a`.
-/
theorem StrictMonoOn.strictMonoAt (hf : StrictMonoOn f s) (hs : s ∈ 𝓝 a) :
    TauCeti.StrictMonoAt f a :=
  ⟨s, hs, hf⟩

/-- A function strictly antitone on a neighbourhood of {lean}`a` is strictly antitone at {lean}`a`.
-/
theorem StrictAntiOn.strictAntiAt (hf : StrictAntiOn f s) (hs : s ∈ 𝓝 a) :
    TauCeti.StrictAntiAt f a :=
  ⟨s, hs, hf⟩

/-- A strictly monotone function is strictly monotone at every point. -/
theorem StrictMono.strictMonoAt (hf : StrictMono f) (a : α) : TauCeti.StrictMonoAt f a :=
  hf.strictMonoOn univ |>.strictMonoAt univ_mem

/-- A strictly antitone function is strictly antitone at every point. -/
theorem StrictAnti.strictAntiAt (hf : StrictAnti f) (a : α) : TauCeti.StrictAntiAt f a :=
  hf.strictAntiOn univ |>.strictAntiAt univ_mem

/-- Functions equal near {lean}`a` are both or neither strictly monotone at {lean}`a`. -/
theorem Filter.EventuallyEq.strictMonoAt_iff {g : α → β} (hfg : f =ᶠ[𝓝 a] g) :
    TauCeti.StrictMonoAt f a ↔ TauCeti.StrictMonoAt g a :=
  ⟨(·.congr_of_eventuallyEq hfg), (·.congr_of_eventuallyEq hfg.symm)⟩

/-- Functions equal near {lean}`a` are both or neither strictly antitone at {lean}`a`. -/
theorem Filter.EventuallyEq.strictAntiAt_iff {g : α → β} (hfg : f =ᶠ[𝓝 a] g) :
    TauCeti.StrictAntiAt f a ↔ TauCeti.StrictAntiAt g a :=
  ⟨(·.congr_of_eventuallyEq hfg), (·.congr_of_eventuallyEq hfg.symm)⟩

end Intro

namespace TauCeti

variable {α β γ : Type*}

section Comp

variable [TopologicalSpace α] [Preorder α] [TopologicalSpace β] [Preorder β] [Preorder γ]
  {h : β → γ} {τ : α → β} {a : α}

/-- The composite of a function strictly monotone at {lean}`τ a` with a function {lean}`τ`
continuous and strictly monotone at {lean}`a` is strictly monotone at {lean}`a`. -/
theorem StrictMonoAt.comp (hh : StrictMonoAt h (τ a)) (hτ : StrictMonoAt τ a)
    (hτc : ContinuousAt τ a) : StrictMonoAt (h ∘ τ) a := by
  obtain ⟨⟨V, hV, hhV⟩, ⟨W, hW, hτW⟩⟩ := And.intro hh hτ
  exact (hhV.comp (hτW.mono inter_subset_left) fun _ hx ↦ hx.2).strictMonoAt
    (inter_mem hW (hτc.preimage_mem_nhds hV))

/-- The composite of a function strictly monotone at {lean}`τ a` with a function {lean}`τ`
continuous and strictly antitone at {lean}`a` is strictly antitone at {lean}`a`. -/
theorem StrictMonoAt.comp_strictAntiAt (hh : StrictMonoAt h (τ a)) (hτ : StrictAntiAt τ a)
    (hτc : ContinuousAt τ a) : StrictAntiAt (h ∘ τ) a := by
  obtain ⟨⟨V, hV, hhV⟩, ⟨W, hW, hτW⟩⟩ := And.intro hh hτ
  exact (hhV.comp_strictAntiOn (hτW.mono inter_subset_left) fun _ hx ↦ hx.2).strictAntiAt
    (inter_mem hW (hτc.preimage_mem_nhds hV))

/-- The composite of a function strictly antitone at {lean}`τ a` with a function {lean}`τ`
continuous and strictly monotone at {lean}`a` is strictly antitone at {lean}`a`. -/
theorem StrictAntiAt.comp_strictMonoAt (hh : StrictAntiAt h (τ a)) (hτ : StrictMonoAt τ a)
    (hτc : ContinuousAt τ a) : StrictAntiAt (h ∘ τ) a := by
  obtain ⟨⟨V, hV, hhV⟩, ⟨W, hW, hτW⟩⟩ := And.intro hh hτ
  exact (hhV.comp_strictMonoOn (hτW.mono inter_subset_left) fun _ hx ↦ hx.2).strictAntiAt
    (inter_mem hW (hτc.preimage_mem_nhds hV))

/-- The composite of a function strictly antitone at {lean}`τ a` with a function {lean}`τ`
continuous and strictly antitone at {lean}`a` is strictly monotone at {lean}`a`. -/
theorem StrictAntiAt.comp (hh : StrictAntiAt h (τ a)) (hτ : StrictAntiAt τ a)
    (hτc : ContinuousAt τ a) : StrictMonoAt (h ∘ τ) a := by
  obtain ⟨⟨V, hV, hhV⟩, ⟨W, hW, hτW⟩⟩ := And.intro hh hτ
  exact (hhV.comp (hτW.mono inter_subset_left) fun _ hx ↦ hx.2).strictMonoAt
    (inter_mem hW (hτc.preimage_mem_nhds hV))

end Comp

/-- A function continuous and injective on a neighbourhood of {lean}`a` is strictly monotone or
strictly antitone at {lean}`a`. -/
theorem strictMonoAt_or_strictAntiAt [ConditionallyCompleteLinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [DenselyOrdered α] [LinearOrder β] [TopologicalSpace β]
    [OrderClosedTopology β] {f : α → β} {a : α} {s : Set α} (hs : s ∈ 𝓝 a)
    (hc : ContinuousOn f s) (hi : InjOn f s) : StrictMonoAt f a ∨ StrictAntiAt f a := by
  obtain ⟨b, c, hbc, hI, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hs
  exact ((hc.mono hsub).strictMonoOn_of_injOn_Icc' (hbc.1.trans hbc.2) (hi.mono hsub)).imp
    (·.strictMonoAt hI) (·.strictAntiAt hI)

/-- A function is not both strictly monotone and strictly antitone at a point that is not
isolated. -/
theorem not_strictMonoAt_and_strictAntiAt [LinearOrder α] [TopologicalSpace α] [Preorder β]
    {f : α → β} {a : α} [(𝓝[≠] a).NeBot] : ¬(StrictMonoAt f a ∧ StrictAntiAt f a) := by
  rintro ⟨hm, ha⟩
  obtain ⟨s, hs, hm⟩ := strictMonoAt_iff.1 hm
  obtain ⟨t, ht, ha⟩ := strictAntiAt_iff.1 ha
  -- A point of `s ∩ t` other than `a` makes `s ∩ t` nontrivial.
  have hst' : s ∩ t ∩ {a}ᶜ ∈ 𝓝[≠] a :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hs ht)) self_mem_nhdsWithin
  obtain ⟨x, hx, hxa⟩ := Filter.nonempty_of_mem hst'
  have hst : (s ∩ t).Nontrivial := ⟨a, mem_of_mem_nhds (inter_mem hs ht), x, hx, Ne.symm hxa⟩
  exact hst.not_strictMonoOn_and_strictAntiOn
    ⟨hm.mono inter_subset_left, ha.mono inter_subset_right⟩

/-- *The direction of a composite.* If $`g = h \circ \tau` near {lean}`a`, and {lean}`τ` at
{lean}`a` and {lean}`h` at {lean}`τ a` are each strictly monotone or strictly antitone, then
{lean}`g` is strictly monotone at {lean}`a` exactly when {lean}`h` and {lean}`τ` have the same
direction. -/
theorem strictMonoAt_iff_of_eventuallyEq_comp [LinearOrder α] [TopologicalSpace α]
    [LinearOrder β] [TopologicalSpace β] [Preorder γ] {g : α → γ} {h : β → γ} {τ : α → β} {a : α}
    [(𝓝[≠] a).NeBot] [(𝓝[≠] τ a).NeBot] (hg : g =ᶠ[𝓝 a] h ∘ τ) (hτc : ContinuousAt τ a)
    (hτ : StrictMonoAt τ a ∨ StrictAntiAt τ a) (hh : StrictMonoAt h (τ a) ∨ StrictAntiAt h (τ a)) :
    StrictMonoAt g a ↔ (StrictMonoAt h (τ a) ↔ StrictMonoAt τ a) := by
  rw [hg.strictMonoAt_iff]
  have hgτ := not_strictMonoAt_and_strictAntiAt (f := τ) (a := a)
  have hgh := not_strictMonoAt_and_strictAntiAt (f := h) (a := τ a)
  have hgg := not_strictMonoAt_and_strictAntiAt (f := h ∘ τ) (a := a)
  rcases hh with hh | hh <;> rcases hτ with hτ | hτ
  · have := hh.comp hτ hτc
    tauto
  · have := hh.comp_strictAntiAt hτ hτc
    tauto
  · have := hh.comp_strictMonoAt hτ hτc
    tauto
  · have := hh.comp hτ hτc
    tauto

end TauCeti
