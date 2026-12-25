/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Cofinal
public import Mathlib.Order.UpperLower.Closure
import scripts.DocRoles

set_option doc.verso true

/-!
# Coinitial sets

A set $`s` in a preorder is coinitial when every element lies above some member of $`s`. This file
supplies the order-dual counterparts of Mathlib's {name}`IsCofinal.univ` and
{name}`IsCofinal.image`. It also shows that, for all $`p` and $`q`, the elements lying below both
$`p` and $`q` or having no common lower bound with one of them form a coinitial set. In forcing this
is a dense set of conditions, the _pair test_ of $`p` and $`q`.

In forcing, coinitial sets are the dense sets of conditions, and a map of conditions with coinitial
range is a dense map. Along such a map, coinitial sets transfer in both directions: the image of a
coinitial set under a monotone map with coinitial range is coinitial, and the conditions whose image
lies below a member of a coinitial set form a coinitial set when the map reflects the order and has
coinitial range. Composites of monotone maps with coinitial range have coinitial range. If $`s` is
coinitial, then for every $`q` the elements that lie in $`s` and below $`q`, or have no common lower
bound with $`q`, form a coinitial set: a filter meeting these sets has, below each of its members, a
member lying in $`s`. In a product $`\alpha \times \beta`, a product of coinitial sets, and so the
preimage of a coinitial set under either projection, is coinitial, and for a coinitial
$`D \subseteq \alpha \times \beta` and each $`b : \beta`, the first coordinates of the members of
$`D` with second coordinate below $`b` form a coinitial set; these are the tests that product
forcing puts on its first factor. Finally, the downward closure of a set $`t` is coinitial exactly
when every element has a common lower bound with a member of $`t`: in forcing, a set of conditions
is predense exactly when its downward closure is dense.

## Main results

* {forward}`IsCoinitial.univ`: the whole preorder is coinitial in itself.
* {forward}`isCoinitial_setOf_le_and_le_or_not_compatible`: the pair test of $`p` and $`q` is
  coinitial.
* {forward}`isCoinitial_setOf_le_or_not_compatible`: the test of a single $`q` is coinitial.
* {forward}`IsCoinitial.image`, {forward}`IsCoinitial.range_comp`: images of coinitial sets, and
  composites of maps with coinitial range.
* {forward}`IsCoinitial.preimage_lowerClosure`: pulling a coinitial set back along an
  order-reflecting map with coinitial range.
* {forward}`IsCoinitial.isCoinitial_setOf_mem_and_le_or_not_compatible`: the localized tests of a
  coinitial set are coinitial.
* {forward}`IsCoinitial.prod`, {forward}`IsCoinitial.preimage_fst`,
  {forward}`IsCoinitial.preimage_snd`,
  {forward}`IsCoinitial.isCoinitial_setOf_exists_le_mk_mem_left`: coinitial sets of a product of
  orders.
* {forward}`TauCeti.isCoinitial_lowerClosure_iff`,
  {forward}`TauCeti.isCoinitialFor_lowerClosure_iff`: coinitiality of a downward closure, that is,
  predensity.
-/

public section

open Set

variable {α β γ : Type*}

section Preorder

variable [Preorder α] [Preorder β] [Preorder γ]

/-- The whole preorder is coinitial in itself. -/
@[simp]
theorem IsCoinitial.univ : IsCoinitial (@univ α) :=
  fun a ↦ ⟨a, ⟨⟩, le_rfl⟩

/-- For all {lean}`p` and {lean}`q`, the elements $`r` that lie below both {lean}`p` and {lean}`q`,
or have no common lower bound with {lean}`p`, or have no common lower bound with {lean}`q`, form a
coinitial set. In forcing this is the dense _pair test_ of the conditions {lean}`p` and {lean}`q`.
For $`p = q` it consists of the elements below {lean}`q` or incompatible with {lean}`q`
({forward}`isCoinitial_setOf_le_or_not_compatible`). -/
theorem isCoinitial_setOf_le_and_le_or_not_compatible (p q : α) :
    IsCoinitial {r | (r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q} := fun t ↦ by
  by_cases hp : ∃ s, s ≤ t ∧ s ≤ p
  · obtain ⟨s, hst, hsp⟩ := hp
    by_cases hq : ∃ u, u ≤ s ∧ u ≤ q
    · obtain ⟨u, hus, huq⟩ := hq
      exact ⟨u, .inl ⟨hus.trans hsp, huq⟩, hus.trans hst⟩
    · exact ⟨s, .inr (.inr hq), hst⟩
  · exact ⟨t, .inr (.inl hp), le_rfl⟩

/-- For every {lean}`q`, the elements that lie below {lean}`q` or have no common lower bound with
{lean}`q` form a coinitial set. In forcing this is the dense _test_ of the condition {lean}`q`: the
pair test of {lean}`q` and {lean}`q` ({name}`isCoinitial_setOf_le_and_le_or_not_compatible`). -/
theorem isCoinitial_setOf_le_or_not_compatible (q : α) :
    IsCoinitial {r | r ≤ q ∨ ¬∃ s, s ≤ r ∧ s ≤ q} := fun t ↦ by
  by_cases h : ∃ s, s ≤ t ∧ s ≤ q
  · obtain ⟨s, hst, hsq⟩ := h
    exact ⟨s, .inl hsq, hst⟩
  · exact ⟨t, .inr h, le_rfl⟩

/-- The image of a coinitial set under a monotone map with coinitial range is coinitial. This is
the order dual of {name}`IsCofinal.image`. -/
theorem IsCoinitial.image {f : α → β} {s : Set α} (hs : IsCoinitial s) (hf : Monotone f)
    (hf' : IsCoinitial (range f)) : IsCoinitial (f '' s) :=
  IsCofinal.image (α := αᵒᵈ) (β := βᵒᵈ) hs hf.dual hf'

/-- The composite of two monotone maps with coinitial range has coinitial range. -/
theorem IsCoinitial.range_comp {ι : Sort*} {f : ι → β} {g : β → γ} (hg : IsCoinitial (range g))
    (hg' : Monotone g) (hf : IsCoinitial (range f)) : IsCoinitial (range (g ∘ f)) := by
  rw [Set.range_comp]
  exact hf.image hg' hg

/-- Along an order-reflecting map {lean}`f` with coinitial range, the elements whose image lies
below a member of a coinitial set {lean}`s` form a coinitial set. -/
theorem IsCoinitial.preimage_lowerClosure {s : Set β} (hs : IsCoinitial s) {f : α → β}
    (hf : ∀ a a', f a ≤ f a' → a ≤ a') (hf' : IsCoinitial (range f)) :
    IsCoinitial (f ⁻¹' lowerClosure s) := fun a ↦ by
  obtain ⟨b, hb, hba⟩ := hs (f a)
  obtain ⟨_, ⟨c, rfl⟩, hcb⟩ := hf' b
  exact ⟨c, ⟨b, hb, hcb⟩, hf c a (hcb.trans hba)⟩

/-- If {lean}`s` is coinitial, then for every {lean}`q` the elements that lie in {lean}`s` and below
{lean}`q`, or have no common lower bound with {lean}`q`, form a coinitial set. In forcing, for
{lean}`s` the range of a dense map, these sets localize the range below each member of a filter that
meets all of them. -/
theorem IsCoinitial.isCoinitial_setOf_mem_and_le_or_not_compatible {s : Set α}
    (hs : IsCoinitial s) (q : α) :
    IsCoinitial {r | (r ∈ s ∧ r ≤ q) ∨ ¬∃ t, t ≤ r ∧ t ≤ q} := fun a ↦ by
  by_cases h : ∃ t, t ≤ a ∧ t ≤ q
  · obtain ⟨t, hta, htq⟩ := h
    obtain ⟨r, hr, hrt⟩ := hs t
    exact ⟨r, .inl ⟨hr, hrt.trans htq⟩, hrt.trans hta⟩
  · exact ⟨a, .inr h, le_rfl⟩

end Preorder

/-! ### Products -/

section Prod

variable [LE α] [LE β]

/-- The product of two coinitial sets is coinitial in the product order. -/
theorem IsCoinitial.prod {s : Set α} {t : Set β} (hs : IsCoinitial s) (ht : IsCoinitial t) :
    IsCoinitial (s ×ˢ t) := fun x ↦
  let ⟨a, ha, hax⟩ := hs x.1
  let ⟨b, hb, hbx⟩ := ht x.2
  ⟨(a, b), ⟨ha, hb⟩, hax, hbx⟩

/-- If {lean}`D` is coinitial in $`\alpha \times \beta`, then for every {lean}`b`, the first
coordinates of the members of {lean}`D` whose second coordinate lies below {lean}`b` form a
coinitial set of {lean}`α`. In product forcing these are the tests on the first factor that make the
second-coordinate sections of {lean}`D` dense. -/
theorem IsCoinitial.isCoinitial_setOf_exists_le_mk_mem_left {D : Set (α × β)} (hD : IsCoinitial D)
    (b : β) : IsCoinitial {a | ∃ b' ≤ b, (a, b') ∈ D} := fun a ↦
  let ⟨x, hx, hxa, hxb⟩ := hD (a, b)
  ⟨x.1, ⟨x.2, hxb, hx⟩, hxa⟩

/-- If {lean}`D` is coinitial in $`\alpha \times \beta`, then for every {lean}`a`, the second
coordinates of the members of {lean}`D` whose first coordinate lies below {lean}`a` form a coinitial
set of {lean}`β`. -/
theorem IsCoinitial.isCoinitial_setOf_exists_le_mk_mem_right {D : Set (α × β)} (hD : IsCoinitial D)
    (a : α) : IsCoinitial {b | ∃ a' ≤ a, (a', b) ∈ D} := fun b ↦
  let ⟨x, hx, hxa, hxb⟩ := hD (a, b)
  ⟨x.2, ⟨x.1, hxa, hx⟩, hxb⟩

end Prod

/-- The elements of $`\alpha \times \beta` whose first coordinate lies in a coinitial set {lean}`s`
form a coinitial set. -/
theorem IsCoinitial.preimage_fst [LE α] [Preorder β] {s : Set α} (hs : IsCoinitial s) :
    IsCoinitial (Prod.fst ⁻¹' s : Set (α × β)) := by
  rw [← prod_univ]
  exact hs.prod .univ

/-- The elements of $`\alpha \times \beta` whose second coordinate lies in a coinitial set {lean}`t`
form a coinitial set. -/
theorem IsCoinitial.preimage_snd [Preorder α] [LE β] {t : Set β} (ht : IsCoinitial t) :
    IsCoinitial (Prod.snd ⁻¹' t : Set (α × β)) := by
  rw [← univ_prod]
  exact IsCoinitial.univ.prod ht

namespace TauCeti

variable [Preorder α]

/-- The downward closure of a set {lean}`t` is coinitial for the set {lean}`s`, every element of
{lean}`s` lying above a member of the downward closure, exactly when every element of {lean}`s` has
a common lower bound with a member of {lean}`t`. In forcing, for {lean}`s` equal to {name}`Set.Iic`
$`p` this says that {lean}`t` is _predense below $`p`_. -/
theorem isCoinitialFor_lowerClosure_iff {s t : Set α} :
    IsCoinitialFor s (lowerClosure t) ↔ ∀ q ∈ s, ∃ a ∈ t, ∃ r, r ≤ q ∧ r ≤ a := by
  simp only [IsCoinitialFor, SetLike.mem_coe, mem_lowerClosure]
  exact forall₂_congr fun _ _ ↦
    ⟨fun ⟨r, ⟨a, ha, hra⟩, hrq⟩ ↦ ⟨a, ha, r, hrq, hra⟩, fun ⟨a, ha, r, hrq, hra⟩ ↦
      ⟨r, ⟨a, ha, hra⟩, hrq⟩⟩

/-- The downward closure of a set {lean}`t` is coinitial exactly when every element has a common
lower bound with a member of {lean}`t`. In forcing, {lean}`t` is then _predense_: a set of
conditions is predense exactly when its downward closure is dense. -/
theorem isCoinitial_lowerClosure_iff {t : Set α} :
    IsCoinitial (lowerClosure t : Set α) ↔ ∀ q, ∃ a ∈ t, ∃ r, r ≤ q ∧ r ≤ a := by
  simpa only [IsCoinitial, IsCoinitialFor, mem_univ, forall_const] using
    isCoinitialFor_lowerClosure_iff (s := univ) (t := t)

end TauCeti
