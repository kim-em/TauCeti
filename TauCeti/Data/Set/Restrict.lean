/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Preimages under a map restricted to a subset or preimage

The preimage of a set $`u \subseteq t` under {forward_lean}`Set.restrictPreimage t f` has the same
cardinality as the preimage of $`u` under $`f`, and is finite exactly when that preimage is; in
particular this holds for the fibres over points of $`t`. Dually, removing the preimage of a set
from the domain does not change the fibres over points outside that set.

For a preorder $`\beta` and $`b : t`, the points of $`f^{-1}(t)` sent by
{name}`Set.restrictPreimage` (for $`t` and $`f`) to at most $`b`, or below $`b`, are those sent by
$`f` to at most $`b`, or below $`b` ({forward}`Set.preimage_restrictPreimage_Iic`,
{forward}`Set.preimage_restrictPreimage_Iio`).

For a domain restriction {name}`Set.domRestrict` of $`f` to $`u`, the preimage of $`\{y\}` lies in
$`\{\langle x, hx\rangle\}` exactly when $`x` is the only point of $`u` sent to $`y`
({forward}`Set.preimage_domRestrict_singleton_subset_iff`), and the preimage of $`s` under the
inclusion of $`(s \setminus \{x\})^c` lies in $`\{x\}`
({forward}`Set.preimage_val_compl_diff_singleton_subset`).

For a proof $`h` of {forward_lean}`Set.MapsTo f s t`, the image in $`\alpha` of the preimage of
$`A \subseteq t` under {name}`Set.MapsTo.restrict` of $`h` is {forward_lean}`s ∩ f ⁻¹' A`
({forward}`Set.MapsTo.image_val_preimage_restrict`).
-/

public section

namespace Set

variable {α β : Type*} (t : Set β) {f : α → β}

/-- Restricting a map to the preimage of {lean}`t` does not change the cardinality of the preimage
of a subset of {lean}`t`. -/
@[simp] theorem ncard_preimage_restrictPreimage {u : Set t} :
    (t.restrictPreimage f ⁻¹' u).ncard = (f ⁻¹' (Subtype.val '' u)).ncard := by
  rw [← image_val_preimage_restrictPreimage, ncard_image_of_injective _ Subtype.val_injective]

/-- Restricting a map to the preimage of {lean}`t` does not change whether the preimage of a subset
of {lean}`t` is finite. -/
@[simp] theorem finite_preimage_restrictPreimage_iff {u : Set t} :
    (t.restrictPreimage f ⁻¹' u).Finite ↔ (f ⁻¹' (Subtype.val '' u)).Finite := by
  rw [← image_val_preimage_restrictPreimage, finite_image_iff Subtype.val_injective.injOn]

variable (f) in
/-- Removing the preimage of a set {lean}`Z` from a set {lean}`T` does not change the cardinality of
the part of {lean}`T` in a fiber over a point outside {lean}`Z`. -/
theorem natCard_fiber_sdiff_preimage {T : Set α} {Z : Set β} {y : β} (hy : y ∉ Z) :
    Nat.card {x // f x = y ∧ x ∈ T \ f ⁻¹' Z} = Nat.card {x // f x = y ∧ x ∈ T} :=
  Nat.card_congr <| Equiv.subtypeEquivRight fun x ↦ by grind

section Preorder

variable [Preorder β]

/-- For $`b : t`, the points of $`f^{-1}(t)` whose image in {lean}`t` is at most {lean}`b` are the
points of $`f^{-1}(\operatorname{Iic}(b))`. -/
@[simp]
theorem preimage_restrictPreimage_Iic (b : t) :
    t.restrictPreimage f ⁻¹' Iic b = Subtype.val ⁻¹' (f ⁻¹' Iic (b : β)) := by
  ext x
  simp [← Subtype.coe_le_coe]

/-- For $`b : t`, the points of $`f^{-1}(t)` whose image in {lean}`t` is below {lean}`b` are the
points of $`f^{-1}(\operatorname{Iio}(b))`. -/
@[simp]
theorem preimage_restrictPreimage_Iio (b : t) :
    t.restrictPreimage f ⁻¹' Iio b = Subtype.val ⁻¹' (f ⁻¹' Iio (b : β)) := by
  ext x
  simp [← Subtype.coe_lt_coe]

end Preorder

/-- The preimage of $`\{y\}` under {lean}`u.domRestrict f` is contained in
$`\{\langle x, hx\rangle\}` if and only if {lean}`x` is the only point of {lean}`u` sent to
{lean}`y`. -/
theorem preimage_domRestrict_singleton_subset_iff {u : Set α} {f : α → β} {x : α} {y : β}
    (hx : x ∈ u) :
    u.domRestrict f ⁻¹' {y} ⊆ {⟨x, hx⟩} ↔ ∀ z ∈ u, f z = y → z = x :=
  ⟨fun h z hz hfz ↦ congrArg Subtype.val (h (a := ⟨z, hz⟩) hfz),
    fun h z hz ↦ Subtype.ext (h z z.property hz)⟩

/-- The preimage of {lean}`s` under the subtype inclusion $`(s \setminus \{x\})^c \to \alpha` is
contained in $`\{x\}`. -/
theorem preimage_val_compl_diff_singleton_subset (s : Set α) (x : α) :
    (Subtype.val : ↥(s \ {x})ᶜ → α) ⁻¹' s ⊆ {⟨x, fun h ↦ h.2 rfl⟩} :=
  fun z hz ↦ Subtype.ext (by_contra fun h ↦ z.property ⟨hz, h⟩)

/-- For {lean}`h : MapsTo f s u`, the image in {lean}`α` of the preimage of $`A \subseteq u` under
{lean}`h.restrict` is the set of points of {lean}`s` that {lean}`f` sends into {lean}`A`. -/
theorem MapsTo.image_val_preimage_restrict {s : Set α} {u : Set β} (h : MapsTo f s u)
    (A : Set u) : Subtype.val '' (h.restrict f s u ⁻¹' A) = s ∩ f ⁻¹' (Subtype.val '' A) := by
  rw [← Subtype.image_preimage_coe, ← preimage_comp, ← h.restrict_commutes, preimage_comp,
    preimage_image_eq _ Subtype.val_injective]

end Set
