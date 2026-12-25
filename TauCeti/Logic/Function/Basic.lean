/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about functions

Two distinct dependent functions witness that their domain is nonempty
({forward}`Function.nonempty_of_ne`). A function that is a retract of a bijection is bijective
({forward}`Function.bijective_of_retract`). A map into a subtype whose values are those of an
injective map is injective ({forward}`Function.Injective.of_val_eq`). A coordinatewise map
{forward_lean}`Pi.map f` between products of nonempty types is surjective, or bijective, exactly
when every $`f(i)` is ({forward}`Pi.map_surjective`, {forward}`Pi.map_bijective`), complementing
Mathlib's {name}`Pi.map_injective`.

If the range of $`b` lies in the range of $`a`, then $`b` factors through $`a` as
$`a \circ (\operatorname{invFun}(a) \circ b) = b`
({forward}`Function.comp_invFun_comp_of_range_subset`). If moreover $`a` is injective and
{forward_lean (ns := Function)}`Set.range b = Set.range a ∩ W`, then
$`\operatorname{invFun}(a) \circ b` has range $`a^{-1}(W)`
({forward}`Function.Injective.range_invFun_comp`).
-/

public section

namespace Function

/-- Two distinct dependent functions witness that their domain is nonempty. -/
theorem nonempty_of_ne {α : Sort*} {β : α → Sort*} {f₁ f₂ : ∀ a, β a} (h : f₁ ≠ f₂) :
    Nonempty α :=
  Classical.byContradiction fun hn ↦ h (funext fun a ↦ (hn ⟨a⟩).elim)

/-- A map {lean}`Φ` that is a retract of a bijection {lean}`Φ'` is bijective: if {lean}`a`,
{lean}`b` embed the source and target of {lean}`Φ` into those of {lean}`Φ'` with retractions
{lean}`c`, {lean}`d`, {lean}`Φ'` restricts to {lean}`Φ` along them in both directions. -/
theorem bijective_of_retract {A B A' B' : Type*} {Φ : A → B} {Φ' : A' → B'} {a : A → A'}
    {c : A' → A} {b : B → B'} {d : B' → B} (hΦ' : Bijective Φ')
    (ha : ∀ z, Φ' (a z) = b (Φ z)) (hb : ∀ z, Φ (c z) = d (Φ' z)) (hc : LeftInverse c a)
    (hd : LeftInverse d b) : Bijective Φ :=
  ⟨fun z z' h ↦ by rw [← hc z, ← hc z', hΦ'.1 ((ha z).trans (h ▸ (ha z').symm))],
    fun g ↦ by
      obtain ⟨z, hz⟩ := hΦ'.2 (b g)
      exact ⟨c z, by rw [hb, hz, hd]⟩⟩

/-- A map {lean}`g` into a subtype is injective when its values are those of an injective map
{lean}`f`. -/
theorem Injective.of_val_eq {α β : Sort*} {p : β → Prop} {f : α → β} {g : α → Subtype p}
    (hf : Injective f) (h : ∀ a, (g a : β) = f a) : Injective g :=
  fun a b hab => hf (by rw [← h, ← h, hab])

section invFun

open Set

variable {A B C : Type*} [Nonempty A] {a : A → C} {b : B → C}

/-- If the range of {lean}`b` lies in the range of {lean}`a`, then {lean}`b` factors through
{lean}`a` as {lean}`a ∘ (invFun a ∘ b) = b`. -/
theorem comp_invFun_comp_of_range_subset (h : range b ⊆ range a) : a ∘ (invFun a ∘ b) = b :=
  funext fun y ↦ invFun_eq (h (mem_range_self y))

/-- If {lean}`a` is injective and {lean}`range b = range a ∩ W`, then {lean}`invFun a ∘ b` has range
$`a^{-1}(W)`. -/
theorem Injective.range_invFun_comp (ha : Injective a) {W : Set C} (h : range b = range a ∩ W) :
    range (invFun a ∘ b) = a ⁻¹' W := by
  have hab := comp_invFun_comp_of_range_subset (h.trans_le inter_subset_left)
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    exact ((congrFun hab y).symm ▸ h.le (mem_range_self y)).2
  · obtain ⟨y, hy⟩ := h.ge ⟨mem_range_self x, hx⟩
    exact ⟨y, by rw [comp_apply, hy, leftInverse_invFun ha]⟩

end invFun

end Function

namespace Pi

variable {ι : Sort*} {α β : ι → Sort*} {f : ∀ i, α i → β i}

/-- A coordinatewise map onto a product of nonempty types is surjective exactly when every
coordinate map is. -/
@[simp]
theorem map_surjective [∀ i, Nonempty (β i)] :
    Function.Surjective (Pi.map f) ↔ ∀ i, Function.Surjective (f i) where
  mp h i y := by
    classical
    obtain ⟨x, hx⟩ := h (Function.update (fun i ↦ Classical.choice inferInstance) i y)
    exact ⟨x i, by simpa using congrFun hx i⟩
  mpr := .piMap

/-- A coordinatewise map between products of nonempty types is bijective exactly when every
coordinate map is. -/
@[simp]
theorem map_bijective [∀ i, Nonempty (α i)] :
    Function.Bijective (Pi.map f) ↔ ∀ i, Function.Bijective (f i) := by
  have (i : ι) : Nonempty (β i) := (‹∀ i, Nonempty (α i)› i).map (f i)
  simp only [Function.Bijective, Pi.map_injective, map_surjective, forall_and]

end Pi
