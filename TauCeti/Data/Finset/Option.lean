/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Option
public import Mathlib.Order.Monotone.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Monotone maps on the subsets of {forward_lean}`Option α`

A subset of {forward_lean}`Option α` is a subset $`s` of $`\alpha`, embedded through {name}`some`,
together with the choice of whether {name}`none` belongs to it. Accordingly, a monotone map $`f` on
{forward_lean}`Finset (Option α)` is the same as a pair $`g \le h` of monotone maps on
{forward_lean}`Finset α`: $`g(s) = f(\operatorname{map}(\operatorname{some}, s))` and
$`h(s) = f(\operatorname{insertNone}(s))`. Iterating this over
{forward_lean}`Option (Fin n) ≃ Fin (n + 1)` describes monotone Boolean functions of $`n + 1`
variables through pairs of monotone Boolean functions of $`n` variables, which gives the standard
recursion for Dedekind numbers.

The file also records how erasing an element interacts with {name}`Finset.eraseNone` and
{name}`Finset.insertNone`.

## Main definitions

* {forward}`Finset.monotoneOptionEquiv`: monotone maps on {forward_lean}`Finset (Option α)`
  correspond to pairs $`g \le h` of monotone maps on {forward_lean}`Finset α`.

## Main results

* {forward}`Finset.eraseNone_erase_some`, {forward}`Finset.insertNone_erase_some`,
  {forward}`Finset.insertNone_erase_none`, {forward}`Finset.insertNone_erase_eraseNone`: erasing an
  element commutes with {name}`Finset.eraseNone` and {name}`Finset.insertNone`.
-/

public section

namespace Finset

variable {α β : Type*} [DecidableEq α] [Preorder β]

/-- Monotone maps on the subsets of {lean}`Option α` correspond to pairs $`g \le h` of monotone maps
on the subsets of {lean}`α`: $`g` records the values on the subsets not containing {name}`none`, and
$`h` those on the subsets containing it. -/
def monotoneOptionEquiv :
    {f : Finset (Option α) → β // Monotone f} ≃
      {p : {g : Finset α → β // Monotone g} × {g : Finset α → β // Monotone g} // p.1 ≤ p.2} where
  toFun f := ⟨(⟨fun s ↦ f.val (s.map .some), f.property.comp fun _ _ ↦ map_subset_map.2⟩,
      ⟨fun s ↦ f.val (insertNone s), f.property.comp insertNone.monotone⟩),
    fun s ↦ f.property fun x hx ↦ by cases x <;> simp_all⟩
  invFun p := ⟨fun s ↦ if none ∈ s then p.val.2.val (eraseNone s) else p.val.1.val (eraseNone s),
    fun s t hst ↦ by
      by_cases hs : none ∈ s
      · simpa [hs, hst hs] using p.val.2.property (eraseNone.monotone hst)
      · by_cases ht : none ∈ t
        · simpa [hs, ht] using
            (p.val.1.property (eraseNone.monotone hst)).trans (p.property (eraseNone t))
        · simpa [hs, ht] using p.val.1.property (eraseNone.monotone hst)⟩
  left_inv f := Subtype.ext <| funext fun s ↦ by
    by_cases hs : none ∈ s
    · simp [hs, insert_eq_of_mem hs]
    · simp [hs]
  right_inv p := by ext <;> simp

@[simp]
theorem monotoneOptionEquiv_apply_fst (f : {f : Finset (Option α) → β // Monotone f})
    (s : Finset α) : (monotoneOptionEquiv f).val.1.val s = f.val (s.map .some) :=
  (rfl)

@[simp]
theorem monotoneOptionEquiv_apply_snd (f : {f : Finset (Option α) → β // Monotone f})
    (s : Finset α) : (monotoneOptionEquiv f).val.2.val s = f.val (insertNone s) :=
  (rfl)

@[simp]
theorem monotoneOptionEquiv_symm_apply_of_none_mem
    (p : {p : {g : Finset α → β // Monotone g} × {g : Finset α → β // Monotone g} // p.1 ≤ p.2})
    {s : Finset (Option α)} (hs : none ∈ s) :
    (monotoneOptionEquiv.symm p).val s = p.val.2.val (eraseNone s) :=
  ite_eq_left hs

@[simp]
theorem monotoneOptionEquiv_symm_apply_of_none_notMem
    (p : {p : {g : Finset α → β // Monotone g} × {g : Finset α → β // Monotone g} // p.1 ≤ p.2})
    {s : Finset (Option α)} (hs : none ∉ s) :
    (monotoneOptionEquiv.symm p).val s = p.val.1.val (eraseNone s) :=
  ite_eq_right hs

section Erase

variable {α : Type*} [DecidableEq α]

/-- Erasing {lean}`some a` and then forgetting {name}`none` is forgetting {name}`none` and then
erasing {lean}`a`. -/
@[simp]
theorem eraseNone_erase_some (s : Finset (Option α)) (a : α) :
    (s.erase (some a)).eraseNone = s.eraseNone.erase a := by
  ext b
  simp

/-- Erasing {lean}`some a` from {lean}`insertNone s` is inserting {name}`none` into
{lean}`s.erase a`. -/
@[simp]
theorem insertNone_erase_some (s : Finset α) (a : α) :
    (insertNone s).erase (some a) = insertNone (s.erase a) := by
  ext (_ | b) <;> simp

/-- Erasing {name}`none` from {lean}`insertNone s` leaves the image of {lean}`s` under {name}`some`.
-/
@[simp]
theorem insertNone_erase_none (s : Finset α) :
    (insertNone s).erase none = s.map Function.Embedding.some := by
  ext (_ | b) <;> simp

/-- Forgetting {name}`none`, erasing {lean}`a` and inserting {name}`none` back is erasing
{lean}`some a` and inserting {name}`none`. -/
theorem insertNone_erase_eraseNone (s : Finset (Option α)) (a : α) :
    insertNone (s.eraseNone.erase a) = insert none (s.erase (some a)) := by
  ext (_ | b) <;> simp

end Erase

end Finset
