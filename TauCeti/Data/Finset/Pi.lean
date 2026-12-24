/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Dependent functions on finite sets: restriction, extension by zero and gluing

For disjoint finite sets $`s` and $`t`, Mathlib's {name}`Equiv.piFinsetUnion` identifies pairs of
dependent functions on $`s` and on $`t` with dependent functions on $`s \cup t`. This file describes
it through the restrictions {name}`Finset.restrict₂` to the two pieces: a function on $`s \cup t` is
determined by its two restrictions ({forward}`Finset.restrict₂_union_ext`), restricting twice is
restricting once ({forward}`Finset.restrict₂_restrict₂`), the restrictions of the function glued
from $`f` and $`g` are $`f` and $`g`, and the inverse equivalence takes the two restrictions
({forward}`Equiv.piFinsetUnion_symm_apply`).

The identification is associative: gluing $`f`, $`g` and $`k` on pairwise disjoint $`s`, $`t` and
$`u` as $`f` with the gluing of $`g` and $`k`, or as the gluing of $`f` and $`g` with $`k`, gives
the same function once $`s \cup (t \cup u)` is identified with $`(s \cup t) \cup u`
({forward}`Equiv.restrict₂_piFinsetUnion_assoc`).

In the other direction, {forward}`Finset.extendByZero₂` applied to $`t` and $`f` extends a function
$`f` on $`s` by zero to a function on $`t`. For $`s \subseteq t` it is a right inverse of
{name}`Finset.restrict₂` ({forward}`Finset.restrict₂_extendByZero₂`), and a left inverse on the
functions vanishing off $`s` ({forward}`Finset.extendByZero₂_restrict₂`). It preserves nonnegativity
({forward}`Finset.extendByZero₂_nonneg`), positivity ({forward}`Finset.extendByZero₂_pos_iff`) and
vanishing off a finite set ({forward}`Finset.extendByZero₂_eq_zero_of_forall`).

## Main results

* {forward}`Finset.restrict₂_pair_injective`: a function on a finite set is determined by its
  restrictions to two subsets that cover it.
* {forward}`Finset.restrict₂_union_ext`: a function on $`s \cup t` is determined by its
  restrictions.
* {forward}`Finset.preimage_singleton_restrict_union_eq_inter`: restriction fibers over a union
  intersect.
* {forward}`Finset.restrict₂_extendByZero₂` and {forward}`Finset.extendByZero₂_restrict₂`: extension
  by zero and restriction are inverse on the functions vanishing off $`s`.
* {forward}`Equiv.restrict₂_piFinsetUnion_left` and {forward}`Equiv.restrict₂_piFinsetUnion_right`:
  the two restrictions of a glued function.
* {forward}`Equiv.piFinsetUnion_symm_apply`: the inverse of {name}`Equiv.piFinsetUnion` takes
  restrictions.
* {forward}`Equiv.restrict₂_piFinsetUnion_assoc`: associativity of gluing.
-/

public section

namespace Finset

variable {ι : Type*} {π : ι → Type*} {s t u : Finset ι}

/-- The fiber of restriction to a union is the intersection of the two restriction fibers. -/
theorem preimage_singleton_restrict_union_eq_inter [DecidableEq ι] (s t : Finset ι)
    (x : ∀ i, π i) :
    (s ∪ t).restrict ⁻¹' {(s ∪ t).restrict x} =
      s.restrict ⁻¹' {s.restrict x} ∩ t.restrict ⁻¹' {t.restrict x} := by
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, funext_iff,
    Finset.restrict, Subtype.forall, Finset.forall_mem_union]

/-- Restricting to a finite set itself is the identity. -/
@[simp]
theorem restrict₂_refl : restrict₂ (π := π) (subset_refl s) = id :=
  (rfl)

/-- Restricting from {lean}`u` to {lean}`t` and then to {lean}`s` is restricting from {lean}`u` to
{lean}`s`. -/
@[simp]
theorem restrict₂_restrict₂ (hst : s ⊆ t) (htu : t ⊆ u) (f : ∀ i : u, π i) :
    restrict₂ hst (restrict₂ htu f) = restrict₂ (hst.trans htu) f :=
  (rfl)

/-- Restricting to two subsets that cover {lean}`u` determines a dependent function on {lean}`u`. -/
theorem restrict₂_pair_injective [DecidableEq ι] (hs : s ⊆ u) (ht : t ⊆ u)
    (hu : u ⊆ s ∪ t) :
    Function.Injective (fun f : (i : u) → π i ↦ (restrict₂ hs f, restrict₂ ht f)) := by
  intro f g h
  funext i
  rcases mem_union.mp (hu i.property) with hi | hi
  · exact congrFun (congrArg Prod.fst h) ⟨i, hi⟩
  · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩

/-- A dependent function on $`s \cup t` is determined by its restrictions to {lean}`s` and to
{lean}`t`. -/
theorem restrict₂_union_ext [DecidableEq ι] {f g : ∀ i : (s ∪ t : Finset ι), π i}
    (hs : restrict₂ subset_union_left f = restrict₂ subset_union_left g)
    (ht : restrict₂ subset_union_right f = restrict₂ subset_union_right g) : f = g :=
  restrict₂_pair_injective subset_union_left subset_union_right subset_rfl (Prod.ext hs ht)

section ExtendByZero

variable [DecidableEq ι] [∀ i, Zero (π i)]

/-- Extension by zero of a dependent function on {lean}`s` to a dependent function on {lean}`t`: it
agrees with {lean}`f` at the indices in {lean}`s` and vanishes at the others. For $`s \subseteq t`
it is a right inverse of {name}`Finset.restrict₂` ({forward}`Finset.restrict₂_extendByZero₂`). -/
def extendByZero₂ (t : Finset ι) (f : ∀ i : s, π i) (i : t) : π i :=
  if h : i.val ∈ s then f ⟨i, h⟩ else 0

@[simp]
theorem extendByZero₂_of_mem (f : ∀ i : s, π i) (i : t) (h : i.val ∈ s) :
    extendByZero₂ t f i = f ⟨i, h⟩ :=
  dite_eq_left h

@[simp]
theorem extendByZero₂_of_notMem (f : ∀ i : s, π i) (i : t) (h : i.val ∉ s) :
    extendByZero₂ t f i = 0 :=
  dite_eq_right h

/-- Extending by zero from {lean}`s` to $`t \supseteq s` and restricting back to {lean}`s` is the
identity. -/
@[simp]
theorem restrict₂_extendByZero₂ (h : s ⊆ t) (f : ∀ i : s, π i) :
    restrict₂ h (extendByZero₂ t f) = f :=
  funext fun i ↦ extendByZero₂_of_mem f _ i.property

/-- A function on {lean}`t` vanishing off $`s \subseteq t` is the extension by zero of its
restriction to {lean}`s`. -/
theorem extendByZero₂_restrict₂ (h : s ⊆ t) {f : ∀ i : t, π i}
    (hf : ∀ i : t, i.val ∉ s → f i = 0) : extendByZero₂ t (restrict₂ h f) = f :=
  funext fun i ↦ by
    by_cases hi : i.val ∈ s
    · rw [extendByZero₂_of_mem _ _ hi, restrict₂]
    · rw [extendByZero₂_of_notMem _ _ hi, hf i hi]

/-- The extension by zero of a function vanishing off {lean}`u` vanishes off {lean}`u`. -/
theorem extendByZero₂_eq_zero_of_forall {u : Finset ι} {f : ∀ i : s, π i}
    (hf : ∀ i : s, i.val ∉ u → f i = 0) {i : t} (hi : i.val ∉ u) : extendByZero₂ t f i = 0 := by
  by_cases h : i.val ∈ s
  · rw [extendByZero₂_of_mem _ _ h, hf _ hi]
  · rw [extendByZero₂_of_notMem _ _ h]

end ExtendByZero

section ExtendByZeroPreorder

variable [DecidableEq ι] [∀ i, Zero (π i)] [∀ i, Preorder (π i)] {f : ∀ i : s, π i}

/-- The extension by zero of a nonnegative function is nonnegative. -/
theorem extendByZero₂_nonneg (hf : ∀ i, 0 ≤ f i) (i : t) : 0 ≤ extendByZero₂ t f i := by
  by_cases h : i.val ∈ s
  · rw [extendByZero₂_of_mem _ _ h]
    exact hf ⟨i, h⟩
  · rw [extendByZero₂_of_notMem _ _ h]

/-- The extension by zero of {lean}`f` is positive exactly at the indices of {lean}`s` where
{lean}`f` is. -/
theorem extendByZero₂_pos_iff {i : t} :
    0 < extendByZero₂ t f i ↔ ∃ h : i.val ∈ s, 0 < f ⟨i, h⟩ := by
  by_cases h : i.val ∈ s
  · simp only [extendByZero₂_of_mem _ _ h, h, exists_true_left]
  · simp only [extendByZero₂_of_notMem _ _ h, lt_irrefl, h, IsEmpty.exists_iff]

end ExtendByZeroPreorder

end Finset

namespace Equiv

open _root_.Finset

variable {ι : Type*} [DecidableEq ι] (π : ι → Type*) {s t u : Finset ι}

/-- Restricting {lean}`Equiv.piFinsetUnion π h x` to {lean}`s` gives {lean}`x.1`. -/
@[simp]
theorem restrict₂_piFinsetUnion_left (h : Disjoint s t) (x : (∀ i : s, π i) × ∀ i : t, π i) :
    restrict₂ subset_union_left (piFinsetUnion π h x) = x.1 :=
  funext fun i ↦ piFinsetUnion_left π h i.property _

/-- Restricting {lean}`Equiv.piFinsetUnion π h x` to {lean}`t` gives {lean}`x.2`. -/
@[simp]
theorem restrict₂_piFinsetUnion_right (h : Disjoint s t) (x : (∀ i : s, π i) × ∀ i : t, π i) :
    restrict₂ subset_union_right (piFinsetUnion π h x) = x.2 :=
  funext fun i ↦ piFinsetUnion_right π h i.property _

/-- The inverse of {name}`Equiv.piFinsetUnion` takes the restrictions to the two pieces. -/
@[simp]
theorem piFinsetUnion_symm_apply (h : Disjoint s t) (f : ∀ i : (s ∪ t : Finset ι), π i) :
    (piFinsetUnion π h).symm f = (restrict₂ subset_union_left f, restrict₂ subset_union_right f) :=
  (piFinsetUnion π h).symm_apply_eq.2 <| restrict₂_union_ext (by simp) (by simp)

/-- *Gluing is associative.* For pairwise disjoint {lean}`s`, {lean}`t` and {lean}`u`, gluing
{lean}`f` with the gluing of {lean}`g` and {lean}`k` and gluing the gluing of {lean}`f` and
{lean}`g` with {lean}`k` give the same function, through the identification of $`s \cup (t \cup u)`
with $`(s \cup t) \cup u`. -/
theorem restrict₂_piFinsetUnion_assoc (hst : Disjoint s t) (hsu : Disjoint s u)
    (htu : Disjoint t u) (f : ∀ i : s, π i) (g : ∀ i : t, π i) (k : ∀ i : u, π i) :
    restrict₂ (union_assoc s t u).le
        (piFinsetUnion π (disjoint_union_right.2 ⟨hst, hsu⟩) (f, piFinsetUnion π htu (g, k))) =
      piFinsetUnion π (disjoint_union_left.2 ⟨hsu, htu⟩) (piFinsetUnion π hst (f, g), k) := by
  funext ⟨i, hi⟩
  rcases mem_union.1 hi with hi | hu
  · rcases mem_union.1 hi with hs | ht
    · simp only [restrict₂, piFinsetUnion_left π _ hs, piFinsetUnion_left π _ (mem_union_left t hs)]
    · simp only [restrict₂, piFinsetUnion_right π _ (mem_union_left u ht),
        piFinsetUnion_left π _ ht, piFinsetUnion_left π _ (mem_union_right s ht),
        piFinsetUnion_right π _ ht]
  · simp only [restrict₂, piFinsetUnion_right π _ (mem_union_right t hu),
      piFinsetUnion_right π _ hu]

end Equiv
