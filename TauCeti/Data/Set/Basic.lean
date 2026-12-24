/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Basic
import Mathlib.Order.BooleanAlgebra.Set
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic set identities

This file collects elementary set identities for intersections, unions, and set differences.

## Main results

* {forward}`Set.inter_eq_singleton_of_subset`: shrinking one side of an intersection contained in a
  singleton while retaining the shared point gives equality with that singleton.
* {forward}`Set.union_sdiff_sdiff_inter`: removing $`f \setminus (s \cap f)` from $`s \cup f`
  recovers $`s`.
* {forward}`Set.inter_eq_of_inter_eq_union`: shrinking the right factor of an intersection
  $`a \cap b = j \cup g` to a subset $`b' \subseteq b` containing $`j` with $`g \cap b' \subseteq j`
  leaves $`a \cap b' = j`.
-/

public section

namespace Set

variable {α : Type*}

/-- Shrink the second side of an intersection {lean}`a ∩ s ⊆ {x}` to $`b \subseteq s` while
retaining the shared point {lean}`x`. -/
theorem inter_eq_singleton_of_subset {a b s : Set α} {x : α}
    (has : a ∩ s ⊆ {x}) (hbs : b ⊆ s) (hxa : x ∈ a) (hxb : x ∈ b) :
    a ∩ b = {x} :=
  Subset.antisymm ((inter_subset_inter_right a hbs).trans has)
    (singleton_subset_iff.mpr ⟨hxa, hxb⟩)

/-- Removing {lean}`f \ (s ∩ f)` from $`s \cup f` recovers {lean}`s`. -/
theorem union_sdiff_sdiff_inter (s f : Set α) :
    (s ∪ f) \ (f \ (s ∩ f)) = s := by
  rw [sdiff_sdiff_eq_sdiff_union (inter_subset_left.trans subset_union_left),
    union_sdiff_right, sdiff_union_inter]

/-- If $`a \cap b = j \cup g`, $`b' \subseteq b` contains {lean}`j`, and $`g \cap b' \subseteq j`,
then $`a \cap b' = j`. -/
theorem inter_eq_of_inter_eq_union {a b b' g j : Set α}
    (hab : a ∩ b = j ∪ g) (hb' : b' ⊆ b) (hjb' : j ⊆ b') (hg : g ∩ b' ⊆ j) :
    a ∩ b' = j := by
  refine Subset.antisymm (fun z ⟨hza, hzb'⟩ => ?_)
    (subset_inter ((hab ▸ subset_union_left).trans inter_subset_left) hjb')
  have hz : z ∈ a ∩ b := ⟨hza, hb' hzb'⟩
  rw [hab] at hz
  rcases hz with hzj | hzg
  · exact hzj
  · exact hg ⟨hzg, hzb'⟩

end Set
