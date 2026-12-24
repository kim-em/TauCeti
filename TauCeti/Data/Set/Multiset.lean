/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
import Mathlib.Data.Multiset.Filter
import scripts.DocRoles

set_option doc.verso true

/-!
# Multisets of values of a function on a finite set

Given a finite set $`s : \operatorname{Set}(\alpha)` ($`hs`, a proof of {name}`Set.Finite` for $`s`)
and a function $`f : \alpha \to \beta`, mapping $`f` over the underlying multiset {name}`Finset.val`
of {name}`Set.Finite.toFinset` applied to $`hs` records the values of $`f` on $`s` with their fibre
multiplicities:

* the multiplicity of $`b : \beta` in {name}`Multiset.map` $`f` applied to {name}`Finset.val` of
  {name}`Set.Finite.toFinset` $`hs` is $`\operatorname{ncard}(\{x \in s \mid f(x) = b\})`
  ({forward}`Set.Finite.count_map_toFinset_val`);
* consequently {name}`Multiset.map` $`f` applied to {name}`Finset.val` of
  {name}`Set.Finite.toFinset` $`hs` being equal to $`m` holds if and only if each fibre
  $`\{x \in s \mid f(x) = b\}` has cardinality {name}`Multiset.count` of $`b` in $`m`
  ({forward}`Set.Finite.map_toFinset_val_eq_iff`).
-/

public section

namespace Set.Finite

variable {α β : Type*} {s : Set α}

/-- The multiplicity of {lean}`b` in the multiset of values of {lean}`f` on a finite set {lean}`s`
is the cardinality of the fibre {lean}`{x ∈ s | f x = b}`. -/
theorem count_map_toFinset_val [DecidableEq β] (hs : s.Finite) (f : α → β) (b : β) :
    (hs.toFinset.val.map f).count b = {x ∈ s | f x = b}.ncard := by
  classical
  have hsep : {x ∈ s | f x = b}.Finite := hs.sep _
  rw [Set.ncard_eq_toFinset_card _ hsep, Multiset.count_map]
  have hfin : hsep.toFinset = hs.toFinset.filter fun x ↦ b = f x := by
    ext x
    simp [eq_comm]
  rw [hfin, Finset.card_def, Finset.filter_val]

/-- The multiset of values of {lean}`f` on a finite set {lean}`s` equals {lean}`m` if and only if
every fibre $`\{x \in s \mid f(x) = b\}` has cardinality {name}`Multiset.count` of $`b` in $`m`. -/
theorem map_toFinset_val_eq_iff [DecidableEq β] (hs : s.Finite) (f : α → β) (m : Multiset β) :
    hs.toFinset.val.map f = m ↔ ∀ b, {x ∈ s | f x = b}.ncard = m.count b := by
  rw [Multiset.ext]
  simp_rw [hs.count_map_toFinset_val]

end Set.Finite
