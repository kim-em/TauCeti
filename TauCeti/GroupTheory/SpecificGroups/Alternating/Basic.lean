/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic cardinality and stabilizer properties of alternating groups

This file records five general facts about $`\operatorname{alternatingGroup}(\alpha)` for a finite
type $`\alpha`:

* {forward}`TauCeti.alternatingGroup_eq_bot_iff`: $`\operatorname{alternatingGroup}(\alpha) = \bot`
  if and only if $`\operatorname{card}(\alpha) \le 2` ({name}`Fintype.card`).
* {forward}`TauCeti.card_alternatingGroup_of_card_eq_three`: when {forward_lean}`Nat.card α = 3`,
  $`\operatorname{alternatingGroup}(\alpha)` has cardinality $`3`, parallel to Mathlib's
  {name (scope := "Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour")}`alternatingGroup.card_of_card_eq_four`.
* {forward}`TauCeti.eq_of_forall_mem_stabilizer_alternatingGroup_smul_eq`: for
  {forward_lean}`4 ≤ Nat.card α`, $`a` is the unique fixed point of its stabilizer
  ({name}`MulAction.stabilizer`) in $`\operatorname{alternatingGroup}(\alpha)`, deduced from
  {forward_lean}`(Nat.card α - 2)`-pretransitivity of $`\operatorname{alternatingGroup}(\alpha)`
  ({name}`alternatingGroup.isMultiplyPretransitive`).
* {forward}`Equiv.Perm.sq_mem_alternatingGroup`: the square of every permutation of $`\alpha` is
  even.
* {forward}`Equiv.Perm.sign_eq_one_iff_of_card_le_two`: when {forward_lean}`Nat.card α ≤ 2`, a
  permutation of $`\alpha` has sign $`1` exactly when it is the identity.
-/

public section

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The alternating group on a finite type {lean}`α` is trivial if and only if
{lean}`Fintype.card α ≤ 2`. -/
theorem alternatingGroup_eq_bot_iff :
    alternatingGroup α = ⊥ ↔ Fintype.card α ≤ 2 := by
  rw [← Nat.card_eq_fintype_card]
  refine ⟨fun hbot => ?_, alternatingGroup.eq_bot_of_card_le_two⟩
  by_contra hlt
  exact ((alternatingGroup α).nontrivial_iff_ne_bot.mp
    (alternatingGroup.nontrivial_of_three_le_card (by omega))) hbot

/-- When {lean}`Nat.card α = 3`, the alternating group {lean}`alternatingGroup α` has order $`3`. -/
theorem card_alternatingGroup_of_card_eq_three (hα3 : Nat.card α = 3) :
    Nat.card (alternatingGroup α) = 3 := by
  have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rw [nat_card_alternatingGroup, hα3]
  decide

/-- For {lean}`4 ≤ Nat.card α`, {lean}`a` is the unique fixed point of
{lean}`MulAction.stabilizer (alternatingGroup α) a`: since {lean}`alternatingGroup α` acts
$`2`-transitively on {lean}`α`, for any $`b \ne a` some element fixing {lean}`a` moves {lean}`b`. -/
theorem eq_of_forall_mem_stabilizer_alternatingGroup_smul_eq (hα : 4 ≤ Nat.card α) {a b : α}
    (hb : ∀ g ∈ MulAction.stabilizer (alternatingGroup α) a, g • b = b) : b = a := by
  by_contra hba
  have hc_lt : ({a, b} : Finset α).card < (Finset.univ : Finset α).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact (Finset.card_le_two (a := a) (b := b)).trans_lt (by omega)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hc_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have : MulAction.IsMultiplyPretransitive (alternatingGroup α) α (Nat.card α - 2) :=
    alternatingGroup.isMultiplyPretransitive α
  have h2 : MulAction.IsMultiplyPretransitive (alternatingGroup α) α 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card α - 2) (by omega) (Nat.sub_le _ _)
  obtain ⟨g, hga, hgb⟩ := MulAction.is_two_pretransitive_iff.mp h2 (Ne.symm hba) (Ne.symm hc.1)
  exact hc.2 ((hb g (MulAction.mem_stabilizer_iff.mpr hga)).symm.trans hgb).symm

end TauCeti

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The square of every permutation is even. -/
theorem sq_mem_alternatingGroup (g : Perm α) : g ^ 2 ∈ alternatingGroup α := by
  simp [mem_alternatingGroup, Int.units_sq]

/-- On a type with at most two elements the sign of a permutation is injective: a permutation has
sign $`1` exactly when it is the identity, since the alternating group is trivial. -/
theorem sign_eq_one_iff_of_card_le_two (h2 : Nat.card α ≤ 2) {σ : Perm α} :
    sign σ = 1 ↔ σ = 1 := by
  rw [← mem_alternatingGroup, alternatingGroup.eq_bot_of_card_le_two h2, Subgroup.mem_bot]

end Equiv.Perm
