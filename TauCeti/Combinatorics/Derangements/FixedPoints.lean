/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import scripts.DocRoles

set_option doc.verso true

/-!
# Permutations with a given number of fixed points

A permutation of a finite type $`\alpha` with fixed-point set exactly $`S` is a derangement of the
complement of $`S`. So there are $`\operatorname{numDerangements}(\operatorname{card} \alpha - \#S)`
such permutations, and the number of permutations of $`\alpha` with exactly $`j` fixed points is
$`\operatorname{choose}(\operatorname{card} \alpha, j)` times
$`\operatorname{numDerangements}(\operatorname{card} \alpha - j)`. Divided by
$`(\operatorname{card} \alpha)!`, these counts give the law of the number of fixed points of a
uniformly random permutation.

## Main statements

* {forward (full := TauCeti.card_filter_fixedPoints_eq_numDerangements)}`card_filter_fixedPoints_eq_numDerangements`:
  the number of permutations whose set of fixed points is exactly $`S` is
  $`\operatorname{numDerangements}(\operatorname{card} \alpha - \#S)`.
* {forward (full := TauCeti.card_filter_card_fixedPoints_eq)}`card_filter_card_fixedPoints_eq`: the
  number of permutations with exactly $`j` fixed points is
  $`\operatorname{choose}(\operatorname{card} \alpha, j) \cdot \operatorname{numDerangements}(\operatorname{card} \alpha - j)`;
  it is $`0` for $`j > \operatorname{card} \alpha`.
-/

public section

open Equiv Finset

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The permutations of a finite type whose set of fixed points is exactly {lean}`S` are counted by
the derangements of the complement of {lean}`S`. -/
theorem card_filter_fixedPoints_eq_numDerangements (S : Finset α) :
    #{σ : Perm α | ({x | σ x = x} : Finset α) = S} = numDerangements (Fintype.card α - #S) := by
  calc #{σ : Perm α | ({x | σ x = x} : Finset α) = S}
      = Fintype.card {σ : Perm α // ∀ a, ¬a ∉ S ↔ a ∈ Function.fixedPoints σ} := by
        rw [Fintype.card_subtype]
        refine congrArg card (filter_congr fun σ _ => ?_)
        simp [Finset.ext_iff, Function.IsFixedPt, Iff.comm]
    _ = Fintype.card (derangements {a // a ∉ S}) :=
        (Fintype.card_congr (derangements.subtypeEquiv _)).symm
    _ = numDerangements (Fintype.card α - #S) := by
        rw [card_derangements_eq_numDerangements]
        simp

/-- The number of permutations of a finite type {lean}`α` with exactly {lean}`j` fixed points is
{forward_lean}`(card α).choose j * numDerangements (card α - j)`. It is $`0` for
$`j > \operatorname{card} \alpha`. -/
theorem card_filter_card_fixedPoints_eq (j : ℕ) :
    #{σ : Perm α | #{x | σ x = x} = j} =
      (Fintype.card α).choose j * numDerangements (Fintype.card α - j) := by
  have hmaps : (({σ : Perm α | #{x | σ x = x} = j} : Finset (Perm α)) : Set (Perm α)).MapsTo
      (fun σ => ({x | σ x = x} : Finset α)) (powersetCard j (univ : Finset α) : Set (Finset α)) :=
    fun σ hσ => by simpa using hσ
  have hfib (S : Finset α) (hS : S ∈ powersetCard j univ) :
      #{σ ∈ {σ : Perm α | #{x | σ x = x} = j} | ({x | σ x = x} : Finset α) = S} =
        numDerangements (Fintype.card α - j) := by
    obtain rfl := mem_powersetCard_univ.1 hS
    rw [filter_filter, ← card_filter_fixedPoints_eq_numDerangements]
    exact congrArg card (filter_congr fun σ _ => and_iff_right_of_imp (congrArg card))
  calc _ = ∑ S ∈ powersetCard j univ,
        #{σ ∈ {σ : Perm α | #{x | σ x = x} = j} | ({x | σ x = x} : Finset α) = S} :=
        card_eq_sum_card_fiberwise hmaps
    _ = _ := by
        rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, smul_eq_mul]

end TauCeti
