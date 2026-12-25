/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.SuccPred.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Successors and predecessors in lexicographic products

In the lexicographic product {forward_lean}`α ×ₗ β`, two pairs with the same first coordinate are
compared in the second coordinate, while a strict inequality in the first coordinate dominates every
change in the second. When $`\beta` has no maximal element, the successor of $`(a, b)` is
$`(a, \operatorname{succ}(b))`, so {forward_lean}`α ×ₗ β` is a successor order. Dually, when
$`\beta` has no minimal element, {forward_lean}`α ×ₗ β` is a predecessor order with
$`\operatorname{pred}(a, b) = (a, \operatorname{pred}(b))`.

For example {lean}`ℤ ×ₗ ℤ`, equipped with componentwise addition, is a non-Archimedean discretely
ordered abelian group with least positive element $`(0, 1)` and $`(1, 0) > n \cdot (0, 1)` for all
$`n : \mathbb{N}`.
-/

public section

namespace Prod.Lex

open Order

variable {α β : Type*} [Preorder α] [Preorder β]

section Succ

variable [SuccOrder β] [NoMaxOrder β]

/-- When {lean}`β` has no maximal element, successors in {lean}`α ×ₗ β` are computed in the second
coordinate. -/
instance succOrder : SuccOrder (α ×ₗ β) where
  succ x := toLex ((ofLex x).1, succ (ofLex x).2)
  le_succ _ := le_iff.mpr (.inr ⟨rfl, le_succ _⟩)
  max_of_succ_le {x} h := by
    rcases le_iff.mp h with hlt | ⟨_, hle⟩
    · exact (lt_irrefl _ hlt).elim
    · exact (not_isMax _ (max_of_succ_le hle)).elim
  succ_le_of_lt {x y} h := by
    rcases lt_iff.mp h with hlt | ⟨heq, hlt⟩
    · exact le_iff.mpr (.inl hlt)
    · exact le_iff.mpr (.inr ⟨heq, succ_le_of_lt hlt⟩)

/-- The successor of {lean}`toLex x` applies {name}`succ` to the second coordinate. -/
@[simp]
theorem succ_toLex (x : α × β) : succ (toLex x) = toLex (x.1, succ x.2) := (rfl)

/-- Unwrapping {name}`ofLex` after {name}`succ` applies {name}`succ` to the second coordinate. -/
@[simp]
theorem ofLex_succ (x : α ×ₗ β) : ofLex (succ x) = ((ofLex x).1, succ (ofLex x).2) := (rfl)

end Succ

section Pred

variable [PredOrder β] [NoMinOrder β]

/-- When {lean}`β` has no minimal element, predecessors in {lean}`α ×ₗ β` are computed in the second
coordinate. -/
instance predOrder : PredOrder (α ×ₗ β) where
  pred x := toLex ((ofLex x).1, pred (ofLex x).2)
  pred_le _ := le_iff.mpr (.inr ⟨rfl, pred_le _⟩)
  min_of_le_pred {x} h := by
    rcases le_iff.mp h with hlt | ⟨_, hle⟩
    · exact (lt_irrefl _ hlt).elim
    · exact (not_isMin _ (min_of_le_pred hle)).elim
  le_pred_of_lt {x y} h := by
    rcases lt_iff.mp h with hlt | ⟨heq, hlt⟩
    · exact le_iff.mpr (.inl hlt)
    · exact le_iff.mpr (.inr ⟨heq, le_pred_of_lt hlt⟩)

/-- The predecessor of {lean}`toLex x` applies {name}`pred` to the second coordinate. -/
@[simp]
theorem pred_toLex (x : α × β) : pred (toLex x) = toLex (x.1, pred x.2) := (rfl)

/-- Unwrapping {name}`ofLex` after {name}`pred` applies {name}`pred` to the second coordinate. -/
@[simp]
theorem ofLex_pred (x : α ×ₗ β) : ofLex (pred x) = ((ofLex x).1, pred (ofLex x).2) := (rfl)

end Pred

end Prod.Lex
