/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Steps of a tuple across a value

A predicate on {forward_lean}`Fin (k + 1)` that starts false and ends true changes from false to
true at some step ({forward}`Fin.exists_not_castSucc_and_succ`). No monotonicity is required.

Read a tuple {forward_lean}`f : Fin (k + 1) → α` in a linear order as the path
$`f 0 \to f 1 \to \cdots \to f k`. If the path starts at or below $`c` and ends above $`c`, one of
its steps crosses $`c`: some {forward_lean}`l : Fin k` has
$`f(\operatorname{castSucc}(l)) \le c < f(\operatorname{succ}(l))`
({forward}`Fin.exists_castSucc_le_and_lt_succ`). Along a monotone path at most one step crosses $`c`
({forward}`Monotone.eq_of_castSucc_le_and_lt_succ`). So such a path either has a decreasing step or
crosses $`c` in exactly one step
({forward}`Fin.exists_succ_lt_castSucc_or_existsUnique_castSucc_le_and_lt_succ`).

A nondecreasing path $`0 = x_0 \le x_1 \le \cdots \le x_k = n` cuts a tuple $`a_1, \ldots, a_n` into
the consecutive, possibly empty, blocks between the $`x_j`; these two statements say that each input
lies in exactly one block.

For a tuple in any type, a path whose values at two steps $`i \le j` differ changes value at some
step between them ({forward}`Fin.exists_le_castSucc_and_succ_le_and_ne`).
-/

public section

namespace Fin

/-- If a predicate fails at the first index and holds at the last, then at some step
it fails at the left endpoint and holds at the right endpoint. -/
theorem exists_not_castSucc_and_succ {k : ℕ} (p : Fin (k + 1) → Prop)
    (h0 : ¬ p 0) (hk : p (last k)) : ∃ l : Fin k, ¬ p l.castSucc ∧ p l.succ := by
  by_contra! h
  exact Fin.induction (motive := fun i ↦ ¬ p i) h0 h (last k) hk

/-- *A path across {lean}`c` has a step across {lean}`c`.* A tuple {lean}`f : Fin (k + 1) → α` with
$`f(0) \le c < f(\operatorname{last}(k))` has a step $`l` with
$`f(\operatorname{castSucc}(l)) \le c < f(\operatorname{succ}(l))`. -/
theorem exists_castSucc_le_and_lt_succ {α : Type*} [LinearOrder α] {k : ℕ}
    (f : Fin (k + 1) → α) {c : α} (h0 : f 0 ≤ c) (hk : c < f (last k)) :
    ∃ l : Fin k, f l.castSucc ≤ c ∧ c < f l.succ := by
  obtain ⟨l, hl, hl'⟩ := exists_not_castSucc_and_succ (fun i ↦ c < f i) (not_lt.mpr h0) hk
  exact ⟨l, not_lt.mp hl, hl'⟩

end Fin

/-- *Along a monotone path at most one step crosses {lean}`c`.* -/
theorem Monotone.eq_of_castSucc_le_and_lt_succ {α : Type*} [Preorder α] {k : ℕ}
    {f : Fin (k + 1) → α} (hf : Monotone f) {c : α} {l l' : Fin k}
    (h : f l.castSucc ≤ c ∧ c < f l.succ) (h' : f l'.castSucc ≤ c ∧ c < f l'.succ) : l = l' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact lt_irrefl c ((h.2.trans_le (hf (Fin.succ_le_castSucc_iff.mpr hlt))).trans_le h'.1)
  · exact lt_irrefl c ((h'.2.trans_le (hf (Fin.succ_le_castSucc_iff.mpr hlt))).trans_le h.1)

namespace Fin

/-- *A path across {lean}`c` either has a decreasing step or crosses {lean}`c` in exactly one step.*
A tuple {lean}`f : Fin (k + 1) → α` with $`f(0) \le c < f(\operatorname{last}(k))` either has a step
$`l` with $`f(\operatorname{succ}(l)) < f(\operatorname{castSucc}(l))`, or has exactly one step $`l`
with $`f(\operatorname{castSucc}(l)) \le c < f(\operatorname{succ}(l))`. -/
theorem exists_succ_lt_castSucc_or_existsUnique_castSucc_le_and_lt_succ {α : Type*}
    [LinearOrder α] {k : ℕ} (f : Fin (k + 1) → α) {c : α} (h0 : f 0 ≤ c) (hk : c < f (last k)) :
    (∃ l : Fin k, f l.succ < f l.castSucc) ∨ ∃! l : Fin k, f l.castSucc ≤ c ∧ c < f l.succ := by
  by_cases hdec : ∃ l : Fin k, f l.succ < f l.castSucc
  · exact Or.inl hdec
  · push Not at hdec
    obtain ⟨l, hl⟩ := exists_castSucc_le_and_lt_succ f h0 hk
    exact Or.inr ⟨l, hl, fun l' hl' =>
      (monotone_iff_le_succ.mpr hdec).eq_of_castSucc_le_and_lt_succ hl' hl⟩

end Fin

namespace Fin

/-- *A path whose values at two steps differ changes value at a step in between.* If
{lean}`f i ≠ f j` for $`i \le j`, some step $`l` between {lean}`i` and {lean}`j` has
$`f(\operatorname{castSucc}(l)) \ne f(\operatorname{succ}(l))`. -/
theorem exists_le_castSucc_and_succ_le_and_ne {α : Type*} {k : ℕ} (f : Fin (k + 1) → α)
    {i j : Fin (k + 1)} (hij : i ≤ j) (h : f i ≠ f j) :
    ∃ l : Fin k, i ≤ l.castSucc ∧ l.succ ≤ j ∧ f l.castSucc ≠ f l.succ := by
  by_contra! hc
  -- Every step from `i` to `j` preserves the value of `f`.
  have key (m : ℕ) (hm : (i : ℕ) + m ≤ j) : f ⟨i + m, by omega⟩ = f i := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hl : (i : ℕ) + m < k := by omega
      exact (hc ⟨i + m, hl⟩ (le_def.mpr (by simp)) (le_def.mpr (by simp; omega))).symm.trans
        (ih (by omega))
  exact h ((key (j - i) (by omega)).symm.trans (congrArg f (Fin.ext (by simp; omega))))

end Fin
