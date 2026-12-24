/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairs of indices on either side of a cut

A natural number $`p` cuts the indices of {forward_lean}`Fin m` into the $`\min(m, p)` indices with
value below $`p` and the $`m - p` others. A pair with its first index below the cut and its second
index at or above it is a choice of one index from each side, so there are
$`\min(m, p) \cdot (m - p)` of them, which is $`p \cdot (m - p)` because $`m - p = 0` when
$`m \le p` ({forward}`Fin.card_filter_val_lt_and_le_val`).

These are the pairs of letters in different blocks of a two-block partition of
{forward_lean}`Fin m`.

## Main results

* {forward}`Fin.card_filter_val_lt_and_le_val`: $`p \cdot (m - p)` pairs of indices of
  {forward_lean}`Fin m` lie on either side of the cut at $`p`.
-/

public section

open Finset

namespace Fin

/-- *Pairs on either side of a cut.* Exactly $`p \cdot (m - p)` pairs of indices of {lean}`Fin m`
have their first index below {lean}`p` and their second index at or above {lean}`p`. -/
theorem card_filter_val_lt_and_le_val (m p : ℕ) :
    #{q : Fin m × Fin m | (q.1 : ℕ) < p ∧ p ≤ (q.2 : ℕ)} = p * (m - p) := by
  have hge : #{a : Fin m | p ≤ (a : ℕ)} = m - p := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) fun a ↦ (a : ℕ) < p
    simp only [card_filter_val_lt, not_lt, card_univ, Fintype.card_fin] at h
    omega
  rw [← univ_product_univ, filter_product (fun a : Fin m ↦ (a : ℕ) < p) fun a : Fin m ↦ p ≤ (a : ℕ),
    card_product, card_filter_val_lt, hge]
  rcases le_total p m with h | h
  · rw [min_eq_right h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero, Nat.mul_zero]

end Fin
