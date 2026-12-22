/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs

import TauCeti.Algebra.LinearRecurrence.OrderTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Monotone solutions of $`f(m + 2) = k \cdot f(m + 1) - f(m)`

Let $`\alpha` be an ordered ring and $`f : \mathbb{N} \to \alpha` satisfy
$`f(m + 2) = k \cdot f(m + 1) - f(m)` with $`2 \le k`. Writing the recurrence as

$`f(m + 2) - f(m + 1) = (k - 2) \cdot f(m + 1) + (f(m + 1) - f(m))`

({name}`TauCeti.linearRec₂_sub_succ`) shows that once $`f` starts nonnegative and nondecreasing
(respectively strictly increasing), it remains so forever.

## Main results

* {forward}`TauCeti.nonneg_and_le_succ_of_linearRec₂`: if $`0 \le f 0 \le f 1`, then
  $`0 \le f m \le f (m + 1)` for every $`m`.
* {forward}`TauCeti.nonneg_and_lt_succ_of_linearRec₂`: if $`0 \le f 0 < f 1`, then
  $`0 \le f m < f (m + 1)` for every $`m`.

These are used for the denominator vectors of rank-two cluster recurrences, following
S. Fomin and A. Zelevinsky, _Cluster algebras II: Finite type classification_, Inventiones
Mathematicae 154 (2003), §5.
-/

public section

namespace TauCeti

variable {α : Type*} [Ring α] [PartialOrder α] [IsOrderedRing α]

/-- A sequence with {lean}`f (m + 2) = k * f (m + 1) - f m` and $`2 \le k` that starts with
$`0 \le f 0 \le f 1` stays nonnegative and nondecreasing. -/
theorem nonneg_and_le_succ_of_linearRec₂ {f : ℕ → α} {k : α} (hk : 2 ≤ k)
    (h0 : 0 ≤ f 0) (h01 : f 0 ≤ f 1) (hrec : ∀ m, f (m + 2) = k * f (m + 1) - f m) :
    ∀ m, 0 ≤ f m ∧ f m ≤ f (m + 1)
  | 0 => ⟨h0, h01⟩
  | m + 1 => by
    obtain ⟨hm, hm1⟩ := nonneg_and_le_succ_of_linearRec₂ hk h0 h01 hrec m
    have hm1_nn : 0 ≤ f (m + 1) := hm.trans hm1
    have hdiff : 0 ≤ f (m + 2) - f (m + 1) := by
      rw [linearRec₂_sub_succ hrec m]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hk) hm1_nn) (sub_nonneg.mpr hm1)
    exact ⟨hm1_nn, sub_nonneg.mp hdiff⟩

/-- A sequence with {lean}`f (m + 2) = k * f (m + 1) - f m` and $`2 \le k` that starts with
$`0 \le f 0 < f 1` stays nonnegative and strictly increasing. -/
theorem nonneg_and_lt_succ_of_linearRec₂ {f : ℕ → α} {k : α} (hk : 2 ≤ k)
    (h0 : 0 ≤ f 0) (h01 : f 0 < f 1) (hrec : ∀ m, f (m + 2) = k * f (m + 1) - f m) :
    ∀ m, 0 ≤ f m ∧ f m < f (m + 1)
  | 0 => ⟨h0, h01⟩
  | m + 1 => by
    obtain ⟨hm, hm1⟩ := nonneg_and_lt_succ_of_linearRec₂ hk h0 h01 hrec m
    have hm1_nn : 0 ≤ f (m + 1) := hm.trans hm1.le
    have hdiff : 0 < f (m + 2) - f (m + 1) := by
      rw [linearRec₂_sub_succ hrec m]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hk) hm1_nn) (sub_pos.mpr hm1)
    exact ⟨hm1_nn, sub_pos.mp hdiff⟩

end TauCeti
