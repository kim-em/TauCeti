/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Choose.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Layer-cake counting for families of natural numbers

For a family $`k` of natural numbers indexed by a finite set $`s`, slice the values at every level
$`j` and count the indices above it, $`N_j = \#\{i \in s \mid j < k_i\}`. Each index is counted once
at every level below its value, so $`\sum_j N_j = \sum_i k_i`, and each pair of indices is counted
together at every level below both values, so $`\sum_j N_j^2 = \sum_{i, i'} \min(k_i, k_{i'})`.

Combining the two gives the exponent identity behind the Conway–Sloane form of the local density of
a diagonal Jordan form $`\operatorname{diag}(u_i(p^{ki}))` at an odd prime: the exponent
$`\sum_j \binom{N_j + 1}{2}` of the density, doubled, plus the exponent
$`\sum_{i, i'} (k_{i'} - k_i)^+` of the cross terms of the $`p`-mass, is $`(n + 1) \sum k_i`.

## Main results

* {forward}`Finset.sum_range_card_filter_lt`:
  $`\sum_{j < K} \#\{i \in s \mid j < k_i\} = \sum_{i \in s} k_i` when every $`k_i` is at most $`K`.
* {forward}`Finset.sum_sum_min_eq_sum_card_filter_mul_card_filter` counts pairs from two families at
  each level up to any bound on their pairwise minima.
* {forward}`Finset.sum_sum_min_eq_sum_sq_card_filter` specializes this count to a single family,
  giving $`\sum_{i, i' \in s} \min(k_i, k_{i'}) = \sum_{j < K} \#\{i \in s \mid j < k_i\}^2`.
* {forward}`Finset.two_mul_sum_range_choose_add_sum_sum_tsub`:
  $`2 \sum_{j < \max k} \binom{N_j + 1}{2} + \sum_{i, i'} (k_{i'} - k_i) = (\#s + 1) \sum k_i`.
-/

public section

namespace Finset

variable {ι κ : Type*} (s : Finset ι) (k : ι → ℕ)

/-- *Layer-cake counting.* If every $`k_i` with $`i \in s` is at most {lean}`K`, then counting at
each level $`j < K` the indices with $`j < k_i` gives $`\sum_{i \in s} k_i`. -/
theorem sum_range_card_filter_lt {K : ℕ} (hK : ∀ i ∈ s, k i ≤ K) :
    ∑ j ∈ range K, #{i ∈ s | j < k i} = ∑ i ∈ s, k i := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_filter, show {j ∈ range K | j < k i} = range (k i) by
    ext j; simp only [mem_filter, mem_range]; have := hK i hi; omega, card_range]

/-- *Layer-cake counting for two families.* The sum of pairwise minima of two families of
natural numbers is the sum over levels of the products of their counts above that level.
Only the pairwise minima need to be bounded by {lean}`K`. -/
theorem sum_sum_min_eq_sum_card_filter_mul_card_filter (t : Finset κ) (l : κ → ℕ) {K : ℕ}
    (hK : ∀ i ∈ s, ∀ j ∈ t, min (k i) (l j) ≤ K) :
    (∑ i ∈ s, ∑ j ∈ t, min (k i) (l j)) =
      ∑ a ∈ range K, #{i ∈ s | a < k i} * #{j ∈ t | a < l j} := by
  have h (x : ι × κ) (hx : x ∈ s ×ˢ t) : min (k x.1) (l x.2) ≤ K :=
    hK _ (mem_product.mp hx).1 _ (mem_product.mp hx).2
  rw [← sum_product', ← sum_range_card_filter_lt (s ×ˢ t) (fun x => min (k x.1) (l x.2)) h]
  refine sum_congr rfl fun a _ => ?_
  simp only [lt_min_iff, filter_product (fun i => a < k i) (fun j => a < l j), card_product]

/-- *Layer-cake counting for pairs.* If every $`k_i` with $`i \in s` is at most {lean}`K`, the sum
of pairwise minima equals the sum over levels $`j < K` of the squared counts above $`j`. -/
theorem sum_sum_min_eq_sum_sq_card_filter (K : ℕ) (hK : ∀ i ∈ s, k i ≤ K) :
    (∑ i ∈ s, ∑ j ∈ s, min (k i) (k j)) = ∑ a ∈ range K, #{i ∈ s | a < k i} ^ 2 := by
  simpa only [sq] using sum_sum_min_eq_sum_card_filter_mul_card_filter s k s k (K := K)
    fun i hi _ _ => (min_le_left _ _).trans (hK i hi)

/-- *The Conway–Sloane exponent identity.* Twice $`\sum_{j < \max k} \binom{N_j + 1}{2}`, where
$`N_j = \#\{i \in s \mid j < k_i\}`, plus $`\sum_{i, i' \in s} (k_{i'} - k_i)` (truncated
subtraction) is $`(\#s + 1) \sum_{i \in s} k_i`. The first sum is the exponent of $`p` in the local
density of the diagonal Jordan form $`\operatorname{diag}(u_i(p^{ki}))` at an odd prime, the second
is the exponent of $`\sqrt{p}` in the cross terms of its Conway–Sloane $`p`-mass. -/
theorem two_mul_sum_range_choose_add_sum_sum_tsub :
    2 * ∑ j ∈ range (s.sup k), (#{i ∈ s | j < k i} + 1).choose 2 +
        ∑ i ∈ s, ∑ i' ∈ s, (k i' - k i) =
      (#s + 1) * ∑ i ∈ s, k i := by
  have hK (i : ι) (hi : i ∈ s) : k i ≤ s.sup k := le_sup hi
  have hchoose (N : ℕ) : 2 * (N + 1).choose 2 = N ^ 2 + N := by
    rw [Nat.succ_choose_two, Nat.sq_eq_add_two_mul_choose_two]
    ring
  calc 2 * ∑ j ∈ range (s.sup k), (#{i ∈ s | j < k i} + 1).choose 2 +
        ∑ i ∈ s, ∑ i' ∈ s, (k i' - k i)
      = ∑ i ∈ s, ∑ i' ∈ s, (min (k i) (k i') + (k i' - k i)) + ∑ i ∈ s, k i := by
        simp_rw [mul_sum, hchoose, sum_add_distrib, sum_range_card_filter_lt s k hK,
          ← sum_sum_min_eq_sum_sq_card_filter s k _ hK]
        ring
    _ = (#s + 1) * ∑ i ∈ s, k i := by
        rw [sum_comm]
        simp_rw [show ∀ i i', min (k i) (k i') + (k i' - k i) = k i' from fun i i' => by omega]
        simp [sum_const, add_mul, mul_sum, sum_add_distrib]

end Finset
