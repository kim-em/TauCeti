/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic
public import TauCeti.Combinatorics.SimpleGraph.Johnson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Johnson graphs are distance-regular

The Johnson graph $`J(v, k)` ({forward}`TauCeti.johnsonGraph` applied to $`\alpha` and $`k` (written
α and k), on the $`k`-subsets of a $`v`-set $`\alpha`) is distance-regular of diameter
$`\min(k, v - k)` for $`k \le v`. The distance of two $`k`-subsets $`s`, $`t` is
$`i = k - |s \cap t|` ({name}`TauCeti.johnsonGraph_dist`), and a neighbour of $`t` arises from $`t`
by exchanging an element $`a \in t` for an element $`b \notin t`. The exchange moves $`t` one step
farther from $`s` when $`a \in s \cap t` and $`b \notin s \cup t`, which gives
$`b_i = (k - i)(v - k - i)`, and one step closer when $`a \in t \setminus s` and
$`b \in s \setminus t`, which gives $`c_i = i^2`. Both counts depend only on $`i`.

## Main results

* {forward}`TauCeti.johnsonGraph_isDistanceRegular`: for $`k \le v`, $`J(v, k)` is distance-regular
  of diameter $`\min(k, v - k)`.
* {forward}`TauCeti.johnsonGraph_intersectionB`: $`b_i = (k - i)(v - k - i)` for every $`i`.
* {forward}`TauCeti.johnsonGraph_intersectionC`, {forward}`TauCeti.intersection_johnsonGraph`:
  $`c_i = i^2` for $`i \le k` and $`i + k \le v`, that is, for $`i` up to the diameter.

## References

* A. E. Brouwer and W. H. Haemers, _Spectra of Graphs_, Universitext, Springer, 2012, §12.4.2,
  p. 179.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

/-- *Johnson graphs are distance-regular.* For $`k \le |\alpha|`, $`J(|\alpha|, k)` is
distance-regular of diameter $`\min k (|\alpha| - k)`. -/
theorem johnsonGraph_isDistanceRegular (hk : k ≤ Fintype.card α) :
    (johnsonGraph α k).IsDistanceRegular ∧
      (johnsonGraph α k).diam = min k (Fintype.card α - k) := by
  refine ⟨(SimpleGraph.isDistanceRegular_def _).2 ⟨johnsonGraph_connected hk,
    fun s t s' t' h ↦ ?_⟩, johnsonGraph_diam α k⟩
  rw [card_johnsonGraph_adj_dist_add_one_eq, card_johnsonGraph_adj_dist_add_one_eq,
    card_johnsonGraph_adj_dist_eq_add_one, card_johnsonGraph_adj_dist_eq_add_one, h]
  exact ⟨rfl, rfl⟩

variable (α k) in
/-- The intersection numbers $`b_i` of $`J(|\alpha|, k)` are $`b_i = (k - i)(|\alpha| - k - i)`, for
every {lean}`i` (with natural subtraction: both sides vanish when no two vertices are at distance
{lean}`i`). -/
theorem johnsonGraph_intersectionB (i : ℕ) :
    (johnsonGraph α k).intersectionB i = (k - i) * (Fintype.card α - k - i) := by
  by_cases hi : i ≤ k ∧ i + k ≤ Fintype.card α
  · obtain ⟨s, t, rfl⟩ := exists_johnsonGraph_dist_eq (α := α) hi.1 hi.2
    rw [← ((johnsonGraph_isDistanceRegular (by omega)).1.card_adj_dist_eq_add_one_eq_intersectionB
      s t), card_johnsonGraph_adj_dist_eq_add_one]
  · have h0 : (k - i) * (Fintype.card α - k - i) = 0 := by
      rw [mul_eq_zero]
      omega
    rw [SimpleGraph.intersectionB_def]
    refine le_antisymm (SimpleGraph.intersectionCount_le_iff.2 fun s t h ↦ ?_) ?_
    · rw [← h]
      exact (card_johnsonGraph_adj_dist_eq_add_one s t).le
    · rw [h0]
      exact Nat.zero_le _

/-- The intersection numbers $`c_i` of $`J(|\alpha|, k)` are $`c_i = i^2`, for $`i \le k` and
$`i + k \le |\alpha|`, that is, for {lean}`i` up to the diameter. -/
theorem johnsonGraph_intersectionC {i : ℕ} (hi : i ≤ k) (hik : i + k ≤ Fintype.card α) :
    (johnsonGraph α k).intersectionC i = i ^ 2 := by
  obtain ⟨s, t, rfl⟩ := exists_johnsonGraph_dist_eq (α := α) hi hik
  rw [← (johnsonGraph_isDistanceRegular (by omega)).1.card_adj_dist_eq_sub_one_eq_intersectionC s t,
    ← SimpleGraph.card_adj_dist_add_one_eq_card_sub_one (johnsonGraph_preconnected s t),
    card_johnsonGraph_adj_dist_add_one_eq]

/-- *The intersection array of $`J(|\alpha|, k)`.* For $`i \le k` and $`i + k \le |\alpha|`,
$`b_i = (k - i)(|\alpha| - k - i)` and $`c_i = i^2`. -/
theorem intersection_johnsonGraph {i : ℕ} (hi : i ≤ k) (hik : i + k ≤ Fintype.card α) :
    (johnsonGraph α k).intersectionB i = (k - i) * (Fintype.card α - k - i) ∧
      (johnsonGraph α k).intersectionC i = i ^ 2 :=
  ⟨johnsonGraph_intersectionB α k i, johnsonGraph_intersectionC hi hik⟩

end TauCeti
