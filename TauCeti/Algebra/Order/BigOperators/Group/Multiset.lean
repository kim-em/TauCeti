/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Powerset
import scripts.DocRoles

set_option doc.verso true

/-!
# Order bounds for multiset sums and products

For a multiset in a lattice-ordered additive commutative group, bounding each element in absolute
value by $`B` bounds the absolute value of the sum by $`\operatorname{card}(s) \cdot B`. These are
the {name}`Multiset` counterparts of
{name (scope := "TauCeti.Algebra.Order.BigOperators.Group.Finset")}`Finset.abs_sum_le_card_nsmul`
({module -checked}`TauCeti.Algebra.Order.BigOperators.Group.Finset`).

For a multiset $`D` of elements at most $`n` (with $`1 \le n`) in a linearly ordered commutative
monoid whose product exceeds $`n`, maximizing cardinality among submultisets with product at most
$`n` yields a nonempty submultiset $`S` and an element $`q` with {forward_lean}`q ::ₘ S ≤ D`,
$`\operatorname{prod}(S) \le n`, and $`n < q \cdot \operatorname{prod}(S)`
({forward}`Multiset.exists_cons_le_prod_le_and_lt_mul_prod`, and its additive counterpart
{forward}`Multiset.exists_cons_le_sum_le_and_lt_add_sum`).

## Main results

* {forward}`Multiset.abs_sum_le_card_nsmul`:
  $`|\operatorname{sum}(s)| \le \operatorname{card}(s) \cdot B` when $`\forall x \in s, |x| \le B`.
* {forward}`Multiset.abs_sum_map_le_card_nsmul`: mapped variant
  $`|\operatorname{sum}(\operatorname{map}(f, s))| \le \operatorname{card}(s) \cdot B`.
* {forward}`Multiset.exists_cons_le_prod_le_and_lt_mul_prod`,
  {forward}`Multiset.exists_cons_le_sum_le_and_lt_add_sum`: maximal submultiset product/sum below a
  threshold $`n`.
-/

public section

namespace Multiset

variable {ι R : Type*} [AddCommGroup R] [Lattice R] [IsOrderedAddMonoid R]

/-- If every element of {lean}`s` has absolute value at most {lean}`B`, then
{lean}`|s.sum| ≤ s.card • B`. -/
theorem abs_sum_le_card_nsmul (s : Multiset R) {B : R} (h : ∀ x ∈ s, |x| ≤ B) :
    |s.sum| ≤ s.card • B :=
  -- the triangle inequality `|s.sum| ≤ (s.map abs).sum`, valid in any lattice-ordered group
  (le_sum_of_subadditive abs abs_zero.le abs_add_le s).trans <| by
    simpa using sum_le_card_nsmul (s.map abs) B (by simpa using h)

/-- Mapped form of {name}`Multiset.abs_sum_le_card_nsmul`: if $`|f x| \le B` for every $`x \in s`,
then {lean}`|(s.map f).sum| ≤ s.card • B`. -/
theorem abs_sum_map_le_card_nsmul (s : Multiset ι) (f : ι → R) {B : R}
    (h : ∀ x ∈ s, |f x| ≤ B) : |(s.map f).sum| ≤ s.card • B := by
  simpa using abs_sum_le_card_nsmul (s.map f) (by simpa using h)

/-- If a multiset {lean}`D` of elements at most {lean}`n` (with $`1 \le n`) in a linearly ordered
commutative monoid has product exceeding {lean}`n`, then {lean}`D` has a nonempty submultiset $`S`
with $`\operatorname{prod}(S) \le n` and an element $`q` with {forward_lean}`q ::ₘ S ≤ D` and
$`n < q \cdot \operatorname{prod}(S)`. -/
@[to_additive
/-- If a multiset `D` of elements at most `n` (with `0 ≤ n`) in a linearly ordered additive
commutative monoid has sum exceeding `n`, then `D` has a nonempty submultiset `S` with `S.sum ≤ n`
and an element `q` with `q ::ₘ S ≤ D` and `n < q + S.sum`. -/]
theorem exists_cons_le_prod_le_and_lt_mul_prod {M : Type*} [CommMonoid M] [LinearOrder M]
    {D : Multiset M} {n : M} (hn : 1 ≤ n) (hD : n < D.prod) (hD_le : ∀ q ∈ D, q ≤ n) :
    ∃ S : Multiset M, ∃ q : M, q ::ₘ S ≤ D ∧ S ≠ 0 ∧ S.prod ≤ n ∧ n < q * S.prod := by
  classical
  let C : Finset (Multiset M) := D.powerset.toFinset.filter fun S ↦ S.prod ≤ n
  have hC0 : (0 : Multiset M) ∈ C := by simp [C, Multiset.mem_powerset, Multiset.zero_le, hn]
  obtain ⟨S, hSC, hSmax⟩ := Finset.exists_max_image C Multiset.card ⟨0, hC0⟩
  have hS_le : S ≤ D :=
    Multiset.mem_powerset.1 (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hSC).1)
  have hS_prod : S.prod ≤ n := (Finset.mem_filter.1 hSC).2
  have hS_ne_D : S ≠ D := by rintro rfl; exact hD.not_ge hS_prod
  obtain ⟨T, hT⟩ := Multiset.le_iff_exists_add.1 hS_le
  have hT_ne : T ≠ 0 := by rintro rfl; exact hS_ne_D (by simpa using hT.symm)
  obtain ⟨q, hqT⟩ := Multiset.exists_mem_of_ne_zero hT_ne
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hqT
  have hqS_le : q ::ₘ S ≤ D :=
    Multiset.le_iff_exists_add.2 ⟨T', by rw [hT, Multiset.cons_add, Multiset.add_cons]⟩
  have hqD : q ∈ D := Multiset.mem_of_le hqS_le (Multiset.mem_cons_self q S)
  have hqS_prod : n < (q ::ₘ S).prod := by
    by_contra! hle'
    have := hSmax (q ::ₘ S) (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
      (Multiset.mem_powerset.2 hqS_le), hle'⟩)
    exact Nat.not_succ_le_self S.card (by simpa using this)
  have hS_ne : S ≠ 0 := by
    rintro rfl
    rw [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hqS_prod
    exact absurd hqS_prod (hD_le q hqD).not_gt
  exact ⟨S, q, hqS_le, hS_ne, hS_prod, by simpa [Multiset.prod_cons] using hqS_prod⟩

end Multiset
