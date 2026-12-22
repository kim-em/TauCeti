/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.Filter
public import TauCeti.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.Order.Field.HurwitzTriangle
public import TauCeti.Data.Set.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# Sharp lower bounds and equality cases for hyperbolic orbifold signature deficits

An orbifold signature $`(g; m_1, \ldots, m_r; c)` consists of a genus $`g : \mathbb{N}`, a multiset
$`e` of elliptic orders, and a cusp count $`c : \mathbb{N}`. Its *orbifold deficit* (the negative
orbifold Euler characteristic) in a division ring $`K` is

$`2g - 2 + \sum_i (1 - 1 / m_i) + c`,

or more generally $`-(\chi : K) + \sum_i (1 - 1 / m_i) + c` for an integer Euler characteristic
$`\chi \le 2` (with $`\chi = 2 - 2g` in the orientable surface case). Since
$`-(\chi : K) + \sum_i (1 - 1 / m_i) + c = -((\chi - c : \mathbb{Z}) : K) + \sum_i (1 - 1 / m_i)`,
every cusped or general orbifold deficit reduces directly to the cuspless Euler-characteristic
deficit $`-(\chi' : K) + \sum_i (1 - 1 / m_i)` with $`\chi' = \chi - c \le 1` (when $`1 \le c`) or
$`\chi' \le 2` (for arbitrary $`c : \mathbb{N}`). For a cofinite Fuchsian group $`\Gamma` of
signature $`(g; m_1, \ldots, m_r; c)`, the Gauss–Bonnet area formula expresses the hyperbolic
covolume of $`\Gamma` as $`2\pi` times this deficit, while positivity of covolume forces the deficit
to be strictly positive; for a finite tame group of automorphisms of a function field of genus
$`g \ge 2`, Riemann–Hurwitz identifies the cuspless ($`c = 0`) deficit with $`(2g - 2) / |G|`,
yielding Hurwitz's $`84(g - 1)` bound ({forward}`TauCeti.card_le_eighty_four_mul_sub_one`).

This file proves the two sharp positive lower bounds on orbifold deficits and their gaps to the
second-smallest values in an arbitrary linearly ordered field $`K`, together with their exact
equality characterizations and Hurwitz's $`84(g - 1)` bound in any characteristic-zero division
ring $`K`:

1. *Cusped / $`\chi \le 1` minimum $`1/6`*: whenever $`\chi \le 1` (in particular, whenever
   $`\chi \le 2` and $`1 \le c`) and the deficit is positive, it is at least $`1/6`, attained
   uniquely (among multisets $`e` with $`1 \notin e`) at $`\chi = 1, e = \{2, 3\}` (respectively
   $`\chi = 2`, $`g = 0`, $`c = 1`, $`e = \{2, 3\}`, the signature of
   $`\operatorname{PSL}(2, \mathbb{Z})`). Every other positive deficit with $`\chi \le 1` and
   $`1 \notin e` is at least $`1/4`, attained at $`(0; 2, 4; 1)`. The hypothesis $`1 \le c` is
   essential for uniqueness: without cusps, $`(0; 2, 2, 2, 3; 0)` also has deficit $`1/6`.
2. *Unconditional / $`\chi \le 2` minimum $`1/42` (Siegel / Hurwitz)*: whenever $`\chi \le 2` and
   the deficit is positive, it is at least $`1/42`, attained uniquely (among multisets $`e` with
   $`1 \notin e`) at $`\chi = 2` ($`g = 0`), $`c = 0` and $`e = \{2, 3, 7\}`. Every other positive
   deficit with $`\chi \le 2` and $`1 \notin e` is at least $`1/24`, attained at $`(0; 2, 3, 8; 0)`.

Because $`1 - 1 / (1 : K) = 0` and $`1 - 1 / (0 : K) = 1`
({forward}`Multiset.sum_one_sub_one_div_eq_sum_filter_add_count_zero`), the lower bounds $`1/42` and
$`1/6` (and hence {forward}`TauCeti.card_le_eighty_four_mul_sub_one`) hold for all multisets
{forward_lean (ns := TauCeti)}`(e : Multiset ℕ)` and all order maps $`f : \alpha \to \mathbb{N}`
without any lower-bound or finiteness assumptions. The multiset uniqueness and second-smallest
deficit theorems require only $`1 \notin e`. Combining the multiset bounds and characterizations
with {name}`Set.exists_finsum_mem_comp_eq_multiset_sum_map`,
{name}`Set.Finite.finsum_mem_comp_eq_multiset_sum_map`, and
{name}`Set.Finite.map_toFinset_val_eq_iff` yields the unconditional {name}`finsum` lower bounds and,
under hs : {forward_lean (ns := TauCeti)}`Set.Finite (s : Set α)` and
{forward_lean (ns := TauCeti)}`∀ x ∈ (s : Set α), (f : α → ℕ) x ≠ 1`, the {name}`finsum` equality
characterizations over an orbit set {forward_lean (ns := TauCeti)}`(s : Set α)` with
stabilizer-order function $`f : \alpha \to \mathbb{N}`, characterizing the minimal signatures
directly via the fibre cardinalities
{forward_lean (ns := TauCeti)}`Nat.card {x // x ∈ (s : Set α) ∧ (f : α → ℕ) x = m}`.

## Main results

* {forward}`Multiset.sum_one_sub_one_div_nonneg`, {forward}`Multiset.sum_one_sub_one_div_le_card`,
  {forward}`Multiset.sum_one_sub_one_div_eq_sum_filter_add_count_zero`,
  {forward}`TauCeti.half_le_one_sub_one_div`,
  {forward}`TauCeti.card_div_two_le_sum_one_sub_one_div`, and
  {forward}`TauCeti.sum_one_sub_one_div_eq_card_div_two`: bounds and identities for elliptic defect
  sums.
* {forward}`TauCeti.one_div_six_le_neg_intCast_add_sum_one_sub_one_div_of_le_one`,
  {forward}`TauCeti.one_div_four_le_neg_intCast_add_sum_one_sub_one_div_of_le_one_of_ne`,
  {forward}`TauCeti.neg_intCast_add_sum_one_sub_one_div_eq_one_div_six_iff_of_le_one`,
  {forward}`TauCeti.one_div_forty_two_le_neg_intCast_add_sum_one_sub_one_div`,
  {forward}`TauCeti.one_div_twenty_four_le_neg_intCast_add_sum_one_sub_one_div_of_ne`, and
  {forward}`TauCeti.neg_intCast_add_sum_one_sub_one_div_eq_one_div_forty_two_iff`: core cuspless
  Euler-characteristic bounds, second-smallest gaps, and equality characterizations for
  $`\chi \le 1` and $`\chi \le 2`.
* {forward}`TauCeti.one_div_forty_two_le_orbifold_deficit`,
  {forward}`TauCeti.one_div_twenty_four_le_orbifold_deficit_of_ne`, and
  {forward}`TauCeti.orbifold_deficit_eq_one_div_forty_two_iff`: Siegel's $`1/42` lower bound, the
  $`1/24` gap, and the $`(0; 2, 3, 7; 0)` equality characterization, with the cuspless bound
  {forward}`TauCeti.one_div_forty_two_le_hyperbolic_deficit` and Hurwitz's $`84(g - 1)` bound
  {forward}`TauCeti.card_le_eighty_four_mul_sub_one`.
* {forward}`TauCeti.one_div_six_le_orbifold_deficit`,
  {forward}`TauCeti.one_div_four_le_orbifold_deficit_of_ne`, and
  {forward}`TauCeti.orbifold_deficit_eq_one_div_six_iff`: the $`1/6` lower bound, $`1/4` gap, and
  $`(0; 2, 3; 1)` equality characterization for cusped signatures ($`1 \le c`).
* {forward}`TauCeti.one_div_forty_two_le_orbifold_deficit_finsum`,
  {forward}`TauCeti.orbifold_deficit_finsum_eq_one_div_forty_two_iff`,
  {forward}`TauCeti.one_div_six_le_orbifold_deficit_finsum`, and
  {forward}`TauCeti.orbifold_deficit_finsum_eq_one_div_six_iff`: {name}`finsum` and fibre-count
  forms (with Euler-characteristic versions
  {forward}`TauCeti.one_div_forty_two_le_neg_intCast_add_finsum_mem_one_sub_inv_add_natCast`,
  {forward}`TauCeti.neg_intCast_add_finsum_mem_one_sub_inv_add_natCast_eq_one_div_forty_two_iff`,
  {forward}`TauCeti.one_div_six_le_neg_intCast_add_finsum_mem_one_sub_inv_add_natCast`, and
  {forward}`TauCeti.neg_intCast_add_finsum_mem_one_sub_inv_add_natCast_eq_one_div_six_iff`).

## References

* C. L. Siegel, _Some remarks on discontinuous groups_, Ann. of Math. (2) 46 (1945), 708–718.
* G. Martin, _The geometry and arithmetic of Kleinian groups_, Handbook of Group Actions, Vol. III,
  ALM 40 (2018), Theorems 2.1–2.2.
* S. Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of Chicago Press, 1992,
  §4.3.
* H. Stichtenoth, _Algebraic Function Fields and Codes_, second edition, Exercise 3.18.
-/

public section

namespace Multiset

variable {K : Type*}

/-- Every term $`1 - 1 / n` for $`n : \mathbb{N}` is nonnegative in a linearly ordered field, so the
total elliptic defect {lean}`(e.map fun n ↦ 1 - 1 / n).sum` is nonnegative. -/
theorem sum_one_sub_one_div_nonneg [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e : Multiset ℕ) :
    0 ≤ (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum := by
  refine Multiset.sum_nonneg fun x hx ↦ ?_
  obtain ⟨n, _, rfl⟩ := Multiset.mem_map.mp hx
  exact Nat.one_sub_one_div_cast_nonneg n

/-- The total contribution of the branch points is at most their number. -/
theorem sum_one_sub_one_div_le_card [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e : Multiset ℕ) :
    (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum ≤ e.card := by
  have hcard : (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).card = e.card := Multiset.card_map _ _
  have hhigh : ∀ x ∈ e.map fun n : ℕ ↦ 1 - 1 / (n : K), x ≤ 1 := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := Multiset.mem_map.mp hx
    exact Nat.one_sub_one_div_cast_le_one n
  have := Multiset.sum_le_card_nsmul _ 1 hhigh
  rwa [hcard, nsmul_eq_mul, mul_one] at this

/-- Separating out $`0` and $`1` from {lean}`(e.map fun n ↦ 1 - 1 / n).sum`: each $`1` contributes
$`0`, while each $`0` contributes $`1 - 1 / 0 = 1`. -/
theorem sum_one_sub_one_div_eq_sum_filter_add_count_zero [DivisionRing K] (e : Multiset ℕ) :
    (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum =
      ((e.filter (2 ≤ ·)).map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + e.count 0 := by
  conv_lhs => rw [← Multiset.filter_add_not (2 ≤ ·) e]
  rw [Multiset.map_add, Multiset.sum_add]
  congr 1
  rw [Multiset.sum_map_eq_nsmul_single 0]
  · simp [Multiset.count_filter_of_pos]
  · intro n hn hmem
    have : n = 1 := by
      have := (Multiset.mem_filter.mp hmem).2
      omega
    subst this
    simp

end Multiset

namespace TauCeti

private theorem neg_intCast_add_sum_one_sub_one_div_filter_two_le {K : Type*} [DivisionRing K]
    (χ : ℤ) (e : Multiset ℕ) :
    -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum =
      -((χ - e.count 0 : ℤ) : K) +
        ((e.filter (2 ≤ ·)).map fun n : ℕ ↦ 1 - 1 / (n : K)).sum := by
  rw [e.sum_one_sub_one_div_eq_sum_filter_add_count_zero]
  push_cast
  abel

private theorem neg_intCast_add_sum_one_sub_one_div_add_natCast_eq {K : Type*} [DivisionRing K]
    (χ : ℤ) (e : Multiset ℕ) (c : ℕ) :
    -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c =
      -((χ - c : ℤ) : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum := by
  push_cast
  abel

private theorem neg_intCast_two_sub_two_mul {K : Type*} [DivisionRing K] (g : ℕ) :
    -((2 - 2 * (g : ℤ) : ℤ) : K) = 2 * (g : K) - 2 := by
  push_cast
  abel

private theorem finsum_mem_one_sub_inv_eq_sum_map {K α : Type*} [DivisionRing K] {s : Set α}
    (hs : s.Finite) (f : α → ℕ) :
    ∑ᶠ x ∈ s, (1 - (f x : K)⁻¹) =
      ((hs.toFinset.val.map f).map fun n : ℕ ↦ 1 - 1 / (n : K)).sum := by
  simpa only [one_div] using
    hs.finsum_mem_comp_eq_multiset_sum_map f fun n : ℕ ↦ 1 - (n : K)⁻¹

private theorem one_notMem_map_toFinset_val {α : Type*} {s : Set α} (hs : s.Finite) {f : α → ℕ}
    (hf : ∀ x ∈ s, f x ≠ 1) : 1 ∉ hs.toFinset.val.map f := by
  simpa using hf

section CharZero

variable {K : Type*} [DivisionRing K] [CharZero K]

/-- If every index is two, the total contribution of the branch points is half their number: this
is the boundary case, where four branch points in genus zero give deficit zero. -/
theorem sum_one_sub_one_div_eq_card_div_two {e : Multiset ℕ} (he : ∀ n ∈ e, n = 2) :
    (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum = (e.card : K) / 2 := by
  have hconst : (e.map fun n : ℕ ↦ 1 - 1 / (n : K)) =
      Multiset.replicate e.card ((1 : K) / 2) := by
    rw [← Multiset.card_map (fun n : ℕ ↦ 1 - 1 / (n : K)) e]
    refine Multiset.eq_replicate_card.mpr fun x hx ↦ ?_
    obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp hx
    rw [he n hn]
    norm_num
  rw [hconst, Multiset.sum_replicate, nsmul_eq_mul, mul_one_div]

end CharZero

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Elementary defect estimates -/

/-- The contribution $`1 - 1 / n` of any natural number $`n \ne 1` is at least $`1 / 2`. -/
theorem half_le_one_sub_one_div {n : ℕ} (hn : n ≠ 1) : (1 : K) / 2 ≤ 1 - 1 / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · norm_num
  · have hn2 : (2 : K) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : K) < 2) hn2]

/-- Half the number of branch points is at most their total contribution when $`1 \notin e`. -/
theorem card_div_two_le_sum_one_sub_one_div {e : Multiset ℕ} (he : 1 ∉ e) :
    (e.card : K) / 2 ≤ (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum := by
  have hcard : (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).card = e.card := Multiset.card_map _ _
  have hlow : ∀ x ∈ e.map fun n : ℕ ↦ 1 - 1 / (n : K), (1 : K) / 2 ≤ x := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp hx
    exact half_le_one_sub_one_div fun h ↦ he (h ▸ hn)
  have := Multiset.card_nsmul_le_sum hlow
  rw [hcard, nsmul_eq_mul] at this
  linarith

/-! ### Core cuspless Euler-characteristic bounds ($`\chi \le 1` and $`\chi \le 2`) -/

/-- For $`\chi \le 1` and $`1 \notin e`, every positive deficit
$`-(\chi : K) + \sum_{n \in e} (1 - 1 / n)` other than {lean}`(χ, e) = (1, {2, 3})` is at least
$`1 / 4`, attained at $`(1, \{2, 4\})`. -/
theorem one_div_four_le_neg_intCast_add_sum_one_sub_one_div_of_le_one_of_ne
    {χ : ℤ} {e : Multiset ℕ} (hχ : χ ≤ 1) (he : 1 ∉ e)
    (hpos : 0 < -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum)
    (hne : ¬ (χ = 1 ∧ e = {2, 3})) :
    (1 : K) / 4 ≤ -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum := by
  have hlow : (e.card : K) / 2 ≤ (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum :=
    card_div_two_le_sum_one_sub_one_div he
  have hhigh : (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum ≤ e.card := e.sum_one_sub_one_div_le_card
  rcases (by omega : χ ≤ -1 ∨ χ = 0 ∨ χ = 1) with hneg | rfl | rfl
  · have hχ' : (χ : K) ≤ -1 := by exact_mod_cast hneg
    linarith [e.sum_one_sub_one_div_nonneg (K := K)]
  · have hne0 : e ≠ 0 := by
      rintro rfl
      simp at hpos
    have h1 : (1 : K) ≤ e.card := by exact_mod_cast Multiset.card_pos.mpr hne0
    simp only [Int.cast_zero, neg_zero, zero_add]
    linarith
  · have hne23 : e ≠ {2, 3} := fun h ↦ hne ⟨rfl, h⟩
    simp only [Int.cast_one] at hpos ⊢
    have hcard2 : 2 ≤ e.card := by
      have h1 : (1 : K) < e.card := by linarith
      have : (1 : ℕ) < e.card := by exact_mod_cast h1
      omega
    rcases eq_or_lt_of_le hcard2 with hc2 | hc3
    · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc2.symm
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_singleton, Multiset.sum_singleton] at hpos ⊢
      have hhyper : (1 : K) / a + 1 / b < 1 := by linarith
      linarith [one_div_four_le_hyperbolic_pair_deficit_of_ne hhyper hne23]
    · have hc3' : (3 : K) ≤ e.card := by exact_mod_cast hc3
      linarith

/-- For $`\chi \le 1` and any multiset {lean}`e : Multiset ℕ`, a positive deficit
$`-(\chi : K) + \sum_{n \in e} (1 - 1 / n)` is at least $`1 / 6`. -/
theorem one_div_six_le_neg_intCast_add_sum_one_sub_one_div_of_le_one
    {χ : ℤ} {e : Multiset ℕ} (hχ : χ ≤ 1)
    (hpos : 0 < -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum) :
    (1 : K) / 6 ≤ -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum := by
  rw [neg_intCast_add_sum_one_sub_one_div_filter_two_le] at hpos ⊢
  by_cases h : (χ - e.count 0 : ℤ) = 1 ∧ e.filter (2 ≤ ·) = {2, 3}
  · rcases h with ⟨hχ1, hf23⟩
    rw [hχ1, hf23]
    simp; norm_num
  · exact (by norm_num : (1 : K) / 6 ≤ 1 / 4).trans
      (one_div_four_le_neg_intCast_add_sum_one_sub_one_div_of_le_one_of_ne
        (by omega) (by simp) hpos h)

/-- With at least four entries in {lean}`e` ($`1 \notin e`) and sum strictly above $`2`, the
genus-zero deficit $`-2 + \sum (1 - 1 / n)` is at least $`1 / 6` (attained at
{lean}`({2, 2, 2, 3} : Multiset ℕ)`). -/
private theorem one_div_six_le_neg_two_add_sum_of_four_le_card {e : Multiset ℕ}
    (he : 1 ∉ e) (hc4 : 4 ≤ e.card)
    (hsum : 2 < (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum) :
    (1 : K) / 6 ≤ -2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum := by
  rcases lt_or_eq_of_le hc4 with hc5 | hc4'
  · have h5 : (5 : K) ≤ e.card := by exact_mod_cast hc5
    linarith [card_div_two_le_sum_one_sub_one_div (K := K) he]
  · obtain ⟨n, hn, hne2⟩ : ∃ n ∈ e, n ≠ 2 := by
      by_contra! hall
      rw [sum_one_sub_one_div_eq_card_div_two (K := K) hall, ← hc4'] at hsum
      norm_num at hsum
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hn
    have hdef : (2 : K) / 3 ≤ 1 - 1 / n := by
      have hn1 : n ≠ 1 := fun h ↦ he (h ▸ Multiset.mem_cons_self n t)
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · norm_num
      · have hn3 : (3 : K) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : K) < 3) hn3]
    have ht : 1 ∉ t := fun h ↦ he (Multiset.mem_cons_of_mem h)
    have ht3 : (t.card : K) = 3 := by
      have : t.card = 3 := by simpa using hc4'.symm
      exact_mod_cast this
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linarith [card_div_two_le_sum_one_sub_one_div (K := K) ht, ht3, hdef]

/-- For $`\chi \le 2` and $`1 \notin e`, every positive deficit
$`-(\chi : K) + \sum_{n \in e} (1 - 1 / n)` other than {lean}`(χ, e) = (2, {2, 3, 7})` is at least
$`1 / 24`, attained at $`(2, \{2, 3, 8\})`. -/
theorem one_div_twenty_four_le_neg_intCast_add_sum_one_sub_one_div_of_ne
    {χ : ℤ} {e : Multiset ℕ} (hχ : χ ≤ 2) (he : 1 ∉ e)
    (hpos : 0 < -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum)
    (hne : ¬ (χ = 2 ∧ e = {2, 3, 7})) :
    (1 : K) / 24 ≤ -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum := by
  rcases hχ.lt_or_eq with hlt | rfl
  · exact (by norm_num : (1 : K) / 24 ≤ 1 / 6).trans
      (one_div_six_le_neg_intCast_add_sum_one_sub_one_div_of_le_one (by omega) hpos)
  · have hne7 : e ≠ {2, 3, 7} := fun h ↦ hne ⟨rfl, h⟩
    have hhigh : (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum ≤ e.card := e.sum_one_sub_one_div_le_card
    simp only [Int.cast_ofNat] at hpos ⊢
    have hcard3 : 3 ≤ e.card := by
      have h2 : (2 : K) < e.card := by linarith
      have : (2 : ℕ) < e.card := by exact_mod_cast h2
      omega
    rcases eq_or_lt_of_le hcard3 with hc3 | hc4
    · obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp hc3.symm
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_singleton, Multiset.sum_singleton] at hpos ⊢
      have hhyper : (1 : K) / a + 1 / b + 1 / c < 1 := by linarith
      linarith [one_div_twenty_four_le_hyperbolic_triangle_deficit_of_ne hhyper hne7]
    · linarith [one_div_six_le_neg_two_add_sum_of_four_le_card (K := K) he hc4 (by linarith)]

/-- For any integer $`\chi \le 2` and multiset {lean}`e : Multiset ℕ`, a positive deficit
$`-(\chi : K) + \sum_{n \in e} (1 - 1 / n)` is at least $`1 / 42`. -/
theorem one_div_forty_two_le_neg_intCast_add_sum_one_sub_one_div
    {χ : ℤ} {e : Multiset ℕ} (hχ : χ ≤ 2)
    (hpos : 0 < -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum) :
    (1 : K) / 42 ≤ -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum := by
  rw [neg_intCast_add_sum_one_sub_one_div_filter_two_le] at hpos ⊢
  by_cases h : (χ - e.count 0 : ℤ) = 2 ∧ e.filter (2 ≤ ·) = {2, 3, 7}
  · rcases h with ⟨hχ2, hf7⟩
    rw [hχ2, hf7]
    simp; norm_num
  · exact (by norm_num : (1 : K) / 42 ≤ 1 / 24).trans
      (one_div_twenty_four_le_neg_intCast_add_sum_one_sub_one_div_of_ne
        (by omega) (by simp) hpos h)

/-! ### Cusped orbifold deficits ($`1 \le c`): $`1 / 6` bound and $`1 / 4` gap -/

/-- For $`\chi \le 2`, $`1 \le c`, and $`1 \notin e`, every positive orbifold deficit
$`-(\chi : K) + \sum_{n \in e} (1 - 1 / n) + c` other than {lean}`(χ, c, e) = (2, 1, {2, 3})` is at
least $`1 / 4`, attained at $`(2, 1, \{2, 4\})` (genus $`0`, one cusp, and elliptic orders $`2, 4`).
-/
theorem one_div_four_le_neg_intCast_add_sum_one_sub_one_div_add_natCast_of_ne
    {χ : ℤ} {c : ℕ} {e : Multiset ℕ}
    (hχ : χ ≤ 2) (hc : 1 ≤ c) (he : 1 ∉ e)
    (hpos : 0 < -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c)
    (hne : ¬ (χ = 2 ∧ c = 1 ∧ e = {2, 3})) :
    (1 : K) / 4 ≤ -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c := by
  rw [neg_intCast_add_sum_one_sub_one_div_add_natCast_eq] at hpos ⊢
  exact one_div_four_le_neg_intCast_add_sum_one_sub_one_div_of_le_one_of_ne
    (by omega) he hpos fun ⟨_, h23⟩ ↦ hne ⟨by omega, by omega, h23⟩

/-- For $`\chi \le 2`, $`1 \le c`, and any multiset {lean}`e : Multiset ℕ`, a positive orbifold
deficit $`-(\chi : K) + \sum_{n \in e} (1 - 1 / n) + c` is at least $`1 / 6`. -/
theorem one_div_six_le_neg_intCast_add_sum_one_sub_one_div_add_natCast
    {χ : ℤ} {c : ℕ} {e : Multiset ℕ} (hχ : χ ≤ 2) (hc : 1 ≤ c)
    (hpos : 0 < -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c) :
    (1 : K) / 6 ≤ -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c := by
  rw [neg_intCast_add_sum_one_sub_one_div_add_natCast_eq] at hpos ⊢
  exact one_div_six_le_neg_intCast_add_sum_one_sub_one_div_of_le_one (by omega) hpos

/-- *Second-smallest cusped orbifold deficit*: for $`1 \le c` and $`1 \notin e`, every positive
deficit $`2g - 2 + \sum_{n \in e} (1 - 1 / n) + c` other than {lean}`(g, c, e) = (0, 1, {2, 3})` is
at least $`1 / 4`, attained at $`(0, 1, \{2, 4\})`. -/
theorem one_div_four_le_orbifold_deficit_of_ne {g c : ℕ} {e : Multiset ℕ}
    (hc : 1 ≤ c) (he : 1 ∉ e)
    (hpos : 0 < 2 * (g : K) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c)
    (hne : ¬ (g = 0 ∧ c = 1 ∧ e = {2, 3})) :
    (1 : K) / 4 ≤ 2 * (g : K) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c := by
  rw [← neg_intCast_two_sub_two_mul] at hpos ⊢
  exact one_div_four_le_neg_intCast_add_sum_one_sub_one_div_add_natCast_of_ne
    (by omega) hc he hpos fun ⟨_, hc1, he23⟩ ↦ hne ⟨by omega, hc1, he23⟩

/-- *Sharp lower bound for cusped orbifold deficits*: for $`1 \le c` and any multiset {lean}`e`, a
positive deficit $`2g - 2 + \sum_{n \in e} (1 - 1 / n) + c` is at least $`1 / 6`. -/
theorem one_div_six_le_orbifold_deficit {g c : ℕ} {e : Multiset ℕ}
    (hc : 1 ≤ c)
    (hpos : 0 < 2 * (g : K) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c) :
    (1 : K) / 6 ≤ 2 * (g : K) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c := by
  rw [← neg_intCast_two_sub_two_mul] at hpos ⊢
  exact one_div_six_le_neg_intCast_add_sum_one_sub_one_div_add_natCast (by omega) hc hpos

/-! ### General orbifold deficits ($`c : \mathbb{N}`): Siegel's $`1 / 42` bound and $`1 / 24` gap -/

/-- For $`\chi \le 2`, arbitrary $`c : \mathbb{N}`, and $`1 \notin e`, every positive orbifold
deficit $`-(\chi : K) + \sum_{n \in e} (1 - 1 / n) + c` other than
{lean}`(χ, c, e) = (2, 0, {2, 3, 7})` is at least $`1 / 24`, attained at $`(2, 0, \{2, 3, 8\})`. -/
theorem one_div_twenty_four_le_neg_intCast_add_sum_one_sub_one_div_add_natCast_of_ne
    {χ : ℤ} {c : ℕ} {e : Multiset ℕ}
    (hχ : χ ≤ 2) (he : 1 ∉ e)
    (hpos : 0 < -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c)
    (hne : ¬ (χ = 2 ∧ c = 0 ∧ e = {2, 3, 7})) :
    (1 : K) / 24 ≤ -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c := by
  rw [neg_intCast_add_sum_one_sub_one_div_add_natCast_eq] at hpos ⊢
  exact one_div_twenty_four_le_neg_intCast_add_sum_one_sub_one_div_of_ne
    (by omega) he hpos fun ⟨_, h7⟩ ↦ hne ⟨by omega, by omega, h7⟩

/-- *Siegel's numerical $`1 / 42` bound with cusps (Euler-characteristic form).* For $`\chi \le 2`,
arbitrary $`c : \mathbb{N}`, and any multiset {lean}`e : Multiset ℕ`, a positive orbifold deficit
$`-(\chi : K) + \sum_{n \in e} (1 - 1 / n) + c` is at least $`1 / 42`. -/
theorem one_div_forty_two_le_neg_intCast_add_sum_one_sub_one_div_add_natCast
    {χ : ℤ} {c : ℕ} {e : Multiset ℕ} (hχ : χ ≤ 2)
    (hpos : 0 < -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c) :
    (1 : K) / 42 ≤ -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c := by
  rw [neg_intCast_add_sum_one_sub_one_div_add_natCast_eq] at hpos ⊢
  exact one_div_forty_two_le_neg_intCast_add_sum_one_sub_one_div (by omega) hpos

/-- *Second-smallest orbifold deficit*: for any $`g c : \mathbb{N}` and $`1 \notin e`, every
positive deficit $`2g - 2 + \sum_{n \in e} (1 - 1 / n) + c` other than
{lean}`(g, c, e) = (0, 0, {2, 3, 7})` is at least $`1 / 24`, attained at $`(0, 0, \{2, 3, 8\})`. -/
theorem one_div_twenty_four_le_orbifold_deficit_of_ne {g c : ℕ} {e : Multiset ℕ}
    (he : 1 ∉ e)
    (hpos : 0 < 2 * (g : K) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c)
    (hne : ¬ (g = 0 ∧ c = 0 ∧ e = {2, 3, 7})) :
    (1 : K) / 24 ≤ 2 * (g : K) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c := by
  rw [← neg_intCast_two_sub_two_mul] at hpos ⊢
  exact one_div_twenty_four_le_neg_intCast_add_sum_one_sub_one_div_add_natCast_of_ne
    (by omega) he hpos fun ⟨_, hc0, he7⟩ ↦ hne ⟨by omega, hc0, he7⟩

/-- *Siegel's numerical $`1 / 42` bound for orbifold deficits*: for any genus {lean}`g`, cusp count
{lean}`c`, and multiset {lean}`e`, a positive deficit $`2g - 2 + \sum_{n \in e} (1 - 1 / n) + c` is
at least $`1 / 42`. -/
theorem one_div_forty_two_le_orbifold_deficit {g c : ℕ} {e : Multiset ℕ}
    (hpos : 0 < 2 * (g : K) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c) :
    (1 : K) / 42 ≤ 2 * (g : K) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c := by
  rw [← neg_intCast_two_sub_two_mul] at hpos ⊢
  exact one_div_forty_two_le_neg_intCast_add_sum_one_sub_one_div_add_natCast (by omega) hpos

/-- *The sharp numerical bound for hyperbolic branch data*: for any genus $`\gamma : \mathbb{N}` and
multiset {lean}`e : Multiset ℕ`, a positive cuspless deficit
$`2\gamma - 2 + \sum_{n \in e} (1 - 1 / n)` is at least $`1 / 42`. -/
theorem one_div_forty_two_le_hyperbolic_deficit {γ : ℕ} {e : Multiset ℕ}
    (hpos : 0 < 2 * (γ : K) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum) :
    (1 : K) / 42 ≤ 2 * (γ : K) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum := by
  rw [← neg_intCast_two_sub_two_mul] at hpos ⊢
  exact one_div_forty_two_le_neg_intCast_add_sum_one_sub_one_div (by omega) hpos

/-! ### {name}`finsum` lower bounds for elliptic orbit sets -/

/-- *Siegel's $`1 / 42` bound in {name}`finsum` form (Euler-characteristic version).* For any
$`\chi \le 2`, cusp count $`c : \mathbb{N}`, set {lean}`s : Set α`, and map
$`f : \alpha \to \mathbb{N}`, if {lean}`0 < -(χ : K) + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c`, then that
deficit is at least $`1 / 42`. Neither finiteness of {lean}`s` nor a lower bound on {lean}`f` is
needed. -/
theorem one_div_forty_two_le_neg_intCast_add_finsum_mem_one_sub_inv_add_natCast
    {α : Type*} {s : Set α} {f : α → ℕ} {χ : ℤ} {c : ℕ} (hχ : χ ≤ 2)
    (hpos : 0 < -(χ : K) + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c) :
    (1 : K) / 42 ≤ -(χ : K) + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c := by
  obtain ⟨e, he⟩ := s.exists_finsum_mem_comp_eq_multiset_sum_map f fun n : ℕ ↦ 1 - 1 / (n : K)
  simp_rw [← one_div, he] at hpos ⊢
  exact one_div_forty_two_le_neg_intCast_add_sum_one_sub_one_div_add_natCast hχ hpos

/-- *Siegel's $`1 / 42` bound in {name}`finsum` form (genus version).* For any $`g c : \mathbb{N}`,
set {lean}`s : Set α` and $`f : \alpha \to \mathbb{N}`, if
{lean}`0 < 2 * (g : K) - 2 + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c`, then
{lean}`(1 : K) / 42 ≤ 2 * (g : K) - 2 + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c`. -/
theorem one_div_forty_two_le_orbifold_deficit_finsum {α : Type*} {s : Set α}
    {f : α → ℕ} {g c : ℕ}
    (hpos : 0 < 2 * (g : K) - 2 + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c) :
    (1 : K) / 42 ≤ 2 * (g : K) - 2 + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c := by
  rw [← neg_intCast_two_sub_two_mul] at hpos ⊢
  exact one_div_forty_two_le_neg_intCast_add_finsum_mem_one_sub_inv_add_natCast (by omega) hpos

/-- *Cusped $`1 / 6` bound in {name}`finsum` form (Euler-characteristic version).* For
$`\chi \le 2`, $`1 \le c`, any set {lean}`s : Set α`, and any $`f : \alpha \to \mathbb{N}`, a
positive deficit {lean}`-(χ : K) + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c` is at least $`1 / 6`. -/
theorem one_div_six_le_neg_intCast_add_finsum_mem_one_sub_inv_add_natCast
    {α : Type*} {s : Set α} {f : α → ℕ} {χ : ℤ} {c : ℕ} (hχ : χ ≤ 2) (hc : 1 ≤ c)
    (hpos : 0 < -(χ : K) + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c) :
    (1 : K) / 6 ≤ -(χ : K) + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c := by
  obtain ⟨e, he⟩ := s.exists_finsum_mem_comp_eq_multiset_sum_map f fun n : ℕ ↦ 1 - 1 / (n : K)
  simp_rw [← one_div, he] at hpos ⊢
  exact one_div_six_le_neg_intCast_add_sum_one_sub_one_div_add_natCast hχ hc hpos

/-- *Cusped $`1 / 6` bound in {name}`finsum` form (genus version).* For $`1 \le c`, any set
{lean}`s : Set α`, and any $`f : \alpha \to \mathbb{N}`, if
{lean}`0 < 2 * (g : K) - 2 + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c`, then
{lean}`(1 : K) / 6 ≤ 2 * (g : K) - 2 + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c`. -/
theorem one_div_six_le_orbifold_deficit_finsum {α : Type*} {s : Set α}
    {f : α → ℕ} {g c : ℕ} (hc : 1 ≤ c)
    (hpos : 0 < 2 * (g : K) - 2 + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c) :
    (1 : K) / 6 ≤ 2 * (g : K) - 2 + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c := by
  rw [← neg_intCast_two_sub_two_mul] at hpos ⊢
  exact one_div_six_le_neg_intCast_add_finsum_mem_one_sub_inv_add_natCast (by omega) hc hpos

end OrderedField

/-! ### Equality characterizations, Hurwitz's $`84(g - 1)` bound, and witness checks -/

section CharZeroEqualities

variable {K : Type*} [DivisionRing K] [CharZero K]

/-- For $`\chi \le 1` and $`1 \notin e`, $`-(\chi : K) + \sum_{n \in e} (1 - 1 / n) = 1 / 6` holds
in any characteristic-zero division ring if and only if $`\chi = 1` and {lean}`e = {2, 3}`. -/
theorem neg_intCast_add_sum_one_sub_one_div_eq_one_div_six_iff_of_le_one
    {χ : ℤ} {e : Multiset ℕ} (hχ : χ ≤ 1) (he : 1 ∉ e) :
    -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum = 1 / 6 ↔ χ = 1 ∧ e = {2, 3} := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have heqQ : -(χ : ℚ) + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum = 1 / 6 := by
      rw [← Rat.cast_inj (α := K)]
      simpa using heq
    by_contra hne
    linarith [one_div_four_le_neg_intCast_add_sum_one_sub_one_div_of_le_one_of_ne
      (K := ℚ) hχ he (by linarith) hne]
  · rintro ⟨rfl, rfl⟩
    simp; norm_num

/-- For $`\chi \le 2` and $`1 \notin e`, $`-(\chi : K) + \sum_{n \in e} (1 - 1 / n) = 1 / 42` holds
in any characteristic-zero division ring if and only if $`\chi = 2` and {lean}`e = {2, 3, 7}`. -/
theorem neg_intCast_add_sum_one_sub_one_div_eq_one_div_forty_two_iff
    {χ : ℤ} {e : Multiset ℕ} (hχ : χ ≤ 2) (he : 1 ∉ e) :
    -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum = 1 / 42 ↔ χ = 2 ∧ e = {2, 3, 7} := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have heqQ : -(χ : ℚ) + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum = 1 / 42 := by
      rw [← Rat.cast_inj (α := K)]
      simpa using heq
    by_contra hne
    linarith [one_div_twenty_four_le_neg_intCast_add_sum_one_sub_one_div_of_ne
      (K := ℚ) hχ he (by linarith) hne]
  · rintro ⟨rfl, rfl⟩
    simp; norm_num

/-- For $`\chi \le 2`, $`1 \le c`, and $`1 \notin e`,
$`-(\chi : K) + \sum_{n \in e} (1 - 1 / n) + c = 1 / 6` holds in any characteristic-zero division
ring if and only if $`\chi = 2`, $`c = 1`, and {lean}`e = {2, 3}`. -/
theorem neg_intCast_add_sum_one_sub_one_div_add_natCast_eq_one_div_six_iff
    {χ : ℤ} {c : ℕ} {e : Multiset ℕ} (hχ : χ ≤ 2) (hc : 1 ≤ c) (he : 1 ∉ e) :
    -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c = 1 / 6 ↔
      χ = 2 ∧ c = 1 ∧ e = {2, 3} := by
  rw [neg_intCast_add_sum_one_sub_one_div_add_natCast_eq,
    neg_intCast_add_sum_one_sub_one_div_eq_one_div_six_iff_of_le_one (by omega) he]
  exact ⟨fun ⟨_, h23⟩ ↦ ⟨by omega, by omega, h23⟩, fun ⟨_, _, h23⟩ ↦ ⟨by omega, h23⟩⟩

/-- *Equality case for cusped orbifold deficits*: for $`1 \le c` and $`1 \notin e`, the deficit
$`2g - 2 + \sum_{n \in e} (1 - 1 / n) + c` equals $`1 / 6` in any characteristic-zero division ring
if and only if $`g = 0`, $`c = 1`, and {lean}`e = {2, 3}`. -/
theorem orbifold_deficit_eq_one_div_six_iff {g c : ℕ} {e : Multiset ℕ}
    (hc : 1 ≤ c) (he : 1 ∉ e) :
    2 * (g : K) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c = 1 / 6 ↔
      g = 0 ∧ c = 1 ∧ e = {2, 3} := by
  rw [← neg_intCast_two_sub_two_mul,
    neg_intCast_add_sum_one_sub_one_div_add_natCast_eq_one_div_six_iff (by omega) hc he]
  exact and_congr_left' ⟨by omega, by omega⟩

/-- For $`\chi \le 2`, arbitrary $`c : \mathbb{N}`, and $`1 \notin e`,
$`-(\chi : K) + \sum_{n \in e} (1 - 1 / n) + c = 1 / 42` holds in any characteristic-zero division
ring if and only if $`\chi = 2`, $`c = 0`, and {lean}`e = {2, 3, 7}`. -/
theorem neg_intCast_add_sum_one_sub_one_div_add_natCast_eq_one_div_forty_two_iff
    {χ : ℤ} {c : ℕ} {e : Multiset ℕ} (hχ : χ ≤ 2) (he : 1 ∉ e) :
    -(χ : K) + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c = 1 / 42 ↔
      χ = 2 ∧ c = 0 ∧ e = {2, 3, 7} := by
  rw [neg_intCast_add_sum_one_sub_one_div_add_natCast_eq,
    neg_intCast_add_sum_one_sub_one_div_eq_one_div_forty_two_iff (by omega) he]
  exact ⟨fun ⟨_, h7⟩ ↦ ⟨by omega, by omega, h7⟩, fun ⟨_, _, h7⟩ ↦ ⟨by omega, h7⟩⟩

/-- *Equality case of Siegel's $`1 / 42` bound*: for any genus {lean}`g`, cusp count {lean}`c`, and
$`1 \notin e`, $`2g - 2 + \sum_{n \in e} (1 - 1 / n) + c = 1 / 42` holds in any characteristic-zero
division ring if and only if $`g = 0`, $`c = 0`, and {lean}`e = {2, 3, 7}`. -/
theorem orbifold_deficit_eq_one_div_forty_two_iff {g c : ℕ} {e : Multiset ℕ}
    (he : 1 ∉ e) :
    2 * (g : K) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + c = 1 / 42 ↔
      g = 0 ∧ c = 0 ∧ e = {2, 3, 7} := by
  rw [← neg_intCast_two_sub_two_mul,
    neg_intCast_add_sum_one_sub_one_div_add_natCast_eq_one_div_forty_two_iff (by omega) he]
  exact and_congr_left' ⟨by omega, by omega⟩

/-- *The numerical half of the Hurwitz bound*: if $`n (2\gamma - 2 + \sum_i (1 - 1 / e_i)) = 2g - 2`
in a characteristic-zero division ring {lean}`K` with $`g \ge 2`, then $`n \le 84 (g - 1)`. -/
theorem card_le_eighty_four_mul_sub_one {n g γ : ℕ} {e : Multiset ℕ} (hg : 2 ≤ g)
    (hkey : (n : K) * (2 * (γ : K) - 2 + (e.map fun m : ℕ ↦ 1 - 1 / (m : K)).sum) =
      2 * (g : K) - 2) :
    n ≤ 84 * (g - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have hkeyQ : (n : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun m : ℕ ↦ 1 - 1 / (m : ℚ)).sum) =
      2 * (g : ℚ) - 2 := by
    rw [← Rat.cast_inj (α := K)]
    simpa [one_div] using hkey
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hgQ : (2 : ℚ) ≤ g := by exact_mod_cast hg
  have hDpos : 0 < 2 * (γ : ℚ) - 2 + (e.map fun m : ℕ ↦ 1 - 1 / (m : ℚ)).sum := by
    by_contra hcon
    have hle := mul_nonpos_of_nonneg_of_nonpos hnQ.le (not_lt.mp hcon)
    rw [hkeyQ] at hle
    linarith
  have hmul := mul_le_mul_of_nonneg_left (one_div_forty_two_le_hyperbolic_deficit hDpos) hnQ.le
  rw [hkeyQ] at hmul
  have hnat : (n : ℚ) ≤ ((84 * (g - 1) : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)]
    linarith
  exact_mod_cast hnat

/-- *Equality case of Siegel's $`1 / 42` bound in {name}`finsum` form (Euler-characteristic
version).* For a finite set {lean}`s : Set α`, $`f : \alpha \to \mathbb{N}` with
{lean}`∀ x ∈ s, f x ≠ 1`, and $`\chi \le 2`,
{lean}`-(χ : K) + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c = 1 / 42` holds in any characteristic-zero
division ring if and only if $`\chi = 2`, $`c = 0`, and each fibre $`\{x \in s \mid f(x) = m\}` has
cardinality {forward_lean}`Multiset.count m {2, 3, 7}`. Finiteness of {lean}`s` is necessary for the
converse because {name}`Nat.card` vanishes on infinite fibres. -/
theorem neg_intCast_add_finsum_mem_one_sub_inv_add_natCast_eq_one_div_forty_two_iff
    {α : Type*} {s : Set α} (hs : s.Finite) {f : α → ℕ} {χ : ℤ} {c : ℕ}
    (hχ : χ ≤ 2) (hf : ∀ x ∈ s, f x ≠ 1) :
    -(χ : K) + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c = 1 / 42 ↔
      χ = 2 ∧ c = 0 ∧ ∀ m : ℕ, Nat.card {x // x ∈ s ∧ f x = m} = Multiset.count m {2, 3, 7} := by
  rw [finsum_mem_one_sub_inv_eq_sum_map hs f,
    neg_intCast_add_sum_one_sub_one_div_add_natCast_eq_one_div_forty_two_iff hχ
      (one_notMem_map_toFinset_val hs hf),
    hs.map_toFinset_val_eq_iff]
  simp_rw [Set.ncard_ofPred]

/-- *Equality case of Siegel's $`1 / 42` bound in {name}`finsum` form (genus version).* For a finite
set {lean}`s : Set α` and $`f : \alpha \to \mathbb{N}` with {lean}`∀ x ∈ s, f x ≠ 1`,
{lean}`2 * (g : K) - 2 + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c = 1 / 42` holds in any
characteristic-zero division ring if and only if $`g = 0`, $`c = 0`, and
{lean}`∀ m, Nat.card {x // x ∈ s ∧ f x = m} = Multiset.count m {2, 3, 7}`. -/
theorem orbifold_deficit_finsum_eq_one_div_forty_two_iff {α : Type*} {s : Set α}
    (hs : s.Finite) {f : α → ℕ} {g c : ℕ} (hf : ∀ x ∈ s, f x ≠ 1) :
    2 * (g : K) - 2 + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c = 1 / 42 ↔
      g = 0 ∧ c = 0 ∧ ∀ m : ℕ, Nat.card {x // x ∈ s ∧ f x = m} = Multiset.count m {2, 3, 7} := by
  rw [← neg_intCast_two_sub_two_mul,
    neg_intCast_add_finsum_mem_one_sub_inv_add_natCast_eq_one_div_forty_two_iff hs (by omega) hf]
  exact and_congr_left' ⟨by omega, by omega⟩

/-- *Equality case of the cusped $`1 / 6` bound in {name}`finsum` form (Euler-characteristic
version).* For a finite set {lean}`s : Set α`, $`f : \alpha \to \mathbb{N}` with
{lean}`∀ x ∈ s, f x ≠ 1`, $`\chi \le 2`, and $`1 \le c`,
{lean}`-(χ : K) + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c = 1 / 6` holds in any characteristic-zero
division ring if and only if $`\chi = 2`, $`c = 1`, and
{lean}`∀ m, Nat.card {x // x ∈ s ∧ f x = m} = Multiset.count m {2, 3}`. -/
theorem neg_intCast_add_finsum_mem_one_sub_inv_add_natCast_eq_one_div_six_iff
    {α : Type*} {s : Set α} (hs : s.Finite) {f : α → ℕ} {χ : ℤ} {c : ℕ}
    (hχ : χ ≤ 2) (hc : 1 ≤ c) (hf : ∀ x ∈ s, f x ≠ 1) :
    -(χ : K) + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c = 1 / 6 ↔
      χ = 2 ∧ c = 1 ∧ ∀ m : ℕ, Nat.card {x // x ∈ s ∧ f x = m} = Multiset.count m {2, 3} := by
  rw [finsum_mem_one_sub_inv_eq_sum_map hs f,
    neg_intCast_add_sum_one_sub_one_div_add_natCast_eq_one_div_six_iff hχ hc
      (one_notMem_map_toFinset_val hs hf),
    hs.map_toFinset_val_eq_iff]
  simp_rw [Set.ncard_ofPred]

/-- *Equality case of the cusped $`1 / 6` bound in {name}`finsum` form (genus version).* For a
finite set {lean}`s : Set α`, $`f : \alpha \to \mathbb{N}` with {lean}`∀ x ∈ s, f x ≠ 1`, and
$`1 \le c`, {lean}`2 * (g : K) - 2 + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c = 1 / 6` holds in any
characteristic-zero division ring if and only if $`g = 0`, $`c = 1`, and
{lean}`∀ m, Nat.card {x // x ∈ s ∧ f x = m} = Multiset.count m {2, 3}`. -/
theorem orbifold_deficit_finsum_eq_one_div_six_iff {α : Type*} {s : Set α}
    (hs : s.Finite) {f : α → ℕ} {g c : ℕ} (hc : 1 ≤ c) (hf : ∀ x ∈ s, f x ≠ 1) :
    2 * (g : K) - 2 + (∑ᶠ x ∈ s, (1 - (f x : K)⁻¹)) + c = 1 / 6 ↔
      g = 0 ∧ c = 1 ∧ ∀ m : ℕ, Nat.card {x // x ∈ s ∧ f x = m} = Multiset.count m {2, 3} := by
  rw [← neg_intCast_two_sub_two_mul,
    neg_intCast_add_finsum_mem_one_sub_inv_add_natCast_eq_one_div_six_iff hs (by omega) hc hf]
  exact and_congr_left' ⟨by omega, by omega⟩

/-- The genus-zero branch data $`(2, 3, 7)` attains the cuspless bound $`1 / 42`, showing that the
constant in {name}`TauCeti.one_div_forty_two_le_hyperbolic_deficit` is sharp. -/
theorem hyperbolic_deficit_two_three_seven :
    2 * ((0 : ℕ) : K) - 2 +
        (({2, 3, 7} : Multiset ℕ).map fun n : ℕ ↦ 1 - 1 / (n : K)).sum = 1 / 42 := by
  simp; norm_num

-- Boundary and witness signature checks: `(0; 2, 3, 8; 0)`, `(0; 2, 2, 2, 3; 0)`,
-- `(0; 2, 2, 2, 2; 0)`, `(0; 2, 3; 1)`, and `(0; 2, 2; 1)`.
example :
    2 * ((0 : ℕ) : K) - 2 +
        (({2, 3, 8} : Multiset ℕ).map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + (0 : ℕ) = 1 / 24 := by
  simp; norm_num

example :
    2 * ((0 : ℕ) : K) - 2 +
        (({2, 2, 2, 3} : Multiset ℕ).map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + (0 : ℕ) = 1 / 6 := by
  simp; norm_num

example :
    2 * ((0 : ℕ) : K) - 2 +
        (({2, 2, 2, 2} : Multiset ℕ).map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + (0 : ℕ) = 0 := by
  simp; norm_num

example :
    2 * ((0 : ℕ) : K) - 2 +
        (({2, 3} : Multiset ℕ).map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + (1 : ℕ) = 1 / 6 := by
  simp; norm_num

example :
    2 * ((0 : ℕ) : K) - 2 +
        (({2, 2} : Multiset ℕ).map fun n : ℕ ↦ 1 - 1 / (n : K)).sum + (1 : ℕ) = 0 := by
  simp; norm_num

end CharZeroEqualities

end TauCeti
