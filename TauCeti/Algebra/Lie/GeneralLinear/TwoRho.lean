/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import TauCeti.Data.Finset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Signed root-count weights $`2\rho_r` on a finite index set

Given a finite index set $`n`, an ordering map $`l : n \to \alpha`, and a decidable relation
$`r : n \to n \to \mathrm{Prop}`, the signed root-count weight
$`\operatorname{twoRhoOn}(l, r, a) = \#\{b \mid r(a, b) \land l(b) < l(a)\} -
\#\{b \mid r(a, b) \land l(a) < l(b)\}` counts the net number of $`r`-related indices below
versus above $`a`. For a symmetric relation $`r` and an ordering $`l`
injective on $`r`-related pairs, this is the sum of the selected positive roots (used both in lowest
$`K`-type parameter combinatorics and in $`gl_n` Casimir eigenvalues).

## Main definitions and results

* {forward}`TauCeti.twoRhoOn`: the signed root-count weight
  $`\#\{b \mid r(a, b) \land l(b) < l(a)\} - \#\{b \mid r(a, b) \land l(a) < l(b)\}`.
* {forward}`TauCeti.twoRhoOn_def`: unfolding lemma for
  {forward (full := TauCeti.twoRhoOn)}`twoRhoOn`.
* {forward}`TauCeti.twoRhoOn_eq_of_lt_iff`: orderings agreeing on $`r(a)`-related strict comparisons
  give the same {forward (full := TauCeti.twoRhoOn)}`twoRhoOn` at $`a`.
* {forward}`TauCeti.twoRhoOn_neg`: negating $`l` negates $`\operatorname{twoRhoOn}(l, r)`.
* {forward}`TauCeti.abs_twoRhoOn_le_card_sub_one`, {forward}`TauCeti.abs_twoRhoOn_le`: the sharp
  bound $`|\operatorname{twoRhoOn}(l, r, a)| \le \operatorname{card}(n) - 1` and its consequence
  $`|\operatorname{twoRhoOn}(l, r, a)| \le \operatorname{card}(n)`.
* {forward}`TauCeti.even_twoRhoOn_top_add_card_sub_one`: for an injective ordering $`o` into a
  linear order, $`\operatorname{twoRhoOn}(o, (\_, \_) \mapsto \mathrm{True}, a)` has the parity of
  $`\operatorname{card} n - 1`.
* {forward}`TauCeti.twoRhoOn_comp`, {forward}`TauCeti.twoRhoOn_subtype`: the weight is computed on
  any set of indices containing those related to $`a`; in particular $`2\rho_r`, restricted to one
  class of $`r`, is the weight $`2\rho` of that class.
* {forward}`TauCeti.twoRhoOn_top_eq_add`: splitting {forward (full := TauCeti.twoRhoOn)}`twoRhoOn`
  for the universal relation into same-block ($`\varepsilon a = \varepsilon b`) and cross-block
  ($`\varepsilon a \ne \varepsilon b`) parts.
* {forward}`TauCeti.twoRhoOn_sub_twoRhoOn`, {forward}`TauCeti.two_le_twoRhoOn_sub_twoRhoOn`,
  {forward}`TauCeti.twoRhoOn_sub_twoRhoOn_le`: under $`\forall c,\ r(a, c) \leftrightarrow r(b, c)`,
  the difference formula for $`l b \le l a` and the lower bound $`2` when $`l(b) < l(a)` with
  $`r(a, a)` and $`r(a, b)`, together with the general upper bound
  $`2 \cdot (\operatorname{card} n - 1)`.
* {forward}`TauCeti.prod_prod_ite_div_eq_prod_zpow_twoRhoOn_sq`: for $`d` with nonzero entries, the
  product over all pairs of the ratio of $`d` at the index with the larger value of $`l` to $`d` at
  the other index is $`\left(\prod_a d(a)^{\operatorname{twoRhoOn}(l, \top, a)}\right)^2`.

## Provenance

Adapted from New.twoRho, New.twoRho_neg, New.abs_twoRho_le, and the compact/noncompact split inside
New.two_mul_lowestKType in src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to an
arbitrary decidable relation $`r` and ordering map $`l : n \to \alpha`.
{forward}`TauCeti.twoRhoOn_comp` and {forward}`TauCeti.twoRhoOn_subtype` are adapted in the same way
from New.twoRho_subtype in grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
[72fead1][grhlean-72fead1]. The product identity
{forward}`TauCeti.prod_prod_ite_div_eq_prod_zpow_twoRhoOn_sq` is adapted from
New.prod_prod_ite_div_eq_prod_zpow_twoRho_sq in
src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean of leanprover-community/riemann-hypothesis
at [bc0e48a9c6][riemannhypothesis-bc0e48a]
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from grh-lean),
for any commutative group with zero in place of $`\mathbb{R}` and without injectivity of $`l`.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti

variable {n : Type*} [Fintype n]

/-- The signed root-count weight
$`2\rho_r(a) = \#\{b \mid r(a, b) \land l(b) < l(a)\} - \#\{b \mid r(a, b) \land l(a) < l(b)\}`
associated to a relation {lean}`r` and an ordering map $`l : n \to \alpha`. For a symmetric relation
{lean}`r` and an ordering {lean}`l` injective on {lean}`r`-related pairs, this is the sum of the
selected positive roots. -/
def twoRhoOn {α : Type*} [LT α] [DecidableLT α] (l : n → α) (r : n → n → Prop)
    [DecidableRel r] (a : n) : ℤ :=
  ((Finset.univ.filter fun b ↦ r a b ∧ l b < l a).card : ℤ) -
    (Finset.univ.filter fun b ↦ r a b ∧ l a < l b).card

/-- Unfolding lemma for {name}`twoRhoOn`. -/
theorem twoRhoOn_def {α : Type*} [LT α] [DecidableLT α] (l : n → α) (r : n → n → Prop)
    [DecidableRel r] (a : n) :
    twoRhoOn l r a =
      ((Finset.univ.filter fun b ↦ r a b ∧ l b < l a).card : ℤ) -
        (Finset.univ.filter fun b ↦ r a b ∧ l a < l b).card :=
  (rfl)

/-- If two ordering maps {lean}`l₁` and {lean}`l₂` induce the same strict inequalities with
{lean}`a` on all {lean}`r a`-related indices, then {lean}`twoRhoOn l₁ r a = twoRhoOn l₂ r a`. -/
theorem twoRhoOn_eq_of_lt_iff {α β : Type*} [LT α] [DecidableLT α] [LT β] [DecidableLT β]
    {l₁ : n → α} {l₂ : n → β} {r : n → n → Prop} [DecidableRel r] {a : n}
    (hlt : ∀ b, r a b → (l₁ b < l₁ a ↔ l₂ b < l₂ a))
    (hgt : ∀ b, r a b → (l₁ a < l₁ b ↔ l₂ a < l₂ b)) :
    twoRhoOn l₁ r a = twoRhoOn l₂ r a := by
  rw [twoRhoOn_def, twoRhoOn_def,
    Finset.filter_congr fun b _ ↦ and_congr_right (hlt b),
    Finset.filter_congr fun b _ ↦ and_congr_right (hgt b)]

/-- Negating an ordered-group-valued ordering map {lean}`l` negates {lean}`twoRhoOn l r`. -/
@[simp]
theorem twoRhoOn_neg {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (l : n → α) (r : n → n → Prop) [DecidableRel r] (a : n) :
    twoRhoOn (-l) r a = -twoRhoOn l r a := by
  simp [twoRhoOn_def, Pi.neg_apply]

/-- Each entry of {lean}`twoRhoOn l r` has absolute value at most {lean}`Fintype.card n - 1`: the
index {lean}`a` itself either contributes to both filters (cancelling in the difference) or to
neither. -/
theorem abs_twoRhoOn_le_card_sub_one {α : Type*} [LT α] [DecidableLT α] (l : n → α)
    (r : n → n → Prop) [DecidableRel r] (a : n) :
    |twoRhoOn l r a| ≤ (Fintype.card n : ℤ) - 1 := by
  by_cases ha : r a a ∧ l a < l a
  · have h1 : 1 ≤ (Finset.univ.filter fun b ↦ r a b ∧ l b < l a).card :=
      Finset.card_pos.mpr ⟨a, by simp [ha]⟩
    have h2 : 1 ≤ (Finset.univ.filter fun b ↦ r a b ∧ l a < l b).card :=
      Finset.card_pos.mpr ⟨a, by simp [ha]⟩
    have h1' : (Finset.univ.filter fun b ↦ r a b ∧ l b < l a).card ≤ Fintype.card n :=
      (Finset.card_filter_le _ _).trans (by simp)
    have h2' : (Finset.univ.filter fun b ↦ r a b ∧ l a < l b).card ≤ Fintype.card n :=
      (Finset.card_filter_le _ _).trans (by simp)
    rw [twoRhoOn_def, abs_le]
    constructor <;> omega
  · have h1 : (Finset.univ.filter fun b ↦ r a b ∧ l b < l a).card < Fintype.card n :=
      Finset.card_lt_univ_of_notMem (x := a) (by simp [ha])
    have h2 : (Finset.univ.filter fun b ↦ r a b ∧ l a < l b).card < Fintype.card n :=
      Finset.card_lt_univ_of_notMem (x := a) (by simp [ha])
    rw [twoRhoOn_def, abs_le]
    constructor <;> omega

/-- Each entry of {lean}`twoRhoOn l r` has absolute value at most {lean}`Fintype.card n`. -/
theorem abs_twoRhoOn_le {α : Type*} [LT α] [DecidableLT α] (l : n → α) (r : n → n → Prop)
    [DecidableRel r] (a : n) :
    |twoRhoOn l r a| ≤ Fintype.card n :=
  (abs_twoRhoOn_le_card_sub_one l r a).trans (sub_le_self _ zero_le_one)

/-- For any injective ordering {lean}`o` into a linear order, {lean}`twoRhoOn o (fun _ _ ↦ True) a`
has the same parity as {lean}`Fintype.card n - 1`. -/
theorem even_twoRhoOn_top_add_card_sub_one {α : Type*} [LinearOrder α] {o : n → α}
    (ho : Function.Injective o) (a : n) :
    Even (twoRhoOn o (fun _ _ ↦ True) a + Fintype.card n - 1) := by
  classical
  have hcard : (Finset.univ.filter fun b : n ↦ o b < o a).card +
      (Finset.univ.filter fun b : n ↦ o a < o b).card + 1 = Fintype.card n := by
    simpa [Finset.filter_image, Finset.card_image_of_injective _ ho] using
      Finset.card_filter_lt_add_card_filter_gt_add_one
        (Finset.mem_image_of_mem o (Finset.mem_univ a))
  refine ⟨(Finset.univ.filter fun b : n ↦ o b < o a).card, ?_⟩
  simp only [twoRhoOn_def, true_and]
  omega

/-- Restriction along an injective map $`f : m \to n` whose image contains all indices
{lean}`r`-related to {lean}`f a`: the weight of $`l \circ f` at {lean}`a`, for the relation induced
by {lean}`r`, is that of {lean}`l` at {lean}`f a`. -/
theorem twoRhoOn_comp {α m : Type*} [Fintype m] [LT α] [DecidableLT α] (l : n → α) {f : m → n}
    (hf : Function.Injective f) {r : n → n → Prop} [DecidableRel r] {r' : m → m → Prop}
    [DecidableRel r'] {a : m} (hr' : ∀ b, r' a b ↔ r (f a) (f b))
    (hr : ∀ c, r (f a) c → c ∈ Set.range f) :
    twoRhoOn (l ∘ f) r' a = twoRhoOn l r (f a) := by
  have hcard (q : n → Prop) [DecidablePred q] :
      (Finset.univ.filter fun b ↦ r' a b ∧ q (f b)).card =
        (Finset.univ.filter fun c ↦ r (f a) c ∧ q c).card := by
    refine Finset.card_bij (fun b _ ↦ f b) (by simp [hr']) (fun _ _ _ _ h ↦ hf h) fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨b, rfl⟩ := hr c hc.1
    exact ⟨b, by simpa [hr'] using hc, rfl⟩
  simp only [twoRhoOn_def, Function.comp_apply]
  rw [hcard fun c ↦ l c < l (f a), hcard fun c ↦ l (f a) < l c]

/-- If the indices {lean}`r`-related to {lean}`a` are those satisfying {lean}`p`, then $`2\rho_r(a)`
is the weight of {lean}`a` for the restriction of {lean}`l` to {lean}`{i // p i}` and the universal
relation. For $`r i j \leftrightarrow \varepsilon i = \varepsilon j` this computes $`2\rho_r` on one
class of $`\varepsilon` by the restricted order alone. -/
theorem twoRhoOn_subtype {α : Type*} [LT α] [DecidableLT α] (l : n → α) {r : n → n → Prop}
    [DecidableRel r] {p : n → Prop} [DecidablePred p] (a : {i // p i})
    (hr : ∀ b, r a b ↔ p b) :
    twoRhoOn (fun i : {i // p i} ↦ l i) (fun _ _ ↦ True) a = twoRhoOn l r a :=
  twoRhoOn_comp l Subtype.val_injective (fun b ↦ by simp [hr, b.property])
    fun c hc ↦ ⟨⟨c, (hr c).1 hc⟩, rfl⟩

/-- Splitting {name}`twoRhoOn` for the universal relation into compact
($`\varepsilon a = \varepsilon b`) and noncompact ($`\varepsilon a \ne \varepsilon b`) parts. -/
theorem twoRhoOn_top_eq_add {α β : Type*} [LT α] [DecidableLT α] [DecidableEq β]
    (l : n → α) (ε : n → β) (a : n) :
    twoRhoOn l (fun _ _ ↦ True) a =
      twoRhoOn l (fun a b ↦ ε a = ε b) a + twoRhoOn l (fun a b ↦ ε a ≠ ε b) a := by
  have hcard : ∀ p : n → Prop, [DecidablePred p] →
      (Finset.univ.filter p).card =
        (Finset.univ.filter fun b ↦ ε a = ε b ∧ p b).card +
          (Finset.univ.filter fun b ↦ ε a ≠ ε b ∧ p b).card := fun p _ ↦ by
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter p) (fun b ↦ ε a = ε b)]
    simp only [Finset.filter_filter, and_comm]
  simp only [twoRhoOn_def, true_and]
  have h1 := hcard (fun b ↦ l b < l a)
  have h2 := hcard (fun b ↦ l a < l b)
  omega


/-- For a linearly ordered $`l : n \to \alpha` with {lean}`l b ≤ l a` and relations {lean}`r a`,
{lean}`r b` that agree, {lean}`twoRhoOn l r a - twoRhoOn l r b` is the number of {lean}`r a`-related
indices with {lean}`l`-values in $`[l(b), l(a))` plus the number with {lean}`l`-values in
$`(l(b), l(a)]`.
-/
theorem twoRhoOn_sub_twoRhoOn {α : Type*} [LinearOrder α] (l : n → α) (r : n → n → Prop)
    [DecidableRel r] {a b : n} (hr : ∀ c, r a c ↔ r b c) (hab : l b ≤ l a) :
    twoRhoOn l r a - twoRhoOn l r b =
      ((Finset.univ.filter fun c ↦ r a c ∧ l b ≤ l c ∧ l c < l a).card : ℤ) +
        (Finset.univ.filter fun c ↦ r a c ∧ l b < l c ∧ l c ≤ l a).card := by
  classical
  have hL : (Finset.univ.filter fun c ↦ r a c ∧ l c < l a) =
      (Finset.univ.filter fun c ↦ r b c ∧ l c < l b) ∪
        Finset.univ.filter fun c ↦ r a c ∧ l b ≤ l c ∧ l c < l a := by
    ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ← hr]
    grind
  have hR : (Finset.univ.filter fun c ↦ r b c ∧ l b < l c) =
      (Finset.univ.filter fun c ↦ r a c ∧ l a < l c) ∪
        Finset.univ.filter fun c ↦ r a c ∧ l b < l c ∧ l c ≤ l a := by
    ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ← hr]
    grind
  rw [twoRhoOn_def, twoRhoOn_def, hL, hR,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun c h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; grind),
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun c h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; grind)]
  omega

/-- For a preordered $`l : n \to \alpha` with {lean}`l b < l a`, relations {lean}`r a` and
{lean}`r b` that agree, and {lean}`r a a`, {lean}`r a b`, we have
{lean}`2 ≤ twoRhoOn l r a - twoRhoOn l r b`. -/
theorem two_le_twoRhoOn_sub_twoRhoOn {α : Type*} [Preorder α] [DecidableLT α] (l : n → α)
    (r : n → n → Prop) [DecidableRel r] {a b : n} (hr : ∀ c, r a c ↔ r b c)
    (hra : r a a) (hrb : r a b) (hab : l b < l a) :
    2 ≤ twoRhoOn l r a - twoRhoOn l r b := by
  have h1 : (Finset.univ.filter fun c ↦ r b c ∧ l c < l b).card <
      (Finset.univ.filter fun c ↦ r a c ∧ l c < l a).card := by
    have hlt := Finset.card_filter_apply_lt_lt_card_filter_apply_lt
      (s := Finset.univ.filter (r a)) (f := OrderDual.toDual ∘ l)
      (a := a) (b := b) (by simp [hrb]) (OrderDual.toDual_lt_toDual.mpr hab)
    simpa [Finset.filter_filter, hr] using hlt
  have h2 : (Finset.univ.filter fun c ↦ r a c ∧ l a < l c).card <
      (Finset.univ.filter fun c ↦ r b c ∧ l b < l c).card := by
    have hlt := Finset.card_filter_apply_lt_lt_card_filter_apply_lt
      (s := Finset.univ.filter (r a)) (f := l)
      (a := b) (b := a) (by simp [hra]) hab
    simpa [Finset.filter_filter, hr] using hlt
  rw [twoRhoOn_def, twoRhoOn_def]
  omega

/-- For any pair $`(a, b)`, {lean}`twoRhoOn l r a - twoRhoOn l r b ≤ 2 * (Fintype.card n - 1)`. -/
theorem twoRhoOn_sub_twoRhoOn_le {α : Type*} [LT α] [DecidableLT α] (l : n → α)
    (r : n → n → Prop) [DecidableRel r] (a b : n) :
    twoRhoOn l r a - twoRhoOn l r b ≤ 2 * ((Fintype.card n : ℤ) - 1) := by
  have ha := (abs_le.mp (abs_twoRhoOn_le_card_sub_one l r a)).2
  have hb := (abs_le.mp (abs_twoRhoOn_le_card_sub_one l r b)).1
  omega

/-- Let {lean}`d` be a vector with nonzero entries. The product over all pairs $`(a, b)` of the
ratio of {lean}`d` at the index with the larger value of {lean}`l` to {lean}`d` at the other index
(of $`d(a) / d(b)` when $`l(a) = l(b)`) is $`\left(\prod_a d(a)^{(2\rho)(a)}\right)^2`, where
$`2\rho = \operatorname{twoRhoOn}(l) \top`. -/
theorem prod_prod_ite_div_eq_prod_zpow_twoRhoOn_sq {α G : Type*} [LinearOrder α]
    [CommGroupWithZero G] {l : n → α} {d : n → G} (hd : ∀ a, d a ≠ 0) :
    (∏ a : n, ∏ b : n, if l a < l b then d b / d a else d a / d b) =
      (∏ a : n, d a ^ twoRhoOn l (fun _ _ ↦ True) a) ^ 2 := by
  let r (a b : n) : G := (if l b < l a then d a else 1) / if l a < l b then d a else 1
  -- The ratios `d a / d b` with `l a = l b` multiply to `1`.
  let s (a b : n) : G := (if l a = l b then d a else 1) / if l a = l b then d b else 1
  have h_row (a : n) : d a ^ twoRhoOn l (fun _ _ ↦ True) a = ∏ b : n, r a b := by
    simp [r, twoRhoOn_def, zpow_sub₀ (hd a), Finset.prod_div_distrib, ← Finset.prod_filter]
  have h_pair (a b : n) :
      (if l a < l b then d b / d a else d a / d b) = r a b * r b a * s a b := by
    rcases lt_trichotomy (l a) (l b) with h_lt | h_eq | h_gt
    · simp [r, s, h_lt, h_lt.not_gt, h_lt.ne, div_eq_inv_mul]
    · simp [r, s, h_eq]
    · simp [r, s, h_gt, h_gt.not_gt, h_gt.ne', div_eq_mul_inv]
  have h_s : ∏ a : n, ∏ b : n, s a b = 1 := by
    have h_comm : (∏ a : n, ∏ b : n, if l a = l b then d b else 1) =
        ∏ a : n, ∏ b : n, if l a = l b then d a else 1 := by
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ by
        simp only [@eq_comm _ (l b) (l a)]
    simp only [s, Finset.prod_div_distrib]
    rw [h_comm]
    exact div_self (Finset.prod_ne_zero_iff.2 fun a _ ↦ Finset.prod_ne_zero_iff.2 fun b _ ↦ by
      split_ifs <;> simp [hd])
  calc _ = (∏ a : n, ∏ b : n, r a b) * (∏ a : n, ∏ b : n, r b a) * ∏ a : n, ∏ b : n, s a b := by
        simp only [h_pair, Finset.prod_mul_distrib]
    _ = (∏ a : n, ∏ b : n, r a b) ^ 2 := by
        rw [h_s, mul_one, sq, Finset.prod_comm (f := fun a b : n ↦ r b a)]
    _ = _ := by simp only [h_row]

end TauCeti
