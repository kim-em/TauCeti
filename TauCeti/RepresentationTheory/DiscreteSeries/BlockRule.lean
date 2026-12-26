/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Data.Finset.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# Block rule combinatorics for discrete series theta lifts

For unitary dual pairs $`(U(p, q), U(r, s))` of ranks $`n = p + q` and $`n' = r + s`, the doubled
Harish-Chandra parameters $`l = 2\lambda` and $`l' = 2\lambda'` are shifted by the rank and
character shifts {forward (full := TauCeti.DiscreteSeries.shiftedEntry)}`shiftedEntry`
($`l' r - 2\gamma + n` and $`l c - 2\gamma' + n'`). After these shifts, the larger shifted parameter
is obtained by inserting the doubled symmetric block $`[|n' - n|]` into the smaller shifted
parameter, together with a sign rule determined by the sign of each common shifted value. This file
formalizes this combinatorial block-insertion criterion, its equivalence with signed matching, its
symmetries, and its recentered and floor/ceiling character-weight forms.

## Main definitions and results

* {forward}`TauCeti.DiscreteSeries.doubledBlock`, {forward}`TauCeti.DiscreteSeries.centeredBlock`,
  {forward}`TauCeti.DiscreteSeries.shiftedEntry`: doubled symmetric/centered blocks and shifted
  parameter entries; {forward}`TauCeti.DiscreteSeries.shiftedEntry_sub_shiftedEntry`: shifting
  preserves differences.
* {forward}`TauCeti.DiscreteSeries.mem_centeredBlock_iff_exists_lt`: the entries of
  {forward_lean (ns := TauCeti.DiscreteSeries.IsBlockRule)}`centeredBlock e d` are
  $`2 e + d - 1 - 2 b` for the positions $`b < d`.
* {forward}`TauCeti.DiscreteSeries.right_matched_or_central_and_left_matched_of_image_eq_union` and
  {forward}`TauCeti.DiscreteSeries.image_eq_union_and_signs_of_right_matched_or_central`: finite-set
  criteria relating block insertion and signed matching with central entries.
* {forward}`TauCeti.DiscreteSeries.HasGap`, {forward}`TauCeti.DiscreteSeries.IsValidParams`,
  {forward}`TauCeti.DiscreteSeries.IsBlockRule`, {forward}`TauCeti.DiscreteSeries.IsMatching`, and
  {forward}`TauCeti.DiscreteSeries.isBlockRule_iff_isMatching`: one- and two-parameter gap validity,
  block-insertion and signed-matching predicates, and their equivalence on arbitrary finite index
  types.
* {forward}`TauCeti.DiscreteSeries.HasGap.neg`, {forward}`TauCeti.DiscreteSeries.HasGap.neg_signs`,
  {forward}`TauCeti.DiscreteSeries.HasGap.shift`, {forward}`TauCeti.DiscreteSeries.HasGap.mono`,
  {forward}`TauCeti.DiscreteSeries.IsBlockRule.symm`,
  {forward}`TauCeti.DiscreteSeries.IsBlockRule.neg`,
  {forward}`TauCeti.DiscreteSeries.IsBlockRule.neg_signs`,
  {forward}`TauCeti.DiscreteSeries.IsBlockRule.shift`,
  {forward}`TauCeti.DiscreteSeries.IsBlockRule.shiftedEntry_ne_zero`,
  {forward}`TauCeti.DiscreteSeries.isBlockRule_iff_of_offsets`,
  {forward}`TauCeti.DiscreteSeries.isBlockRule_iff_of_floor`, and
  {forward}`TauCeti.DiscreteSeries.isBlockRule_iff_of_ceil`: symmetries, monotonicity in the gap,
  nonvanishing, and recentered and floor/ceiling characterizations.
* {forward}`TauCeti.DiscreteSeries.IsMatchedPair`: the pairs of entries that a signed matching
  matches; {tactic}`.symm`, {forward}`TauCeti.DiscreteSeries.IsMatchedPair.abs_lt`,
  {forward}`TauCeti.DiscreteSeries.IsMatchedPair.mul_eq_iff_pos`, and
  {forward}`TauCeti.DiscreteSeries.IsMatching.left_eq_of_isMatchedPair`,
  {forward}`TauCeti.DiscreteSeries.IsMatching.right_eq_of_isMatchedPair`: matched partners are
  unique.
* {forward}`TauCeti.DiscreteSeries.IsMatching.lt_or_exists_isMatchedPair`: the matched pairs next to
  a given pair of entries.
* {forward}`TauCeti.DiscreteSeries.IsMatching.sum_le_sum`: comparison of a sum over the first space
  with a sum over the second along a matching.

## References

* J.-S. Li, _Theta lifting for unitary representations with nonzero cohomology_,
  Duke Math. J. 61 (1990), 913–937.
* A. Paul, _First occurrence for the dual pairs $`(U(p,q), U(r,s))`_,
  Canad. J. Math. 51 (1999), 636–657.
* The shorter formal proof, [grh/src/Lib/DiscreteSeries/Theta/BlockRule.lean][BlockRule]: the
  source's block-rule predicate New.IsBlockRule, its characterization by matchings, the source's
  symmetry lemma New.IsBlockRule.symm, its negation lemma, its shift lemma, the source's
  characterization of the block rule by offsets, and the source's characterization of the block rule
  by characters, at
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207`.
* The matched pairs are adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  [grh/src/Lib/DiscreteSeries/Theta/FockDualPair.lean][FockDualPair], declarations the source's
  matched-pair predicate New.FockDualPair.IsMatchedPair and its swap lemma
  New.FockDualPair.IsMatchedPair.swap, and file
  [grh/src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean][FockJointHarmonics], declarations the
  source's lemma that a matching determines the column of a matched pair and the source's lemma that
  a matching determines the row of a matched pair.
* {forward}`TauCeti.DiscreteSeries.IsMatching.lt_or_exists_isMatchedPair` is adapted from grh-lean
  (same commit, license and copyright), file
  [grh/src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean][FockJointHarmonics], declaration
  the source's lemma of the same name for its matching predicate New.IsMatch.
* {forward}`TauCeti.DiscreteSeries.IsMatching.sum_le_sum` is adapted from grh-lean (same commit,
  license and copyright), file
  [grh/src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean][FockJointHarmonics], declaration
  the source's comparison of the sum over columns with the sum over rows. It and
  {forward}`TauCeti.DiscreteSeries.shiftedEntry_sub_shiftedEntry` are also adapted from the closed
  Tau Ceti pull request [#56122](https://github.com/TauCetiProject/TauCeti/pull/56122) by
  tauceti-ai-for-science.

[BlockRule]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Theta/BlockRule.lean
[FockDualPair]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Theta/FockDualPair.lean
[FockJointHarmonics]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean
-/

public section

namespace TauCeti.DiscreteSeries

section

open Fintype Finset

/-- The symmetric block $`[d] = ((d - 1)/2, (d - 3)/2, \ldots, (1 - d)/2)` with its entries doubled.
-/
def doubledBlock (d : ℕ) : Finset ℤ := (range d).image fun b : ℕ ↦ (d : ℤ) - 1 - 2 * b

/-- Definitional unfolding of {name}`TauCeti.DiscreteSeries.doubledBlock`. -/
theorem doubledBlock_def (d : ℕ) :
    doubledBlock d = (range d).image fun b : ℕ ↦ (d : ℤ) - 1 - 2 * b := by rfl

/-- The block $`e + [d]` of length {lean}`d` and center {lean}`e`, with its entries doubled. -/
def centeredBlock (e : ℤ) (d : ℕ) : Finset ℤ := (doubledBlock d).image fun x : ℤ ↦ 2 * e + x

/-- Definitional unfolding of {name}`TauCeti.DiscreteSeries.centeredBlock`. -/
theorem centeredBlock_def (e : ℤ) (d : ℕ) :
    centeredBlock e d = (doubledBlock d).image fun x : ℤ ↦ 2 * e + x := by rfl

/-- The entries of the doubled parameter $`l = 2\lambda`, shifted by $`-2\gamma + m`. -/
def shiftedEntry {ι : Type*} (γ : ℤ) (m : ℕ) (l : ι → ℤ) (i : ι) : ℤ := l i - 2 * γ + m

/-- Definitional unfolding of {name}`TauCeti.DiscreteSeries.shiftedEntry`. -/
theorem shiftedEntry_def {ι : Type*} (γ : ℤ) (m : ℕ) (l : ι → ℤ) (i : ι) :
    shiftedEntry γ m l i = l i - 2 * γ + m := by rfl

/-- The empty doubled block is {lean}`(∅ : Finset ℤ)`. -/
@[simp] theorem doubledBlock_zero : doubledBlock 0 = ∅ := by simp [doubledBlock_def]

/-- An integer lies in {lean}`doubledBlock d` iff $`|x| < d` and $`x + d - 1` is even. -/
@[simp, grind =] theorem mem_doubledBlock {d : ℕ} {x : ℤ} :
    x ∈ doubledBlock d ↔ |x| < d ∧ Even (x + d - 1) := by
  simp only [doubledBlock_def, Finset.mem_image, Finset.mem_range, abs_lt, Int.even_iff]
  refine ⟨fun ⟨_, _, _⟩ ↦ by omega, fun _ ↦ ⟨(((d : ℤ) - 1 - x) / 2).toNat, by omega, by omega⟩⟩

/-- {lean}`doubledBlock d` has cardinality {lean}`d`. -/
@[simp] theorem card_doubledBlock (d : ℕ) : (doubledBlock d).card = d := by
  rw [doubledBlock_def, card_image_of_injective _ fun a b hab ↦ by simpa using hab, card_range]

/-- Negation preserves {lean}`doubledBlock d`. -/
@[simp] theorem image_neg_doubledBlock (d : ℕ) :
    (doubledBlock d).image Neg.neg = doubledBlock d := by
  ext y; simp only [Finset.mem_image, mem_doubledBlock]
  refine ⟨fun ⟨x, ⟨h1, k, hk⟩, hy⟩ ↦ ⟨by rw [← hy, abs_neg]; exact h1, d - 1 - k, by omega⟩,
    fun ⟨h1, k, hk⟩ ↦ ⟨-y, ⟨by simpa using h1, d - 1 - k, by omega⟩, neg_neg y⟩⟩

/-- The empty centered block is {lean}`(∅ : Finset ℤ)`. -/
@[simp] theorem centeredBlock_zero (e : ℤ) : centeredBlock e 0 = ∅ := by
  simp [centeredBlock_def]

/-- An integer {lean}`x` lies in {lean}`centeredBlock e d` iff {lean}`x - 2 * e ∈ doubledBlock d`.
-/
@[simp, grind =] theorem mem_centeredBlock {e : ℤ} {d : ℕ} {x : ℤ} :
    x ∈ centeredBlock e d ↔ x - 2 * e ∈ doubledBlock d := by
  simp only [centeredBlock_def, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ by rwa [← hxy, add_sub_cancel_left],
    fun hx ↦ ⟨x - 2 * e, hx, add_sub_cancel _ _⟩⟩

/-- The entries of a centred block, indexed by its positions: {lean}`y` lies in
{lean}`centeredBlock e d` exactly when $`y = 2 e + d - 1 - 2 b` for a position $`b < d`. -/
theorem mem_centeredBlock_iff_exists_lt {e : ℤ} {d : ℕ} {y : ℤ} :
    y ∈ centeredBlock e d ↔ ∃ b < d, y = 2 * e + d - 1 - 2 * (b : ℤ) := by
  simp only [centeredBlock_def, doubledBlock_def, Finset.image_image, Finset.mem_image,
    Finset.mem_range, Function.comp_apply]
  exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hb, by omega⟩, fun ⟨b, hb, h⟩ ↦ ⟨b, hb, by omega⟩⟩

/-- {lean}`centeredBlock e d` has cardinality {lean}`d`. -/
@[simp] theorem card_centeredBlock (e : ℤ) (d : ℕ) : (centeredBlock e d).card = d := by
  rw [centeredBlock_def, card_image_of_injective _ (add_right_injective (2 * e)),
    card_doubledBlock]

/-- Negating {lean}`centeredBlock e d` gives {lean}`centeredBlock (-e) d`. -/
@[simp] theorem image_neg_centeredBlock (e : ℤ) (d : ℕ) :
    (centeredBlock e d).image Neg.neg = centeredBlock (-e) d := by
  rw [centeredBlock_def, Finset.image_comm (f' := Neg.neg) (g' := fun x ↦ 2 * (-e) + x)
    (fun x ↦ by omega), image_neg_doubledBlock, centeredBlock_def]

/-- Negating {lean}`l` and replacing {lean}`γ` by $`m - \gamma` negates {name}`shiftedEntry`. -/
@[simp] theorem shiftedEntry_neg {ι : Type*} (γ : ℤ) (m : ℕ) (l : ι → ℤ) :
    shiftedEntry ((m : ℤ) - γ) m (-l) = Neg.neg ∘ shiftedEntry γ m l :=
  funext fun i ↦ by simp only [shiftedEntry_def, Pi.neg_apply, Function.comp_apply]; omega

/-- Shifting {lean}`γ` by {lean}`v` and {lean}`l` by $`2 \cdot v` leaves {name}`shiftedEntry`
unchanged. -/
@[simp] theorem shiftedEntry_add {ι : Type*} (γ v : ℤ) (m : ℕ) (l : ι → ℤ) :
    shiftedEntry (γ + v) m (fun i ↦ l i + 2 * v) = shiftedEntry γ m l :=
  funext fun i ↦ by simp only [shiftedEntry_def]; omega

/-- Shifting preserves differences of entries. -/
@[simp]
theorem shiftedEntry_sub_shiftedEntry {ι : Type*} (γ : ℤ) (m : ℕ) (l : ι → ℤ) (i j : ι) :
    shiftedEntry γ m l i - shiftedEntry γ m l j = l i - l j := by
  simp only [shiftedEntry_def]; omega

/-- Shifting preserves injectivity. -/
theorem shiftedEntry_injective {ι : Type*} {γ : ℤ} {m : ℕ} {l : ι → ℤ} (hl : l.Injective) :
    (shiftedEntry γ m l).Injective := fun _ _ hxy ↦ hl (by simpa [shiftedEntry_def] using hxy)

/-- The even character shift preserves the parity of {lean}`l i + m + k` at each index. -/
@[simp] theorem even_shiftedEntry_add {ι : Type*} {γ : ℤ} {m : ℕ} {l : ι → ℤ} (i : ι) (k : ℤ) :
    Even (shiftedEntry γ m l i + k) ↔ Even (l i + (m : ℤ) + k) := by
  simp only [shiftedEntry_def, Int.even_iff]
  omega

/-- Finite-set criterion from block insertion to signed matching under the cardinality lower bound
{lean}`card C + d ≤ card R`, injectivity of {lean}`b`, and parity
{lean}`∀ r : R, Even (b r + d - 1)` on the larger side {lean}`R`. Every larger-side entry is either
matched to a smaller-side entry or central ($`|b(r)| < d`), while every smaller-side entry $`a(c)`
is matched to some $`b(r)`. -/
theorem right_matched_or_central_and_left_matched_of_image_eq_union {C R : Type*} [Fintype C]
    [Fintype R] {s : C → ℤˣ} {t : R → ℤˣ} {a : C → ℤ} {b : R → ℤ} {d : ℕ}
    (hcard : card C + d ≤ card R) (hb : b.Injective) (hparity : ∀ r : R, Even (b r + d - 1))
    (hentries : univ.image b = univ.image a ∪ doubledBlock d)
    (hpos : ∀ (c : C) (r : R), a c = b r → 0 < a c → s c = t r)
    (hneg : ∀ (c : C) (r : R), a c = b r → a c < 0 → s c = -t r) :
    (∀ r : R, (∃ c : C, b r = a c ∧ (d : ℤ) < (t r * s c : ℤˣ) * b r) ∨ |b r| < d) ∧
      ∀ c : C, ∃ r : R, b r = a c ∧ (d : ℤ) < (t r * s c : ℤˣ) * b r := by
  have hdisjoint : Disjoint (univ.image a) (doubledBlock d) :=
    (Finset.disjoint_and_injOn_of_add_le_card_image_union <| by
      rw [← hentries, card_image_of_injective _ hb, card_univ, card_univ, card_doubledBlock]
      exact hcard).1
  have hmatched (c : C) (r : R) (heq : a c = b r) :
      b r = a c ∧ (d : ℤ) < (t r * s c : ℤˣ) * b r := by
    have hnot : b r ∉ doubledBlock d :=
      heq ▸ Finset.disjoint_left.1 hdisjoint (Finset.mem_image_of_mem a (mem_univ c))
    have houtside : (d : ℤ) < |b r| := by grind [hparity r, lt_abs, abs_lt]
    refine ⟨heq.symm, Int.lt_units_mul_iff.2 ⟨houtside, ?_, ?_⟩⟩
    · intro h
      simp [hpos c r heq (h.trans_eq heq.symm)]
    · intro h
      simp [hneg c r heq (heq.trans_lt h)]
  refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
  · have hr := hentries.subset (Finset.mem_image_of_mem b (mem_univ r))
    simp only [mem_union, Finset.mem_image, mem_univ, true_and, mem_doubledBlock] at hr
    exact hr.imp (fun ⟨c, hc⟩ ↦ ⟨c, hmatched c r hc⟩) And.left
  · obtain ⟨r, -, hr⟩ := Finset.mem_image.1
      (hentries.superset (Finset.mem_union_left _ (Finset.mem_image_of_mem a (mem_univ c))))
    exact ⟨r, hmatched c r hr.symm⟩

/-- Finite-set criterion from signed matching to block insertion under the cardinality lower bound
{lean}`card C + d ≤ card R`, injectivity of {lean}`b`, and parity
{lean}`∀ r : R, Even (b r + d - 1)` for central larger-side entries ($`|b(r)| < d`). Requiring only
that each larger-side entry $`b(r)` be matched or central recovers
{lean}`univ.image b = univ.image a ∪ doubledBlock d` and both sign rules. -/
theorem image_eq_union_and_signs_of_right_matched_or_central {C R : Type*} [Fintype C] [Fintype R]
    {s : C → ℤˣ} {t : R → ℤˣ} {a : C → ℤ} {b : R → ℤ} {d : ℕ} (hcard : card C + d ≤ card R)
    (hb : b.Injective) (hparity : ∀ r : R, |b r| < d → Even (b r + d - 1))
    (hrows : ∀ r : R, (∃ c : C, b r = a c ∧ (d : ℤ) < (t r * s c : ℤˣ) * b r) ∨ |b r| < d) :
    univ.image b = univ.image a ∪ doubledBlock d ∧
      (∀ (c : C) (r : R), a c = b r → 0 < a c → s c = t r) ∧
      ∀ (c : C) (r : R), a c = b r → a c < 0 → s c = -t r := by
  have hsub : univ.image b ⊆ univ.image a ∪ doubledBlock d :=
    Finset.image_subset_iff.2 fun r _ ↦ by
      rcases hrows r with ⟨c, hc, _⟩ | hlt
      · exact mem_union_left _ (hc ▸ mem_image_of_mem a (mem_univ c))
      · exact mem_union_right _ (mem_doubledBlock.2 ⟨hlt, hparity r hlt⟩)
  have hcount : (univ.image a ∪ doubledBlock d).card ≤ (univ.image b).card :=
    (card_union_le _ _).trans <| by
      rw [card_image_of_injective _ hb, card_univ, card_doubledBlock]
      exact (Nat.add_le_add_right (card_image_le.trans_eq card_univ) d).trans hcard
  have hentries : univ.image b = univ.image a ∪ doubledBlock d :=
    Finset.eq_of_subset_of_card_le hsub hcount
  obtain ⟨hdisj, ha_on⟩ := Finset.disjoint_and_injOn_of_add_le_card_image_union <| by
    rw [← hentries, card_image_of_injective _ hb, card_univ, card_univ, card_doubledBlock]
    exact hcard
  have hsign (c : C) (r : R) (heq : a c = b r) :
      (0 < b r → s c = t r) ∧ (b r < 0 → s c = -t r) := by
    have hnot : ¬ |b r| < d := fun hlt ↦
      Finset.disjoint_left.1 hdisj (heq ▸ Finset.mem_image_of_mem a (mem_univ c))
        (mem_doubledBlock.2 ⟨hlt, hparity r hlt⟩)
    obtain ⟨c', hc', hlt⟩ := (hrows r).resolve_right hnot
    obtain rfl : c' = c := ha_on (mem_univ c') (mem_univ c) (hc'.symm.trans heq.symm)
    simpa only [← eq_inv_mul_iff_mul_eq, Int.units_inv_eq_self, mul_one, mul_neg_one]
      using (Int.lt_units_mul_iff.1 hlt).2
  exact ⟨hentries, fun c r heq h ↦ (hsign c r heq).1 (h.trans_eq heq),
    fun c r heq h ↦ (hsign c r heq).2 (heq.symm.trans_lt h)⟩

/-- A signed integer parameter $`(s, l)` has gap {lean}`gap` if its entries are distinct, each entry
$`l(i)` has the parity of {lean}`card ι - 1`, and entries $`l(i)`, $`l(j)` carrying different signs
$`s i \ne s j` are at least {lean}`2 * gap` apart. -/
structure HasGap {ι : Type*} [Fintype ι] (gap : ℕ) (s : ι → ℤˣ) (l : ι → ℤ) : Prop where
  /-- The entries of {lean}`l` are distinct. -/
  injective : l.Injective
  /-- Each entry {lean}`l i` has the parity of {lean}`card ι - 1`. -/
  parity : ∀ i : ι, Even (l i + card ι - 1)
  /-- Entries {lean}`l i`, {lean}`l j` carrying different signs {lean}`s i ≠ s j` are at least
  {lean}`2 * gap` apart. -/
  gap_le : ∀ i j : ι, s i ≠ s j → 2 * (gap : ℤ) ≤ |l i - l j|

/-- Negating {lean}`l` preserves {name}`HasGap`. -/
theorem HasGap.neg {ι : Type*} [Fintype ι] {gap : ℕ} {s : ι → ℤˣ} {l : ι → ℤ}
    (h : HasGap gap s l) : HasGap gap s (-l) :=
  ⟨fun _ _ hij ↦ h.injective (neg_inj.mp hij),
    fun i ↦ by
      obtain ⟨k, hk⟩ := h.parity i
      exact ⟨card ι - 1 - k, by simp only [Pi.neg_apply]; omega⟩,
    fun i j hne ↦ by simpa [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm] using h.gap_le i j hne⟩

/-- Negating the attached signs {lean}`s` preserves {name}`HasGap`. -/
theorem HasGap.neg_signs {ι : Type*} [Fintype ι] {gap : ℕ} {s : ι → ℤˣ} {l : ι → ℤ}
    (h : HasGap gap s l) : HasGap gap (-s) l :=
  ⟨h.injective, h.parity, fun i j hne ↦ h.gap_le i j (fun heq ↦ hne (by simp [heq]))⟩

/-- Shifting every entry of {lean}`l` by $`2 \cdot u` preserves {name}`HasGap`. -/
theorem HasGap.shift {ι : Type*} [Fintype ι] {gap : ℕ} {s : ι → ℤˣ} {l : ι → ℤ}
    (h : HasGap gap s l) (u : ℤ) : HasGap gap s (fun i ↦ l i + 2 * u) :=
  ⟨fun _ _ hij ↦ h.injective (by simpa using hij),
    fun i ↦ by obtain ⟨k, hk⟩ := h.parity i; exact ⟨k + u, by omega⟩,
    fun i j hne ↦ by simpa [add_sub_add_right_eq_sub] using h.gap_le i j hne⟩

/-- A parameter with gap {lean}`gap` has every smaller gap {lean}`gap'`. -/
theorem HasGap.mono {ι : Type*} [Fintype ι] {gap gap' : ℕ} {s : ι → ℤˣ} {l : ι → ℤ}
    (h : HasGap gap s l) (hle : gap' ≤ gap) : HasGap gap' s l :=
  ⟨h.injective, h.parity, fun i j hne ↦ le_trans (by omega) (h.gap_le i j hne)⟩

/-- Two-sided parameter validity with separation {lean}`gap` between entries carrying different
signs {lean}`s`/{lean}`t`: both $`(s, l)` and $`(t, l')` satisfy {name}`HasGap`. -/
structure IsValidParams {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (gap : ℕ) (s : ι₁ → ℤˣ) (t : ι₂ → ℤˣ) (l : ι₁ → ℤ) (l' : ι₂ → ℤ) : Prop where
  /-- The left parameter $`(s, l)` satisfies {name}`HasGap`. -/
  left : HasGap gap s l
  /-- The right parameter $`(t, l')` satisfies {name}`HasGap`. -/
  right : HasGap gap t l'

/-- The block rule with separation {lean}`gap` between entries carrying different signs
{lean}`s`/{lean}`t`, relating two signed integer parameters $`l : \iota_1 \to \mathbb{Z}` and
$`l' : \iota_2 \to \mathbb{Z}` with character shifts $`\gamma, \gamma' : \mathbb{Z}`. Taking
{lean}`gap = 500 * (card ι₁ + card ι₂) ^ 3` recovers the separated block rule for unitary dual
pairs. -/
structure IsBlockRule {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (gap : ℕ) (s : ι₁ → ℤˣ) (t : ι₂ → ℤˣ) (γ γ' : ℤ) (l : ι₁ → ℤ) (l' : ι₂ → ℤ) : Prop
    extends IsValidParams gap s t l l' where
  /-- When {lean}`card ι₁ ≤ card ι₂`, the shifted entries of {lean}`l'` equal those of {lean}`l`
  plus the block. -/
  entries_of_le : card ι₁ ≤ card ι₂ →
    univ.image (shiftedEntry γ (card ι₁) l') =
      univ.image (shiftedEntry γ' (card ι₂) l) ∪ doubledBlock (card ι₂ - card ι₁)
  /-- When {lean}`card ι₂ ≤ card ι₁`, the shifted entries of {lean}`l` equal those of {lean}`l'`
  plus the block. -/
  entries_of_ge : card ι₂ ≤ card ι₁ →
    univ.image (shiftedEntry γ' (card ι₂) l) =
      univ.image (shiftedEntry γ (card ι₁) l') ∪ doubledBlock (card ι₁ - card ι₂)
  /-- A positive common shifted entry carries the same sign on both spaces. -/
  sign_of_pos : ∀ (c : ι₁) (r : ι₂),
    shiftedEntry γ' (card ι₂) l c = shiftedEntry γ (card ι₁) l' r →
    0 < shiftedEntry γ' (card ι₂) l c → s c = t r
  /-- A negative common shifted entry carries opposite signs on the two spaces. -/
  sign_of_neg : ∀ (c : ι₁) (r : ι₂),
    shiftedEntry γ' (card ι₂) l c = shiftedEntry γ (card ι₁) l' r →
    shiftedEntry γ' (card ι₂) l c < 0 → s c = -t r

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {gap : ℕ}
  {s : ι₁ → ℤˣ} {t : ι₂ → ℤˣ} {γ γ' : ℤ} {l : ι₁ → ℤ} {l' : ι₂ → ℤ}

/-- The entry {lean}`c` of {lean}`l` is *matched* with the entry {lean}`r` of {lean}`l'` when their
shifted entries agree and, multiplied by the product {lean}`t r * s c` of their signs, exceed
$`|\operatorname{card} \iota_2 - \operatorname{card} \iota_1|`. These are the pairs of a signed
matching {forward}`TauCeti.DiscreteSeries.IsMatching`. -/
def IsMatchedPair (s : ι₁ → ℤˣ) (t : ι₂ → ℤˣ) (γ γ' : ℤ) (l : ι₁ → ℤ) (l' : ι₂ → ℤ) (c : ι₁)
    (r : ι₂) : Prop :=
  shiftedEntry γ (card ι₁) l' r = shiftedEntry γ' (card ι₂) l c ∧
    |(card ι₂ : ℤ) - card ι₁| < (t r * s c : ℤˣ) * shiftedEntry γ (card ι₁) l' r

/-- {name}`TauCeti.DiscreteSeries.IsMatchedPair` unfolded. -/
theorem isMatchedPair_iff {c : ι₁} {r : ι₂} :
    IsMatchedPair s t γ γ' l l' c r ↔
      shiftedEntry γ (card ι₁) l' r = shiftedEntry γ' (card ι₂) l c ∧
        |(card ι₂ : ℤ) - card ι₁| < (t r * s c : ℤˣ) * shiftedEntry γ (card ι₁) l' r :=
  Iff.rfl

/-- Matched pairs are symmetric in the two spaces. -/
theorem IsMatchedPair.symm {c : ι₁} {r : ι₂} (h : IsMatchedPair s t γ γ' l l' c r) :
    IsMatchedPair t s γ' γ l' l r c :=
  ⟨h.1.symm, by rw [abs_sub_comm, mul_comm (s c), ← h.1]; exact h.2⟩

/-- The signed matching formulation of the block rule with separation {lean}`gap` between entries
carrying different signs {lean}`s`/{lean}`t`. -/
structure IsMatching {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (gap : ℕ) (s : ι₁ → ℤˣ) (t : ι₂ → ℤˣ) (γ γ' : ℤ) (l : ι₁ → ℤ) (l' : ι₂ → ℤ) : Prop
    extends IsValidParams gap s t l l' where
  /-- Each shifted entry of {lean}`l'` is matched or central. -/
  right_matched_or_central : ∀ r : ι₂,
    (∃ c : ι₁, IsMatchedPair s t γ γ' l l' c r) ∨
    |shiftedEntry γ (card ι₁) l' r| < (card ι₂ : ℤ) - card ι₁
  /-- Each shifted entry of {lean}`l` is matched or central. -/
  left_matched_or_central : ∀ c : ι₁,
    (∃ r : ι₂, IsMatchedPair s t γ γ' l l' c r) ∨
    |shiftedEntry γ' (card ι₂) l c| < (card ι₁ : ℤ) - card ι₂

/-- Parameter validity is symmetric in the two spaces. -/
theorem IsValidParams.symm (h : IsValidParams gap s t l l') : IsValidParams gap t s l' l :=
  ⟨h.right, h.left⟩

/-- The block rule is symmetric in the two spaces. -/
theorem IsBlockRule.symm (h : IsBlockRule gap s t γ γ' l l') : IsBlockRule gap t s γ' γ l' l :=
  ⟨h.toIsValidParams.symm, h.entries_of_ge, h.entries_of_le,
    fun r c heq hr ↦ (h.sign_of_pos c r heq.symm (hr.trans_eq heq)).symm,
    fun r c heq hr ↦ by rw [h.sign_of_neg c r heq.symm (heq.symm.trans_lt hr), neg_neg]⟩

/-- Signed matching is symmetric in the two spaces. -/
theorem IsMatching.symm (h : IsMatching gap s t γ γ' l l') : IsMatching gap t s γ' γ l' l :=
  ⟨h.toIsValidParams.symm,
    fun c ↦ (h.left_matched_or_central c).imp_left fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩,
    fun r ↦ (h.right_matched_or_central r).imp_left fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- When {lean}`card ι₁ ≤ card ι₂`, every index $`c : \iota_1` in a matching is paired with some
$`r : \iota_2`. -/
theorem IsMatching.exists_right_of_le (h : IsMatching gap s t γ γ' l l') (hle : card ι₁ ≤ card ι₂)
    (c : ι₁) : ∃ r : ι₂, IsMatchedPair s t γ γ' l l' c r :=
  (h.left_matched_or_central c).resolve_right ((by omega : (card ι₁ : ℤ) - card ι₂ ≤ 0).trans
    (abs_nonneg _)).not_gt

private theorem isBlockRule_iff_isMatching_of_le (hle : card ι₁ ≤ card ι₂) :
    IsBlockRule gap s t γ γ' l l' ↔ IsMatching gap s t γ γ' l l' := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hdiff : (card ι₂ : ℤ) - card ι₁ = d := by omega
  have hpar (h : IsValidParams gap s t l l') (r : ι₂) :
      Even (shiftedEntry γ (card ι₁) l' r + d - 1) := by
    rw [add_sub_assoc, even_shiftedEntry_add]
    simpa only [hd, Nat.cast_add, add_sub_assoc, add_assoc] using h.right.parity r
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hrows, hcols⟩ := right_matched_or_central_and_left_matched_of_image_eq_union hd.ge
      (shiftedEntry_injective h.right.injective) (hpar h.toIsValidParams)
      (by simpa [hd] using h.entries_of_le hle) h.sign_of_pos h.sign_of_neg
    exact ⟨h.toIsValidParams, fun r ↦ by simpa [hdiff, isMatchedPair_iff] using hrows r,
      fun c ↦ Or.inl (by simpa [hdiff, isMatchedPair_iff] using hcols c)⟩
  · obtain ⟨hentries, hpos, hneg⟩ := image_eq_union_and_signs_of_right_matched_or_central hd.ge
      (shiftedEntry_injective h.right.injective) (fun r _ ↦ hpar h.toIsValidParams r)
      (fun r ↦ by simpa [hdiff, isMatchedPair_iff] using h.right_matched_or_central r)
    exact ⟨h.toIsValidParams, fun _ ↦ by simpa [hd] using hentries, fun hge ↦ by
      have hzero : d = 0 := by omega
      simpa [hzero, Nat.sub_eq_zero_of_le hle] using hentries.symm, hpos, hneg⟩

/-- The block rule holds if and only if the signed matching condition holds. -/
theorem isBlockRule_iff_isMatching :
    IsBlockRule gap s t γ γ' l l' ↔ IsMatching gap s t γ γ' l l' := by
  rcases le_total (card ι₁) (card ι₂) with hle | hge
  · exact isBlockRule_iff_isMatching_of_le hle
  · exact ⟨fun h ↦ ((isBlockRule_iff_isMatching_of_le hge).1 h.symm).symm,
      fun h ↦ ((isBlockRule_iff_isMatching_of_le hge).2 h.symm).symm⟩

/-- Negating both parameters while replacing $`\gamma, \gamma'` by
$`\operatorname{card} \iota_1 - \gamma, \operatorname{card} \iota_2 - \gamma'` and negating the
signs {lean}`s` preserves the block rule. -/
theorem IsBlockRule.neg (h : IsBlockRule gap s t γ γ' l l') :
    IsBlockRule gap (-s) t (card ι₁ - γ) (card ι₂ - γ') (-l) (-l') := by
  refine ⟨⟨h.left.neg.neg_signs, h.right.neg⟩, ?_, ?_, ?_, ?_⟩
  all_goals simp only [shiftedEntry_neg]
  · exact fun hle ↦ by rw [← image_image, ← image_image, h.entries_of_le hle, image_union,
      image_neg_doubledBlock]
  · exact fun hge ↦ by rw [← image_image, ← image_image, h.entries_of_ge hge, image_union,
      image_neg_doubledBlock]
  · exact fun c r heq hc ↦ by simp [h.sign_of_neg c r (by simpa using heq) (by simpa using hc)]
  · exact fun c r heq hc ↦ by simp [h.sign_of_pos c r (by simpa using heq) (by simpa using hc)]

/-- Reversing all signs on both spaces preserves the block rule. -/
theorem IsBlockRule.neg_signs (h : IsBlockRule gap s t γ γ' l l') :
    IsBlockRule gap (-s) (-t) γ γ' l l' :=
  by simpa only [sub_sub_cancel, neg_neg] using h.neg.symm.neg.symm

/-- Shifting $`\gamma, \gamma'` by $`u, u'` and $`l, l'` by $`2u', 2u` preserves the block rule. -/
theorem IsBlockRule.shift (h : IsBlockRule gap s t γ γ' l l') (u u' : ℤ) :
    IsBlockRule gap s t (γ + u) (γ' + u') (fun c ↦ l c + 2 * u') (fun r ↦ l' r + 2 * u) := by
  refine ⟨⟨h.left.shift u', h.right.shift u⟩, ?_, ?_, ?_, ?_⟩
  all_goals simp only [shiftedEntry_add]
  exacts [h.entries_of_le, h.entries_of_ge, h.sign_of_pos, h.sign_of_neg]

/-- When {lean}`card ι₁ ≤ card ι₂` and the block rule holds, no shifted entry of {lean}`l` is zero.
-/
theorem IsBlockRule.shiftedEntry_ne_zero (h : IsBlockRule gap s t γ γ' l l')
    (hle : card ι₁ ≤ card ι₂) (c : ι₁) : shiftedEntry γ' (card ι₂) l c ≠ 0 := fun hzero ↦ by
  obtain ⟨r, hr⟩ := (isBlockRule_iff_isMatching.1 h).exists_right_of_le hle c
  obtain ⟨hr, hlt⟩ := isMatchedPair_iff.mp hr
  rw [hr, hzero, mul_zero] at hlt; exact (abs_nonneg _).not_gt hlt

/-- Recentered characterization of the block rule for {lean}`card ι₁ ≤ card ι₂` at center {lean}`e`
with offsets $`p = \operatorname{card} \iota_1 - 2\gamma + 2e` and
$`p' = \operatorname{card} \iota_2 - 2\gamma' + 2e`. -/
theorem isBlockRule_iff_of_offsets {e p p' : ℤ} (hle : card ι₁ ≤ card ι₂)
    (hp : (card ι₁ : ℤ) - 2 * γ = p - 2 * e) (hp' : (card ι₂ : ℤ) - 2 * γ' = p' - 2 * e) :
    IsBlockRule gap s t γ γ' l l' ↔
      IsValidParams gap s t l l' ∧
      univ.image (fun r : ι₂ ↦ l' r + p) =
        univ.image (fun c : ι₁ ↦ l c + p') ∪ centeredBlock e (card ι₂ - card ι₁) ∧
      ∀ (c : ι₁) (r : ι₂), l c + p' = l' r + p → (s c ≠ t r ↔ l c + p' < 2 * e) := by
  have hrow : (fun r : ι₂ ↦ l' r + p) = (fun x : ℤ ↦ 2 * e + x) ∘ shiftedEntry γ (card ι₁) l' :=
    funext fun r ↦ by grind [shiftedEntry_def]
  have hcol : (fun c : ι₁ ↦ l c + p') = (fun x : ℤ ↦ 2 * e + x) ∘ shiftedEntry γ' (card ι₂) l :=
    funext fun c ↦ by grind [shiftedEntry_def]
  rw [hrow, hcol, Finset.image_comp, Finset.image_comp]
  simp only [congr_fun hrow, congr_fun hcol, Function.comp_apply, centeredBlock_def,
    ← Finset.image_union, add_right_inj, add_lt_iff_neg_left,
    (Finset.image_injective (add_right_injective (2 * e))).eq_iff]
  refine ⟨fun h ↦ ⟨h.toIsValidParams, h.entries_of_le hle, fun c r heq ↦
      ⟨fun hne ↦ by by_contra hnot; exact hne (h.sign_of_pos c r heq
          ((not_lt.1 hnot).lt_of_ne' (h.shiftedEntry_ne_zero hle c))),
      fun hlt ↦ Int.units_ne_iff_eq_neg.2 (h.sign_of_neg c r heq hlt)⟩⟩,
    fun ⟨hvalid, hentries, hsign⟩ ↦
      ⟨hvalid, fun _ ↦ hentries,
      fun hge ↦ by simpa [le_antisymm hle hge] using hentries.symm,
      fun c r heq hc ↦ not_not.1 fun hne ↦ hc.not_gt ((hsign c r heq).1 hne),
      fun c r heq hc ↦ Int.units_ne_iff_eq_neg.1 ((hsign c r heq).2 hc)⟩⟩

/-- Floor character-weight characterization of the block rule for {lean}`card ι₁ ≤ card ι₂` at
center {lean}`e`, with shifts $`\gamma = e + \lfloor\operatorname{card} \iota_1 / 2\rfloor` and
$`\gamma' = e + \lfloor\operatorname{card} \iota_2 / 2\rfloor` and offsets {lean}`card ι₁ % 2` and
{lean}`card ι₂ % 2`. -/
theorem isBlockRule_iff_of_floor (e : ℤ) (hle : card ι₁ ≤ card ι₂) :
    IsBlockRule gap s t (e + (card ι₁ / 2 : ℕ)) (e + (card ι₂ / 2 : ℕ)) l l' ↔
      IsValidParams gap s t l l' ∧
      univ.image (fun r : ι₂ ↦ l' r + (card ι₁ % 2 : ℕ)) =
        univ.image (fun c : ι₁ ↦ l c + (card ι₂ % 2 : ℕ)) ∪
          centeredBlock e (card ι₂ - card ι₁) ∧
      ∀ (c : ι₁) (r : ι₂), l c + (card ι₂ % 2 : ℕ) = l' r + (card ι₁ % 2 : ℕ) →
        (s c ≠ t r ↔ l c + (card ι₂ % 2 : ℕ) < 2 * e) :=
  isBlockRule_iff_of_offsets hle (by omega) (by omega)

/-- Ceiling character-weight characterization of the block rule for {lean}`card ι₁ ≤ card ι₂` at
center {lean}`e`, with shifts $`\gamma = e + \lceil\operatorname{card} \iota_1 / 2\rceil` and
$`\gamma' = e + \lceil\operatorname{card} \iota_2 / 2\rceil` and offsets
{lean}`-((card ι₁ % 2 : ℕ) : ℤ)` and {lean}`-((card ι₂ % 2 : ℕ) : ℤ)`. -/
theorem isBlockRule_iff_of_ceil (e : ℤ) (hle : card ι₁ ≤ card ι₂) :
    IsBlockRule gap s t (e + ((card ι₁ + 1) / 2 : ℕ)) (e + ((card ι₂ + 1) / 2 : ℕ)) l l' ↔
      IsValidParams gap s t l l' ∧
      univ.image (fun r : ι₂ ↦ l' r - (card ι₁ % 2 : ℕ)) =
        univ.image (fun c : ι₁ ↦ l c - (card ι₂ % 2 : ℕ)) ∪
          centeredBlock e (card ι₂ - card ι₁) ∧
      ∀ (c : ι₁) (r : ι₂), l c - (card ι₂ % 2 : ℕ) = l' r - (card ι₁ % 2 : ℕ) →
        (s c ≠ t r ↔ l c - (card ι₂ % 2 : ℕ) < 2 * e) := by
  simpa only [sub_eq_add_neg] using
    isBlockRule_iff_of_offsets (p := -((card ι₁ % 2 : ℕ) : ℤ))
      (p' := -((card ι₂ % 2 : ℕ) : ℤ)) hle (by omega) (by omega)

end

/-! ### Matched pairs -/

section Matched

open Fintype Finset

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
  {s : ι₁ → ℤˣ} {t : ι₂ → ℤˣ} {γ γ' : ℤ} {l : ι₁ → ℤ} {l' : ι₂ → ℤ}

/-- A matched entry is not central: its shifted entry exceeds
$`|\operatorname{card} \iota_2 - \operatorname{card} \iota_1|` in absolute value. -/
theorem IsMatchedPair.abs_lt {c : ι₁} {r : ι₂} (h : IsMatchedPair s t γ γ' l l' c r) :
    |(card ι₂ : ℤ) - card ι₁| < |shiftedEntry γ (card ι₁) l' r| :=
  h.2.trans_le ((le_abs_self _).trans_eq (Int.abs_units_mul _ _))

/-- The product of the signs of a matched pair is the sign {lean}`u` for which {lean}`u` times the
common shifted entry is positive. -/
theorem IsMatchedPair.mul_eq_iff_pos {c : ι₁} {r : ι₂} {u : ℤˣ}
    (h : IsMatchedPair s t γ γ' l l' c r) :
    t r * s c = u ↔ 0 < (u : ℤ) * shiftedEntry γ (card ι₁) l' r := by
  have hpos := (abs_nonneg _).trans_lt h.2
  refine ⟨fun hu ↦ hu ▸ hpos, fun hu ↦ ?_⟩
  by_contra hne
  rw [Int.units_ne_iff_eq_neg.1 hne, Units.val_neg, neg_mul] at hpos
  omega

/-- If {lean}`l` is injective, an entry of {lean}`l'` is matched with at most one entry of
{lean}`l`. -/
theorem IsMatchedPair.left_eq_of_isMatchedPair (hl : l.Injective) {c d : ι₁} {r : ι₂}
    (hc : IsMatchedPair s t γ γ' l l' c r) (hd : IsMatchedPair s t γ γ' l l' d r) : c = d :=
  shiftedEntry_injective hl (hc.1.symm.trans hd.1)

/-- If {lean}`l'` is injective, an entry of {lean}`l` is matched with at most one entry of
{lean}`l'`. -/
theorem IsMatchedPair.right_eq_of_isMatchedPair (hl' : l'.Injective) {c : ι₁} {r r' : ι₂}
    (hr : IsMatchedPair s t γ γ' l l' c r) (hr' : IsMatchedPair s t γ γ' l l' c r') : r = r' :=
  shiftedEntry_injective hl' (hr.1.trans hr'.1.symm)

/-- *A matching around a pair.* Let {lean}`l` and {lean}`l'` match, let $`c : \iota_1` and
$`r : \iota_2`, let $`u = s(c) \cdot t(r)` be the product of their signs, and let
{forward_lean}`x = shiftedEntry γ' (card ι₂) l c`. Then
$`\operatorname{card} \iota_2 - \operatorname{card} \iota_1 < -u \cdot x`, or {lean}`c` is matched
with {lean}`r`, or {lean}`c` is matched with an entry $`r'` of the sign of {lean}`r` further out
than {lean}`r` in the direction $`u`, or {lean}`r` is matched with an entry $`c'` of the sign of
{lean}`c` further out than {lean}`c` in the direction $`u`. -/
theorem IsMatching.lt_or_exists_isMatchedPair {gap : ℕ} (h : IsMatching gap s t γ γ' l l')
    (c : ι₁) (r : ι₂) :
    (card ι₂ : ℤ) - card ι₁ < (-(s c * t r) : ℤˣ) * shiftedEntry γ' (card ι₂) l c ∨
      IsMatchedPair s t γ γ' l l' c r ∨
      (∃ r', t r' = t r ∧ (s c * t r : ℤˣ) * l' r < (s c * t r : ℤˣ) * l' r' ∧
        IsMatchedPair s t γ γ' l l' c r') ∨
      ∃ c', s c' = s c ∧ (s c * t r : ℤˣ) * l c < (s c * t r : ℤˣ) * l c' ∧
        IsMatchedPair s t γ γ' l l' c' r := by
  set u := s c * t r
  have hl (i j : ι₁) : (u : ℤ) * shiftedEntry γ' (card ι₂) l i -
      u * shiftedEntry γ' (card ι₂) l j = u * l i - u * l j := by
    rw [← mul_sub, ← mul_sub, shiftedEntry_sub_shiftedEntry]
  have hl' (i j : ι₂) : (u : ℤ) * shiftedEntry γ (card ι₁) l' i -
      u * shiftedEntry γ (card ι₁) l' j = u * l' i - u * l' j := by
    rw [← mul_sub, ← mul_sub, shiftedEntry_sub_shiftedEntry]
  have habs (y : ℤ) : |(u : ℤ) * y| = |y| := Int.abs_units_mul u y
  refine or_iff_not_imp_left.2 fun hfar ↦ ?_
  rw [Units.val_neg, neg_mul, not_lt] at hfar
  -- `c` is not central, so it is matched with an `r'`, and `r'` has the sign of `r`.
  obtain ⟨r', hr'⟩ : ∃ r', IsMatchedPair s t γ γ' l l' c r' :=
    (h.left_matched_or_central c).resolve_right fun hc ↦ by
      rw [← habs, abs_lt] at hc
      omega
  have hlt := hr'.abs_lt
  rw [hr'.1, ← habs (shiftedEntry γ' _ l c), lt_abs, abs_lt, abs_lt] at hlt
  have hpos : |(card ι₂ : ℤ) - card ι₁| < u * shiftedEntry γ (card ι₁) l' r' := by
    rw [hr'.1, abs_lt]
    omega
  have hsign : t r' = t r := mul_right_cancel <|
    (hr'.mul_eq_iff_pos.2 ((abs_nonneg _).trans_lt hpos)).trans (mul_comm _ _)
  rcases lt_trichotomy ((u : ℤ) * l' r) (u * l' r') with hout | hout | hout
  · exact .inr (.inl ⟨r', hsign, hout, hr'⟩)
  · obtain rfl := h.right.injective (mul_left_cancel₀ (Units.ne_zero _) hout)
    exact .inl hr'
  · -- `r` is further out than `r'`, so it is matched with a `c'` too.
    have hbig : |(card ι₂ : ℤ) - card ι₁| < u * shiftedEntry γ (card ι₁) l' r := by
      have := hl' r r'
      omega
    obtain ⟨c', hc'⟩ : ∃ c', IsMatchedPair s t γ γ' l l' c' r :=
      (h.right_matched_or_central r).resolve_right fun hr ↦ by
        rw [← habs] at hr
        exact lt_irrefl _ ((hbig.trans_le (le_abs_self _)).trans (hr.trans_le (le_abs_self _)))
    refine .inr (.inr ⟨c', mul_left_cancel <|
      (hc'.mul_eq_iff_pos.2 ((abs_nonneg _).trans_lt hbig)).trans (mul_comm _ _), ?_, hc'⟩)
    have h1 := hl c' c
    have h2 := hl' r r'
    rw [← hc'.1, ← hr'.1] at h1
    omega

/-- *Comparison of sums along a matching.* {lean}`∑ c, G c ≤ ∑ r, F r` provided that $`G c \le F r`
for every matched pair $`(c, r)`, that $`0 \le F r` for every central $`r` and that $`G c \le 0` for
every central $`c`. -/
theorem IsMatching.sum_le_sum {gap : ℕ} (hm : IsMatching gap s t γ γ' l l') (F : ι₂ → ℤ)
    (G : ι₁ → ℤ) (h_matched : ∀ c r, IsMatchedPair s t γ γ' l l' c r → G c ≤ F r)
    (h_right : ∀ r, |shiftedEntry γ (card ι₁) l' r| < (card ι₂ : ℤ) - card ι₁ → 0 ≤ F r)
    (h_left : ∀ c, |shiftedEntry γ' (card ι₂) l c| < (card ι₁ : ℤ) - card ι₂ → G c ≤ 0) :
    ∑ c, G c ≤ ∑ r, F r := by
  classical
  -- Compare both sides with the sum of `F r` over the matched pairs `(c, r)`.
  calc ∑ c, G c ≤ ∑ c, ∑ r, if IsMatchedPair s t γ γ' l l' c r then F r else 0 := by
        gcongr with c
        obtain ⟨r, hr⟩ | hc := hm.left_matched_or_central c
        · rw [sum_eq_single_of_mem r (mem_univ r) fun r' _ hne ↦ ite_eq_right fun h ↦
            hne (hr.right_eq_of_isMatchedPair hm.right.injective h).symm, ite_eq_left hr]
          exact h_matched c r hr
        · rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun h ↦ ?_]
          · exact h_left c hc
          have := h.abs_lt
          rw [(isMatchedPair_iff.1 h).1, abs_sub_comm] at this
          exact (hc.trans_le ((le_abs_self _).trans this.le)).false
    _ = ∑ r, ∑ c, if IsMatchedPair s t γ γ' l l' c r then F r else 0 := sum_comm
    _ ≤ ∑ r, F r := by
        gcongr with r
        obtain ⟨c, hc⟩ | hr := hm.right_matched_or_central r
        · rw [sum_eq_single_of_mem c (mem_univ c) fun c' _ hne ↦ ite_eq_right fun h ↦
            hne (h.left_eq_of_isMatchedPair hm.left.injective hc), ite_eq_left hc]
        · rw [Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦
            (hr.trans_le ((le_abs_self _).trans h.abs_lt.le)).false]
          exact h_right r hr

end Matched

end TauCeti.DiscreteSeries
