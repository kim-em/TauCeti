/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.Finset.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums of squares of matched parameters

Let $`l = 2\lambda` and $`l' = 2\lambda'` be doubled parameters with
$`n_1 = \operatorname{card} \iota_1` and $`n_2 = \operatorname{card} \iota_2` entries satisfying the
block rule {name}`TauCeti.DiscreteSeries.IsBlockRule` (equivalently, the signed matching
{name}`TauCeti.DiscreteSeries.IsMatching`) with character shifts $`\gamma, \gamma'`. Then the
shifted entries of the larger parameter are those of the smaller one together with the doubled block
$`[|n_2 - n_1|]`, whose squares sum to $`d (d^2 - 1) / 3` for $`d = |n_2 - n_1|`. Hence the sums of
squares of the shifted entries differ by that amount, and in terms of the centred parameters
$`u = \lambda - (\gamma' - n_2 / 2)` and $`u' = \lambda' - (\gamma - n_1 / 2)`,

$`|u|^2 - n_1 (n_1^2 - 1) / 12 + n_1 n_2 (n_1 - n_2) / 4 = |u'|^2 - n_2 (n_2^2 - 1) / 12`.

Here $`n (n^2 - 1) / 12` is $`|\rho|^2` for $`\operatorname{gl}(n)`
({name (scope := "TauCeti.Algebra.Lie.GeneralLinear.Casimir.Basic")}`TauCeti.sum_rho_sq`).

## Encoding

In the oscillator description of the dual pair, a row and a column are matched when their centred
parameters are opposite, $`u = -u'`, since the column group acts through the contragredient.
{name (full := TauCeti.DiscreteSeries.IsMatching)}`IsMatching` is the block-rule-side encoding:
matched indices $`c : \iota_1` and $`r : \iota_2` have _equal_ shifted entries
$`\operatorname{shiftedEntry}(\gamma', n_2, l, c) = l(c) - 2\gamma' + n_2` and
{forward_lean (ns := TauCeti.DiscreteSeries.IsBlockRule)}`shiftedEntry γ n₁ l' r`, and
{forward_lean (ns := TauCeti.DiscreteSeries.IsBlockRule)}`shiftedEntry γ' n₂ l c / 2` is the centred
parameter $`u_c`. The two encodings differ by negating the shifted entries of one side, which
replaces its character shift by the rank minus it ({name}`TauCeti.DiscreteSeries.shiftedEntry_neg`).
Since only squares occur, the identities below hold in either encoding; they are stated in the
block-rule encoding, with $`\gamma'` the shift attached to $`l`.

Unlike
{name (scope := "TauCeti.Algebra.Lie.GeneralLinear.Casimir.Basic")}`TauCeti.sum_sq_sub_eq_of_equiv_sum`,
which assumes an explicit equivalence {forward_lean}`I ⊕ Fin t ≃ I'` inserting the string, the
identities here are derived from the block rule.

## Main results

* {forward}`TauCeti.DiscreteSeries.three_mul_sum_sq_doubledBlock`:
  $`3 \sum_{x \in [d]} x^2 = d (d^2 - 1)` for the doubled block.
* {forward}`TauCeti.DiscreteSeries.three_mul_sum_sq_sub_of_image_eq_union`: inserting the doubled
  block $`[d]` into a finite family of integers adds $`d (d^2 - 1) / 3` to its sum of squares.
* {forward}`TauCeti.DiscreteSeries.IsBlockRule.three_mul_sum_sq_sub`,
  {forward}`TauCeti.DiscreteSeries.IsMatching.three_mul_sum_sq_sub`: the sums of squares of the
  shifted entries differ by $`d (d^2 - 1) / 3` with $`d = n_2 - n_1` of either sign.
* {forward}`TauCeti.DiscreteSeries.IsBlockRule.sum_sq_sub_eq`,
  {forward}`TauCeti.DiscreteSeries.IsMatching.sum_sq_sub_eq`: the identity of centred parameters
  above, over a field of characteristic zero.

## References

* J.-S. Li, _Theta lifting for unitary representations with nonzero cohomology_,
  Duke Math. J. 61 (1990), 913–937.
* A. Paul, _First occurrence for the dual pairs $`(U(p,q), U(r,s))`_,
  Canad. J. Math. 51 (1999), 636–657, Theorem 2.11, for the identity of centred parameters.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [grh/src/Lib/DiscreteSeries/Theta/CasimirComparison.lean][CasimirComparison],
declarations the source's lemma on three times the sum of squares of the doubled block, the source's
matching lemma on sums of squares for the case $`n_1 \le n_2`, the source's matching lemma
corresponding to {forward}`TauCeti.DiscreteSeries.IsMatching.three_mul_sum_sq_sub`, the source's
lemma on the sum of squares of the centred parameters of a Fock dual pair and the source's lemma
equating the centred Casimir values of matched parameters.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[CasimirComparison]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Theta/CasimirComparison.lean
-/

public section

namespace TauCeti.DiscreteSeries

open Fintype Finset

/-- The squares of the entries of the doubled block $`[d] = (d - 1, d - 3, \ldots, 1 - d)` sum to
$`d (d^2 - 1) / 3`. Since $`[d] = 2\rho_d` for $`\rho_d = ((d - 1) / 2, \ldots, -(d - 1) / 2)`, this
is the doubled integer form of
{name (scope := "TauCeti.Algebra.Lie.GeneralLinear.Casimir.Basic")}`TauCeti.sum_rho_sq`. -/
theorem three_mul_sum_sq_doubledBlock (d : ℕ) :
    3 * ∑ x ∈ doubledBlock d, x ^ 2 = (d : ℤ) * ((d : ℤ) ^ 2 - 1) := by
  have h6 := Finset.sum_range_natCast_sq_mul_six (R := ℤ) d
  have h2 := Finset.sum_range_natCast_mul_two (R := ℤ) d
  have hterm (b : ℕ) :
      ((d : ℤ) - 1 - 2 * b) ^ 2 = 4 * (b : ℤ) ^ 2 - 4 * (d - 1) * b + (d - 1) ^ 2 := by
    ring
  rw [doubledBlock_def, sum_image fun a _ b _ hab ↦ by omega]
  simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, Finset.card_range,
    nsmul_eq_mul]
  linear_combination 2 * h6 - 6 * ((d : ℤ) - 1) * h2

/-- If the values of an injective family {lean}`b` are those of a family {lean}`a` together with the
doubled block $`[d]`, and {lean}`card C + d ≤ card R`, then the squares of {lean}`b` and of
{lean}`a` differ in sum by $`d (d^2 - 1) / 3`. -/
theorem three_mul_sum_sq_sub_of_image_eq_union {C R : Type*} [Fintype C] [Fintype R]
    {a : C → ℤ} {b : R → ℤ} {d : ℕ} (hcard : card C + d ≤ card R) (hb : b.Injective)
    (hentries : univ.image b = univ.image a ∪ doubledBlock d) :
    3 * (∑ r, b r ^ 2 - ∑ c, a c ^ 2) = (d : ℤ) * ((d : ℤ) ^ 2 - 1) := by
  obtain ⟨hdisj, ha⟩ := Finset.disjoint_and_injOn_of_add_le_card_image_union <| by
    rw [← hentries, card_image_of_injective _ hb, card_univ, card_univ, card_doubledBlock]
    exact hcard
  have hsum : ∑ r, b r ^ 2 = ∑ c, a c ^ 2 + ∑ x ∈ doubledBlock d, x ^ 2 :=
    calc ∑ r, b r ^ 2 = ∑ x ∈ univ.image b, x ^ 2 := (sum_image (f := (· ^ 2)) hb.injOn).symm
      _ = _ := by rw [hentries, sum_union hdisj, sum_image ha]
  rw [hsum, add_sub_cancel_left, three_mul_sum_sq_doubledBlock]

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {gap : ℕ}
  {s : ι₁ → ℤˣ} {t : ι₂ → ℤˣ} {γ γ' : ℤ} {l : ι₁ → ℤ} {l' : ι₂ → ℤ}

/-- Under the block rule, the squares of the shifted entries
$`l' r - 2\gamma + \operatorname{card} \iota_1` and $`l c - 2\gamma' + \operatorname{card} \iota_2`
differ in sum by $`d (d^2 - 1) / 3`, where
$`d = \operatorname{card} \iota_2 - \operatorname{card} \iota_1` may have either sign. -/
theorem IsBlockRule.three_mul_sum_sq_sub (h : IsBlockRule gap s t γ γ' l l') :
    3 * (∑ r, shiftedEntry γ (card ι₁) l' r ^ 2 - ∑ c, shiftedEntry γ' (card ι₂) l c ^ 2) =
      ((card ι₂ : ℤ) - card ι₁) * (((card ι₂ : ℤ) - card ι₁) ^ 2 - 1) := by
  rcases le_total (card ι₁) (card ι₂) with hle | hge
  · rw [← Nat.cast_sub hle]
    exact three_mul_sum_sq_sub_of_image_eq_union (by omega)
      (shiftedEntry_injective h.right.injective) (h.entries_of_le hle)
  · have hsub := three_mul_sum_sq_sub_of_image_eq_union (by omega)
      (shiftedEntry_injective h.left.injective) (h.entries_of_ge hge)
    rw [Nat.cast_sub hge] at hsub
    linear_combination -hsub

/-- For matched parameters, the squares of the shifted entries
$`l' r - 2\gamma + \operatorname{card} \iota_1` and $`l c - 2\gamma' + \operatorname{card} \iota_2`
differ in sum by $`d (d^2 - 1) / 3`, where
$`d = \operatorname{card} \iota_2 - \operatorname{card} \iota_1` may have either sign. -/
theorem IsMatching.three_mul_sum_sq_sub (h : IsMatching gap s t γ γ' l l') :
    3 * (∑ r, shiftedEntry γ (card ι₁) l' r ^ 2 - ∑ c, shiftedEntry γ' (card ι₂) l c ^ 2) =
      ((card ι₂ : ℤ) - card ι₁) * (((card ι₂ : ℤ) - card ι₁) ^ 2 - 1) :=
  (isBlockRule_iff_isMatching.2 h).three_mul_sum_sq_sub

/-- Under the block rule, the centred parameters $`u = \lambda - (\gamma' - n_2 / 2)` and
$`u' = \lambda' - (\gamma - n_1 / 2)`, for $`l = 2\lambda`, $`l' = 2\lambda'`,
$`n_1 = \operatorname{card} \iota_1` and $`n_2 = \operatorname{card} \iota_2`, satisfy
$`|u|^2 - n_1 (n_1^2 - 1) / 12 + n_1 n_2 (n_1 - n_2) / 4 = |u'|^2 - n_2 (n_2^2 - 1) / 12` over any
field of characteristic zero. -/
theorem IsBlockRule.sum_sq_sub_eq {F : Type*} [Field F] [CharZero F]
    (h : IsBlockRule gap s t γ γ' l l') :
    ∑ c, ((l c : F) / 2 - ((γ' : F) - (card ι₂ : F) / 2)) ^ 2 -
        (card ι₁ : F) * ((card ι₁ : F) ^ 2 - 1) / 12 +
        (card ι₁ : F) * (card ι₂ : F) * ((card ι₁ : F) - (card ι₂ : F)) / 4 =
      ∑ r, ((l' r : F) / 2 - ((γ : F) - (card ι₁ : F) / 2)) ^ 2 -
        (card ι₂ : F) * ((card ι₂ : F) ^ 2 - 1) / 12 := by
  have hF := congrArg (Int.cast : ℤ → F) h.three_mul_sum_sq_sub
  push_cast [shiftedEntry_def] at hF
  have hterm (x e : ℤ) (m : ℕ) :
      ((x : F) / 2 - ((e : F) - (m : F) / 2)) ^ 2 = ((x : F) - 2 * e + m) ^ 2 / 4 := by
    ring
  simp only [hterm, ← sum_div]
  linear_combination (-1 / 12 : F) * hF

/-- For matched parameters, the centred parameters $`u = \lambda - (\gamma' - n_2 / 2)` and
$`u' = \lambda' - (\gamma - n_1 / 2)`, for $`l = 2\lambda`, $`l' = 2\lambda'`,
$`n_1 = \operatorname{card} \iota_1` and $`n_2 = \operatorname{card} \iota_2`, satisfy
$`|u|^2 - n_1 (n_1^2 - 1) / 12 + n_1 n_2 (n_1 - n_2) / 4 = |u'|^2 - n_2 (n_2^2 - 1) / 12` over any
field of characteristic zero. -/
theorem IsMatching.sum_sq_sub_eq {F : Type*} [Field F] [CharZero F]
    (h : IsMatching gap s t γ γ' l l') :
    ∑ c, ((l c : F) / 2 - ((γ' : F) - (card ι₂ : F) / 2)) ^ 2 -
        (card ι₁ : F) * ((card ι₁ : F) ^ 2 - 1) / 12 +
        (card ι₁ : F) * (card ι₂ : F) * ((card ι₁ : F) - (card ι₂ : F)) / 4 =
      ∑ r, ((l' r : F) / 2 - ((γ : F) - (card ι₁ : F) / 2)) ^ 2 -
        (card ι₂ : F) * ((card ι₂ : F) ^ 2 - 1) / 12 :=
  (isBlockRule_iff_isMatching.2 h).sum_sq_sub_eq

end TauCeti.DiscreteSeries
