/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
public import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import scripts.DocRoles

set_option doc.verso true

/-!
# The block rule for definite signs and Harish-Chandra parameters

Let $`\operatorname{card} \iota < \operatorname{card} \iota'` and let $`\kappa` have no columns of
height strictly between $`\operatorname{card} \iota` and $`\operatorname{card} \iota'`. The weight
$`(\kappa, e_b + \kappa(\operatorname{card} \iota))` of $`U(\operatorname{card} \iota)` goes up to
the weights $`(\kappa, e_a)` of $`U(\operatorname{card} \iota')`: if $`l` is the doubled
Harish-Chandra parameter of $`(\kappa, e_b + \kappa(\operatorname{card} \iota))`, then for all signs
$`1` and every gap, the block rule {name}`TauCeti.DiscreteSeries.IsBlockRule` with the character
shifts $`e_a`, $`e_b` relates $`l` to $`l'` exactly when $`l'` is the doubled Harish-Chandra
parameter of $`(\kappa, e_a)`. After the shifts, the first $`\operatorname{card} \iota` entries of
the standard decreasing sequence of $`(\kappa, e_a)` in rank $`\operatorname{card} \iota'` are those
of $`l`, all positive, and the others form the block
$`[\operatorname{card} \iota' - \operatorname{card} \iota]`. With constant signs the gap condition
is automatic ({forward}`TauCeti.IsDoubledHCParameter.hasGap`), and the sign conditions hold because
the common shifted entries are positive.

## Main results

* {forward}`TauCeti.IsDoubledHCParameter.hasGap`: a doubled parameter with constant signs has every
  gap.
* {forward}`TauCeti.IsDoubledHCParameter.isBlockRule_one_one_iff`: the block rule for the signs $`1`
  relates the doubled parameter of $`(\kappa, e_b + \kappa(\operatorname{card} \iota))` to exactly
  the doubled parameters of $`(\kappa, e_a)`.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [grh/src/Lib/Weil/CompactLift/DefiniteThetaLift.lean][DefiniteThetaLift]: the source's lemma
  on the image of a composition for Harish-Chandra parameters (here
  {name}`TauCeti.IsDoubledHCParameter.image_univ_eq`) and the source's characterization of
  corresponding parameters for Harish-Chandra parameters, at a single place and for every gap, with
  the definitions New.ParamsCorrespond of [grh/src/Lib/Weil/Lift.lean][Lift] and New.IsLiftWeight of
  [grh/src/Lib/Weil/CompactLift/ThetaKernelDefs.lean][ThetaKernelDefs].

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[DefiniteThetaLift]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/CompactLift/DefiniteThetaLift.lean
[Lift]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Lift.lean
[ThetaKernelDefs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/CompactLift/ThetaKernelDefs.lean
-/

public section

open Finset Fintype TauCeti.DiscreteSeries

namespace TauCeti.IsDoubledHCParameter

variable {ι : Type*} [Fintype ι] {κ : ℕ → ℕ} {e : ℤ} {l : ι → ℤ}

/-- A doubled parameter, with the same sign {lean}`u` at every index, has every gap. -/
theorem hasGap (h : IsDoubledHCParameter κ e l) (gap : ℕ) (u : ℤˣ) :
    HasGap gap (fun _ ↦ u) l :=
  ⟨h.injective, h.even_add_card_sub_one, fun _ _ hne ↦ (hne rfl).elim⟩

/-- *The block rule for definite signs.* Let {lean}`card ι < card ι'`, let {lean}`κ` have no columns
of height strictly between {lean}`card ι` and {lean}`card ι'`, and let {lean}`l` be the doubled
Harish-Chandra parameter of $`(\kappa, e_b + \kappa(\operatorname{card} \iota))`. For the signs $`1`
and every gap, the block rule with the character shifts $`e_a`, $`e_b` holds for {lean}`l` and
{lean}`l'` if and only if {lean}`l'` is the doubled Harish-Chandra parameter of $`(\kappa, e_a)`. -/
theorem isBlockRule_one_one_iff {ι' : Type*} [Fintype ι'] {ea eb : ℤ} {l' : ι' → ℤ}
    (hl : IsDoubledHCParameter κ (eb + κ (card ι)) l) (hlt : card ι < card ι')
    (hκ : ∀ h, card ι < h → h < card ι' → κ h = 0) (gap : ℕ) :
    IsBlockRule gap 1 1 ea eb l l' ↔ IsDoubledHCParameter κ ea l' := by
  -- The shifted entries of the parameter of `(κ, e_a)` in rank `card ι'`, in decreasing order.
  let entry : ℕ → ℤ := fun p ↦ doubledHCParameter (card ι') κ ea p - 2 * ea + card ι
  -- No column has height strictly between the two ranks.
  have h_sum (p : ℕ) : ∑ h ∈ Ioo p (card ι'), (κ h : ℤ) = ∑ h ∈ Ioc p (card ι), (κ h : ℤ) :=
    (sum_subset (Ioc_subset_Ioo_right hlt) fun h hh hh' ↦ by
      simp only [mem_Ioo, mem_Ioc, not_and, not_le] at hh hh'
      simp [hκ h (hh' hh.1) hh.2]).symm
  -- The first `card ι` of them are positive, and they are the shifted entries of `l`.
  have h_low (p : ℕ) (hp : p < card ι) :
      doubledHCParameter (card ι) κ (eb + κ (card ι)) p - 2 * eb + card ι' = entry p ∧
        0 < entry p := by
    have h_split := sum_Ioo_add_eq_sum_Ioc (f := fun h ↦ (κ h : ℤ)) hp
    have h_nonneg : 0 ≤ ∑ h ∈ Ioc p (card ι), (κ h : ℤ) :=
      sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    simp only [entry, doubledHCParameter_eq, h_sum]
    omega
  -- The others form the block `[card ι' - card ι]`.
  have h_high (p : ℕ) (hp : card ι ≤ p) : entry p = card ι' + card ι - 1 - 2 * p := by
    simp only [entry, doubledHCParameter_eq, h_sum, Ioc_eq_empty hp.not_gt, Finset.sum_empty]
    omega
  have h_entries : univ.image (shiftedEntry eb (card ι') l) ∪ doubledBlock (card ι' - card ι) =
      (range (card ι')).image entry := by
    have h_small : univ.image (shiftedEntry eb (card ι') l) = (range (card ι)).image entry := by
      have h_im := congr_arg (image fun y ↦ y - 2 * eb + card ι') hl.image_univ_eq
      simp only [image_image, Function.comp_def] at h_im
      rw [funext (shiftedEntry_def eb (card ι') l), h_im]
      exact image_congr fun p hp ↦ (h_low p (by simpa using hp)).1
    have h_block : doubledBlock (card ι' - card ι) = (Ico (card ι) (card ι')).image entry := by
      ext y
      simp only [doubledBlock_def, mem_image, mem_range, mem_Ico]
      refine ⟨fun ⟨b, hb, hy⟩ ↦ ⟨card ι + b, ?_⟩, fun ⟨p, hp, hy⟩ ↦ ⟨p - card ι, ?_⟩⟩
      · grind [h_high (card ι + b) (by omega)]
      · grind [h_high p hp.1]
    rw [h_small, h_block, ← image_union, range_eq_Ico, range_eq_Ico,
      Ico_union_Ico_eq_Ico (Nat.zero_le _) hlt.le]
  constructor
  · intro h_rule
    refine isDoubledHCParameter_iff.mpr ⟨h_rule.right.injective, fun r ↦ ?_⟩
    obtain ⟨p, hp, h_eq⟩ : ∃ p ∈ range (card ι'), entry p = shiftedEntry ea (card ι) l' r :=
      mem_image.1 (by simp [← h_entries, ← h_rule.entries_of_le hlt.le])
    exact ⟨p, mem_range.1 hp, by simp only [entry, shiftedEntry_def] at h_eq; omega⟩
  · intro hl'
    refine ⟨⟨hl.hasGap gap 1, hl'.hasGap gap 1⟩, fun _ ↦ ?_, fun h_ge ↦ absurd hlt h_ge.not_gt,
      fun _ _ _ _ ↦ rfl, fun c _ _ h_neg ↦ ?_⟩
    · rw [funext (shiftedEntry_def ea (card ι) l'), h_entries]
      simpa only [image_image, Function.comp_def] using
        congr_arg (image fun y ↦ y - 2 * ea + card ι) hl'.image_univ_eq
    · -- A shifted entry of `l` is positive, so it is not negative.
      obtain ⟨p, hp, hc⟩ := hl.exists_lt_eq c
      have := h_low p hp
      rw [shiftedEntry_def, hc] at h_neg
      omega

end TauCeti.IsDoubledHCParameter
