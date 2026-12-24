/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariants of normalised pointed lattices

For a normalised pointed lattice $`(\Lambda, t, a_1)`, the cubic equation
$`4 \mathcal{P}(t)^3 - g_2 \mathcal{P}(t) - g_3 = 0` at the point of order two $`t` expresses $`g_3`
through $`g_2` and $`\mathcal{P}(t)`, and the normalisation expresses $`g_2` and $`\mathcal{P}(t)`
through $`a_1^2`
({name (full := PeriodPair.IsNormalizedPointed.twelve_mul_g₂)}`IsNormalizedPointed.twelve_mul_g₂`,
{name (full := PeriodPair.IsNormalizedPointed.two_hundred_sixteen_mul_g₃)}`IsNormalizedPointed.two_hundred_sixteen_mul_g₃`).
So $`a_1^2` determines $`(g_2, g_3)`, hence the lattice $`\Lambda` by the classification of lattices
by their invariants, and then $`t` modulo $`\Lambda`, since $`\mathcal{P}(t)` determines $`t` up to
sign modulo $`\Lambda` and $`t \equiv -t`. In particular two normalised pointed lattices with the
same $`a_1^2` have the same area. No complex multiplication is needed.

## Main results

* {forward}`PeriodPair.IsNormalizedPointed.a₁_sq_eq_iff_lattice_eq_and_sub_mem`: $`a_1^2 = a_1'^2`
  exactly when the lattices agree and $`t \equiv t'` modulo the lattice.
* {forward}`PeriodPair.IsNormalizedPointed.covolume_eq_of_a₁_sq_eq`: equal $`a_1^2` give equal
  areas.

## Provenance

The area statement is the source's lemma that equal $`a_1` give equal areas in
[grh/src/New/Derivatives/Vacuum/Scale.lean][Scale] of grh-lean (https://github.com/lsernau/grh-lean,
commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC); here it is derived
from the classification of lattices by $`(g_2, g_3)` and the formulas for $`g_2` and $`g_3` through
$`a_1`. The statements and proof plan follow @sqrt-of-2, [Tau Ceti PR
#51072](https://github.com/TauCetiProject/TauCeti/pull/51072).

[Scale]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/Scale.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace PeriodPair.IsNormalizedPointed

variable {L L' : PeriodPair} {t t' a₁ a₁' : ℂ}

/-- The square $`a_1^2` determines the lattice and the point of order two modulo the lattice:
$`a_1^2 = a_1'^2` exactly when $`\Lambda = \Lambda'` and $`t - t' \in \Lambda`. -/
theorem a₁_sq_eq_iff_lattice_eq_and_sub_mem (h : L.IsNormalizedPointed t a₁)
    (h' : L'.IsNormalizedPointed t' a₁') :
    a₁ ^ 2 = a₁' ^ 2 ↔ L.lattice = L'.lattice ∧ t - t' ∈ L.lattice := by
  constructor
  · intro ha
    have hl : L.lattice = L'.lattice := lattice_eq_iff_g₂_eq_and_g₃_eq.mpr
      ⟨mul_left_cancel₀ (by norm_num : (12 : ℂ) ≠ 0) (by
          rw [h.twelve_mul_g₂, h'.twelve_mul_g₂, show a₁ ^ 4 = (a₁ ^ 2) ^ 2 by ring,
            show a₁' ^ 4 = (a₁' ^ 2) ^ 2 by ring, ha]),
        mul_left_cancel₀ (by norm_num : (216 : ℂ) ≠ 0) (by
          rw [h.two_hundred_sixteen_mul_g₃, h'.two_hundred_sixteen_mul_g₃,
            show a₁ ^ 6 = (a₁ ^ 2) ^ 3 by ring, show a₁' ^ 6 = (a₁' ^ 2) ^ 3 by ring, ha])⟩
    have hnot : t' ∉ L.lattice := hl ▸ h'.notMem
    have hp : ℘[L] t = ℘[L] t' := by
      rw [h.a₁_sq, h'.a₁_sq, ← congrFun (weierstrassP_eq_of_lattice_eq hl) t'] at ha
      exact mul_left_cancel₀ (by norm_num : (12 : ℂ) ≠ 0) ha
    -- `t + t' ∈ Λ` also gives `t - t' ∈ Λ`, as `t'` has order two.
    exact ⟨hl, ((L.weierstrassP_eq_weierstrassP_iff h.notMem hnot).mp hp).elim id fun hs ↦
      by_contra fun hn ↦ L.add_notMem_lattice_of_sub_notMem (hl ▸ h'.two_mul_mem) hn hs⟩
  · rintro ⟨hl, ht⟩
    have hnot : t' ∉ L.lattice := hl ▸ h'.notMem
    have hp := (L.weierstrassP_eq_weierstrassP_iff h.notMem hnot).mpr (.inl ht)
    rw [h.a₁_sq, h'.a₁_sq, ← weierstrassP_eq_of_lattice_eq hl, hp]

/-- Normalised pointed lattices with the same $`a_1^2` have the same area. -/
theorem covolume_eq_of_a₁_sq_eq (h : L.IsNormalizedPointed t a₁)
    (h' : L'.IsNormalizedPointed t' a₁') (ha : a₁ ^ 2 = a₁' ^ 2) :
    ZLattice.covolume L.lattice = ZLattice.covolume L'.lattice := by
  rw [((h.a₁_sq_eq_iff_lattice_eq_and_sub_mem h').mp ha).1]

end PeriodPair.IsNormalizedPointed
