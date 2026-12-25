/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Conj
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of parahoric and Iwahori subgroups under equivalent valuations

When $`\iota \colon K \to L` is a homomorphism of fields with valuation subrings $`A \subseteq K`
and $`B \subseteq L` satisfying the condition that the valuation of $`B` pulled back along $`\iota`
is equivalent ({name}`Valuation.IsEquiv`) to the valuation of $`A`, entrywise application
{name}`Matrix.GeneralLinearGroup.map` of $`\iota`, a monoid homomorphism
$`\operatorname{GL}_m(K) \to^{*} \operatorname{GL}_m(L)`, preserves and reflects membership in
every parahoric subgroup $`\operatorname{parahoricSubgroup}(\tau, \operatorname{maximalIdeal}(B))`,
the Iwahori subgroup $`\operatorname{iwahori}(m, B)`, and the pro-$`p` Iwahori subgroup
$`\operatorname{iwahoriOne}(m, B)`, and maps pro-$`p` Iwahori double cosets over $`K` into the
corresponding double cosets over $`L`.

## Main results

* {forward}`Valuation.IsEquiv.map_mem_map_parahoricSubgroup_iff`: pullback characterization of
  parahoric subgroups under equivalent valuations.
* {forward}`Valuation.IsEquiv.map_mem_map_iwahori_iff`: pullback characterization of Iwahori
  subgroups.
* {forward}`Valuation.IsEquiv.map_mem_map_iwahoriOne_iff`: pullback characterization of pro-$`p`
  Iwahori subgroups for arbitrary valuation subrings.
* {forward}`Valuation.IsEquiv.map_mem_doubleCoset_map_iwahoriOne`: functoriality of pro-$`p` Iwahori
  double cosets under $`\iota` applied entrywise ({name}`Matrix.GeneralLinearGroup.map`).

## References

* Adapted from [grh-lean](https://github.com/lsernau/grh-lean) (at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
  PBC), [src/Lib/LocalGL/Iwahori/ParahoricStructure.lean][ParahoricStructure] (the source's lemma on
  pro-Iwahori membership under equivalent valuations), generalized from {forward_lean}`GL (Fin N)`
  over $`\mathbb{Z}^{m0}`-valued fields to arbitrary finite index types, arbitrary valuation
  subrings, parahoric/Iwahori/pro-$`p` Iwahori subgroups, and double cosets.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ParahoricStructure]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/ParahoricStructure.lean
-/

public section

open Matrix TauCeti

namespace Valuation.IsEquiv

variable {K L : Type*} [Field K] [Field L] {A : ValuationSubring K} {B : ValuationSubring L}
  {ι : K →+* L}

/-- Under {lean}`ι : K →+* L` with {lean}`(B.valuation.comap ι).IsEquiv A.valuation`, $`\iota`
applied entrywise ({name}`Matrix.GeneralLinearGroup.map`) preserves and reflects membership in the
image of $`\operatorname{parahoricSubgroup}(\tau, \operatorname{maximalIdeal}(A))`. -/
theorem map_mem_map_parahoricSubgroup_iff {m α : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] (hι : (B.valuation.comap ι).IsEquiv A.valuation) (τ : m → α) {g : GL m K} :
    GeneralLinearGroup.map ι g ∈ (parahoricSubgroup τ (IsLocalRing.maximalIdeal B)).map
        (GeneralLinearGroup.map (algebraMap B L)) ↔
      g ∈ (parahoricSubgroup τ (IsLocalRing.maximalIdeal A)).map
        (GeneralLinearGroup.map (algebraMap A K)) := by
  rw [mem_map_parahoricSubgroup_iff, mem_map_parahoricSubgroup_iff]
  have hdet : (GeneralLinearGroup.map ι g : Matrix m m L).det = ι (g : Matrix m m K).det := by
    simp [RingHom.map_det]
  have hle (x : K) : B.valuation (ι x) ≤ 1 ↔ A.valuation x ≤ 1 := by
    simpa only [Valuation.comap_apply] using hι.le_one_iff_le_one (x := x)
  have hlt (x : K) : B.valuation (ι x) < 1 ↔ A.valuation x < 1 := by
    simpa only [Valuation.comap_apply] using hι.lt_one_iff_lt_one (x := x)
  have heq (x : K) : B.valuation (ι x) = 1 ↔ A.valuation x = 1 := by
    simpa only [Valuation.comap_apply] using hι.eq_one_iff_eq_one (x := x)
  simp only [GeneralLinearGroup.map_apply, hdet, hle, hlt, heq]

/-- Under {lean}`ι : K →+* L` with {lean}`(B.valuation.comap ι).IsEquiv A.valuation`, $`\iota`
applied entrywise ({name}`Matrix.GeneralLinearGroup.map`) preserves and reflects membership in the
Iwahori subgroup. -/
theorem map_mem_map_iwahori_iff {m : Type*} [Fintype m] [LinearOrder m]
    (hι : (B.valuation.comap ι).IsEquiv A.valuation) {g : GL m K} :
    GeneralLinearGroup.map ι g ∈ (iwahori m B).map (GeneralLinearGroup.map (algebraMap B L)) ↔
      g ∈ (iwahori m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  rw [iwahori, iwahori, ← parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup,
    ← parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup]
  exact hι.map_mem_map_parahoricSubgroup_iff OrderDual.toDual

/-- Under {lean}`ι : K →+* L` with {lean}`(B.valuation.comap ι).IsEquiv A.valuation`, $`\iota`
applied entrywise ({name}`Matrix.GeneralLinearGroup.map`) preserves and reflects membership in the
pro-$`p` Iwahori subgroup. -/
theorem map_mem_map_iwahoriOne_iff {m : Type*} [Fintype m] [LinearOrder m]
    (hι : (B.valuation.comap ι).IsEquiv A.valuation) {g : GL m K} :
    GeneralLinearGroup.map ι g ∈ (iwahoriOne m B).map (GeneralLinearGroup.map (algebraMap B L)) ↔
      g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  have hle (x : K) : B.valuation (ι x) ≤ 1 ↔ A.valuation x ≤ 1 := by
    simpa only [Valuation.comap_apply] using hι.le_one_iff_le_one (x := x)
  have hlt (x : K) : B.valuation (ι x) < 1 ↔ A.valuation x < 1 := by
    simpa only [Valuation.comap_apply] using hι.lt_one_iff_lt_one (x := x)
  simp only [mem_map_iwahoriOne_iff, GeneralLinearGroup.map_apply, ← map_one ι, ← _root_.map_sub ι,
    hle, hlt]

/-- Under {lean}`ι : K →+* L` with {lean}`(B.valuation.comap ι).IsEquiv A.valuation`, $`\iota`
applied entrywise ({name}`Matrix.GeneralLinearGroup.map`) maps pro-$`p` Iwahori double cosets
$`I_1 x I_1` over {lean}`K` into $`I_1 \iota(x) I_1` over {lean}`L`. -/
theorem map_mem_doubleCoset_map_iwahoriOne {m : Type*} [Fintype m] [LinearOrder m]
    (hι : (B.valuation.comap ι).IsEquiv A.valuation) {x g : GL m K}
    (hg : g ∈ DoubleCoset.doubleCoset x
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))) :
    GeneralLinearGroup.map ι g ∈ DoubleCoset.doubleCoset (GeneralLinearGroup.map ι x)
      ((iwahoriOne m B).map (GeneralLinearGroup.map (algebraMap B L)))
      ((iwahoriOne m B).map (GeneralLinearGroup.map (algebraMap B L))) :=
  DoubleCoset.map_mem_doubleCoset (GeneralLinearGroup.map ι)
    (fun _ hk ↦ hι.map_mem_map_iwahoriOne_iff.mpr hk)
    (fun _ hk ↦ hι.map_mem_map_iwahoriOne_iff.mpr hk) hg

end Valuation.IsEquiv
