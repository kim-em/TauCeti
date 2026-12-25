/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Basic

import TauCeti.RingTheory.Valuation.Integers
import scripts.DocRoles

set_option doc.verso true

/-!
# Localization properties of the dominant diagonal torus

For a valuation $`v : \operatorname{Valuation}(R, \Gamma_0)` with multiplicatively Archimedean value
group $`\operatorname{MulArchimedean}(\Gamma_0^\times)` and a strictly dominant tuple
$`s : m \to R^x` ({name}`StrictMono` of $`i \mapsto v(s(i))`) on a finite partially ordered index
type $`m`, this file proves the asymptotic membership and localization properties of
$`\operatorname{dominantTorus}(m, v)`:

* {forward}`Valuation.eventually_pow_mul_mem_dominantTorus`: for every $`t : m \to R^x`,
  $`s^k \cdot t` eventually lies in {name}`TauCeti.dominantTorus` of $`m` and $`v`.
* {forward}`Valuation.dominantTorusAwayMap`: over a commutative ring $`R`, the inclusion of
  {name}`TauCeti.dominantTorus` (of $`m` and $`v`) into $`m \to R^\times`, a monoid homomorphism, is
  a localization map away from $`s`.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
  PBC): the source's lemma New.eventually_pow_mul_mem_dominantTorus in
  [src/Lib/LocalGL/Iwahori/ParahoricStructure.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Iwahori/ParahoricStructure.lean)
  and its lemma that a torus element times a power of a strictly dominant $`s` is dominant, in
  [src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Iwahori/SortedExponents.lean),
  generalized to $`\operatorname{MulArchimedean}(\Gamma_0^\times)`.
-/

public section

namespace Valuation

open Filter TauCeti

section DominantTorus

variable {m : Type*} [Finite m] [PartialOrder m] {R Γ₀ : Type*} [Ring R]
  [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀ˣ]

/-- If $`s : m \to R^x` has strictly increasing valuations on a finite partially ordered index type
{lean}`m` and $`\Gamma_0^x` is multiplicatively Archimedean, then for every $`t : m \to R^x` the
product $`s^k \cdot t` eventually lies in {lean}`TauCeti.dominantTorus m v`. -/
theorem eventually_pow_mul_mem_dominantTorus (v : Valuation R Γ₀) {s : m → Rˣ}
    (hs : StrictMono fun i ↦ v (s i : R)) (t : m → Rˣ) :
    ∀ᶠ k : ℕ in atTop, s ^ k * t ∈ dominantTorus m v := by
  filter_upwards [v.eventually_map_mul_pow_le_one hs fun i j ↦
      (t i : R) * ((t j)⁻¹ : Rˣ).val] with k hk
  rw [mem_dominantTorus_iff]
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hmul : v ((s ^ k * t) i : R) * (v ((s ^ k * t) j : R))⁻¹ ≤ 1 := by
      rw [← map_units_inv, ← map_mul]
      simpa only [Pi.mul_apply, Pi.pow_apply, _root_.mul_inv_rev, ← inv_pow, Units.val_mul,
        Units.val_pow_eq_pow_val, mul_assoc] using hk hlt
    rw [← div_eq_mul_inv, div_le_one₀ (pos_iff_ne_zero.mpr (((s ^ k * t) j).isUnit.map v).ne_zero)]
      at hmul
    exact hmul

end DominantTorus

section Localization

variable {m : Type*} [Finite m] [PartialOrder m] {R Γ₀ : Type*} [CommRing R]
  [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀ˣ]

/-- Over a commutative ring {lean}`R`, the inclusion {lean}`dominantTorus m v →* (m → Rˣ)` is a
localization map away from any strictly dominant element $`s : m \to R^x` when {lean}`m` is finite
and partially ordered and $`\Gamma_0^x` is multiplicatively Archimedean. In particular, every monoid
homomorphism out of {lean}`dominantTorus m v` sending {lean}`s` to a unit extends uniquely to
$`m \to R^x`. -/
noncomputable def dominantTorusAwayMap (v : Valuation R Γ₀) {s : m → Rˣ}
    (hs : StrictMono fun i ↦ v (s i : R)) :
    Submonoid.LocalizationMap.AwayMap
      (⟨s, (mem_dominantTorus_iff m v).mpr hs.monotone⟩ : dominantTorus m v) (m → Rˣ) :=
  (dominantTorus m v).subtype.toLocalizationMap (fun _ ↦ Group.isUnit _)
    (fun t ↦ by
      obtain ⟨k, hk⟩ := (v.eventually_pow_mul_mem_dominantTorus hs t).exists
      refine ⟨(⟨s ^ k * t, hk⟩,
        ⟨⟨s, (mem_dominantTorus_iff m v).mpr hs.monotone⟩ ^ k, k, rfl⟩), ?_⟩
      dsimp only [Submonoid.coe_subtype]
      rw [SubmonoidClass.coe_pow, mul_comm])
    (fun _ _ h ↦ ⟨1, Subtype.ext (by simpa using h)⟩)

@[simp]
theorem dominantTorusAwayMap_apply (v : Valuation R Γ₀) {s : m → Rˣ}
    (hs : StrictMono fun i ↦ v (s i : R)) (x : dominantTorus m v) :
    v.dominantTorusAwayMap hs x = x.val := by unfold dominantTorusAwayMap; rfl

end Localization

end Valuation
