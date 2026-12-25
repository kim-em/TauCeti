/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GramSize.Near
public import TauCeti.LinearAlgebra.Matrix.GramSize.StableProducts
import scripts.DocRoles

set_option doc.verso true

/-!
# Heads give shallow units among the stable products

Let $`S` be a size for the split form $`J` = {forward_lean}`TauCeti.splitGram ϱ T`, where $`T` is
invertible, with frame vectors $`e_b` along the flag {name}`TauCeti.GramSize.splitFrameVec`, let
$`K` be a set of isometries of size $`1`, and let $`w_p` =
{forward_lean}`TauCeti.splitWeylElement j p T` be the Weyl element of the first $`j` hyperbolic
pairs with parameters $`p`, and let $`Q_j` be the group
$`\operatorname{partialUnitriangularSubgroup}(\varrho, T, j)`. A point $`z` is near at $`j` if
$`\xi z \in K` for some $`\xi \in Q_j` ({name}`TauCeti.IsFloorNear`). For a set $`C` of close pairs,
$`\mathfrak{d}_a(x, y)` is the set {name}`TauCeti.stableProducts` $`(J, e, C, a, x, y)`.

## Main results

* {forward}`TauCeti.GramSize.IsHead.mem_stableProducts_of_isFloorNear`: if $`p`, $`q` are heads of
  length $`j` and $`x`, $`x y`, $`w_p^{-1} x`, $`w_q^{-1} x y` are near at $`j`, then for $`a < j`
  every $`c` such that multiplication by $`c` maps pairs of vectors of size $`8\varrho + 7` into
  $`C` lies in $`\mathfrak{d}_a(x, y)`. The proof reads the dual frame vectors at $`x` and $`x y`
  with {name}`TauCeti.GramSize.IsHead.lengthLeAt_eStar_of_isFloorNear`
  ({module}`TauCeti.LinearAlgebra.Matrix.GramSize.Near`).
* {forward}`TauCeti.GramSize.IsHead.exists_unit_mem_stableProducts_of_isFloorNear`: if moreover for
  every $`i` some unit $`c` with $`c^{-1}` of size $`i + 2` maps pairs of vectors of size $`i` into
  $`C`, then for $`a < j` the set $`\mathfrak{d}_a(x, y)` contains a unit whose inverse has size
  $`10n`, $`n = \varrho + 1`.

## Provenance

These statements follow the Lean project grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC) at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], file
[grh/src/New/Spanning/Frames/Depth.lean][Depth]
(the source's lemma on units in the stable products of heads). There the set $`K`, the close pairs
and the scaling of close pairs come from a gauge of a place datum, the last under the hypothesis
that the inverse of the level has size $`1`; here $`K` is an arbitrary set of isometries of size
$`1`, and the scaling of close pairs is a hypothesis.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Depth]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/Depth.lean
-/

public section

open Matrix

namespace TauCeti.GramSize

variable {A : Type*} [CommRing A] [StarRing A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {S : GramSize (splitGram ϱ T)}
  {K : Set (unitaryGroupOf (splitGram ϱ T))} {j : ℕ} {p q : ℕ → Aˣ}

/-- The matrix of an element of the split unitary group. -/
local notation "⟪" x "⟫" =>
  (((x : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A)

/-- *Over two heads, scaled duals are stable.* Let {lean}`T` be invertible, let the elements of
{lean}`K` have size $`1`, let {lean}`p`, {lean}`q` be heads of length {lean}`j`, and let {lean}`x`,
$`x y`, $`w_p^{-1} x` and $`w_q^{-1} x y` be near at {lean}`j`. If multiplication by {lean}`c` maps
every pair of vectors of size $`8\varrho + 7` into the close pairs, then
$`c \in \mathfrak{d}_a(x, y)` for every $`a < j`. -/
theorem IsHead.mem_stableProducts_of_isFloorNear (hT : IsUnit T)
    (hK : ∀ y ∈ K, ⟪y⟫ ∈ S.matsOfSize 1) (hp : S.IsHead j p) (hq : S.IsHead j q)
    {x y : unitaryGroupOf (splitGram ϱ T)} (hx : IsFloorNear K j x)
    (hxy : IsFloorNear K j (x * y))
    (hxp : IsFloorNear K j ((splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * x))
    (hxyq : IsFloorNear K j ((splitWeylElement j (fun a : Fin ϱ ↦ q a) T)⁻¹ * (x * y)))
    {a : Fin ϱ} (ha : (a : ℕ) < j) {C : Set ((BesselIndex ϱ κ → A) × (BesselIndex ϱ κ → A))}
    {c : A} (hcC : ∀ ω₁ ∈ S.vecsOfSize (8 * ϱ + 7), ∀ ω₂ ∈ S.vecsOfSize (8 * ϱ + 7),
      (c • ω₁, c • ω₂) ∈ C) :
    c ∈ stableProducts (splitGram ϱ T) (splitFrameVec A ϱ κ) C a x y := by
  refine mem_stableProducts_of_lengthLeAt (fun b hb ↦ ?_) ?_
    (hp.lengthLeAt_eStar_of_isFloorNear hT hK hx hxp ha)
    (hq.lengthLeAt_eStar_of_isFloorNear hT hK hxy hxyq ha) hcC
  · rw [star_splitFrameVec_dotProduct_splitGram_mulVec (hb.trans a.is_lt)]
    simp [Fin.ext_iff, hb.ne]
  · rw [star_splitFrameVec_dotProduct_splitGram_mulVec a.is_lt]
    simp

/-- *Heads keep the first frame vectors shallow.* Let {lean}`T` be invertible, let the elements of
{lean}`K` have size $`1`, let {lean}`p`, {lean}`q` be heads of length {lean}`j`, and let {lean}`x`,
$`x y`, $`w_p^{-1} x` and $`w_q^{-1} x y` be near at {lean}`j`. If for every $`i` some unit $`c`
with $`c^{-1}` of size $`i + 2` maps every pair of vectors of size $`i` into the close pairs, then
for $`a < j` the set $`\mathfrak{d}_a(x, y)` contains a unit whose inverse has size
$`10 (\varrho + 1)`.
-/
theorem IsHead.exists_unit_mem_stableProducts_of_isFloorNear (hT : IsUnit T)
    (hK : ∀ y ∈ K, ⟪y⟫ ∈ S.matsOfSize 1) (hp : S.IsHead j p) (hq : S.IsHead j q)
    {x y : unitaryGroupOf (splitGram ϱ T)} (hx : IsFloorNear K j x)
    (hxy : IsFloorNear K j (x * y))
    (hxp : IsFloorNear K j ((splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * x))
    (hxyq : IsFloorNear K j ((splitWeylElement j (fun a : Fin ϱ ↦ q a) T)⁻¹ * (x * y)))
    {a : Fin ϱ} (ha : (a : ℕ) < j) {C : Set ((BesselIndex ϱ κ → A) × (BesselIndex ϱ κ → A))}
    (hC : ∀ i, ∃ c : Aˣ, ((c⁻¹ : Aˣ) : A) ∈ S.ofSize (i + 2) ∧
      ∀ ω₁ ∈ S.vecsOfSize i, ∀ ω₂ ∈ S.vecsOfSize i, ((c : A) • ω₁, (c : A) • ω₂) ∈ C) :
    ∃ c : Aˣ, (c : A) ∈ stableProducts (splitGram ϱ T) (splitFrameVec A ϱ κ) C a x y ∧
      ((c⁻¹ : Aˣ) : A) ∈ S.ofSize (10 * (ϱ + 1)) := by
  obtain ⟨c, hc, hcC⟩ := hC (8 * ϱ + 7)
  exact ⟨c, hp.mem_stableProducts_of_isFloorNear hT hK hq hx hxy hxp hxyq ha hcC,
    S.mem_of_le hc (by omega)⟩

end TauCeti.GramSize
