/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Pullback
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateFunctor
import TauCeti.Data.Int.Cast.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous coordinate functors on topological $`K^0`

A continuous coordinate functor $`\Phi`, a {name}`TauCeti.CoordinateFunctor` from $`\Bbbk` to
$`\Bbbk'` whose bundle operation {name}`TauCeti.CoordinateFunctor.atlasFunctor` on variable-rank
atlases is additive preserves Whitney sums, so it descends to an additive homomorphism
$`\operatorname{kZeroMap}` from $`K^0(X; \Bbbk)` to $`K^0(X; \Bbbk')` with
$`\operatorname{kZeroMap}(\Phi, X)([E]) = [\Phi(E)]`
({forward}`TauCeti.CoordinateFunctor.kZeroMap_of`). It commutes with pullback along every continuous
map ({forward}`TauCeti.CoordinateFunctor.pullback_kZeroMap`). When $`\Phi` multiplies ranks by a
natural number $`c`, so does $`\operatorname{kZeroMap}(\Phi, X)`
({forward}`TauCeti.CoordinateFunctor.rankHom_kZeroMap`), and it sends the difference of trivial
bundles of locally constant rank $`r` to that of rank $`c \cdot r`
({forward}`TauCeti.CoordinateFunctor.kZeroMap_trivialHom`). Realification ($`c = 2`), conjugation
and complexification ($`c = 1`) are of this form. The base is an arbitrary topological space and
ranks need not be bounded.

## Main definitions

* {forward}`TauCeti.CoordinateFunctor.kZeroMap`: the additive map from $`K^0(X; \Bbbk)` to
  $`K^0(X; \Bbbk')` induced by $`\Phi`.

## Main results

* {forward}`TauCeti.CoordinateFunctor.kZeroMap_of`: the image of the class of a bundle.
* {forward}`TauCeti.CoordinateFunctor.rankHom_kZeroMap`,
  {forward}`TauCeti.CoordinateFunctor.kZeroMap_trivialHom` and
  {forward}`TauCeti.CoordinateFunctor.pullback_kZeroMap`: compatibility with rank, trivial bundles
  and pullback.

## References

* M. F. Atiyah, _K-Theory_, W. A. Benjamin (1967), §1.2 and §2.1, for bundle operations induced by
  continuous functors and the homomorphisms they induce on $`K(X)`.
-/

public section

namespace TauCeti.CoordinateFunctor

open CategoryTheory FiniteRankAtlas TopologicalKZero

universe u v w z

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {𝕜' : Type w} [NontriviallyNormedField 𝕜']
  (Φ : CoordinateFunctor 𝕜 𝕜') {X : Type u} {Y : Type z} [TopologicalSpace X] [TopologicalSpace Y]

section

variable [(Φ.atlasFunctor X).Additive]

variable (X) in
/-- *A coordinate functor on $`K^0`.* The additive homomorphism from $`K^0(X; \Bbbk)` to
$`K^0(X; \Bbbk')` sending the class of a bundle to the class of its image under the bundle operation
of {lean}`Φ`. -/
noncomputable def kZeroMap : TopologicalKZero 𝕜 X →+ TopologicalKZero 𝕜' X :=
  SplitK0.map (Φ.atlasFunctor X)

/-- {lean}`Φ.kZeroMap X` sends the class of a bundle to the class of its image under {lean}`Φ`. -/
@[simp]
theorem kZeroMap_of (A : FiniteRankAtlas 𝕜 X) :
    Φ.kZeroMap X (SplitK0.of A) = SplitK0.of (Φ.mapAtlas A) :=
  SplitK0.map_of _ A

/-- When {lean}`Φ` multiplies ranks by {lean}`c`, so does {lean}`Φ.kZeroMap X`. -/
theorem rankHom_kZeroMap (c : ℕ) (hΦ : ∀ n, Φ.rank n = c * n) (a : TopologicalKZero 𝕜 X) :
    rankHom 𝕜' X (Φ.kZeroMap X a) = c • rankHom 𝕜 X a := by
  induction a using SplitK0.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, smul_zero]
  | of A =>
    ext x
    simp only [kZeroMap_of, rankHom_of_apply, smul_apply, rank_mapAtlas_apply, hΦ]
    rw [nsmul_eq_mul, Nat.cast_mul]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | neg a ha => simp only [map_neg, ha, smul_neg]

/-- When {lean}`Φ` multiplies ranks by {lean}`c`, {lean}`Φ.kZeroMap X` sends the difference of
trivial bundles of locally constant rank {lean}`r` to the difference of trivial bundles of rank
$`c \cdot r`. -/
theorem kZeroMap_trivialHom (c : ℕ) (hΦ : ∀ n, Φ.rank n = c * n) (r : LocallyConstant X ℤ) :
    Φ.kZeroMap X (trivialHom 𝕜 X r) = trivialHom 𝕜' X (c • r) := by
  have h (s : LocallyConstant X ℤ) :
      Φ.kZeroMap X (SplitK0.of (trivial 𝕜 X (s.map Int.toNat))) =
        SplitK0.of (trivial 𝕜' X ((c • s).map Int.toNat)) := by
    rw [kZeroMap_of, SplitK0.of_congr (Φ.mapAtlasTrivialIso _), funext hΦ]
    congr 2
    ext x
    simp only [LocallyConstant.map_apply, Function.comp_apply, smul_apply]
    rw [nsmul_eq_mul, Int.toNat_natCast_mul]
  rw [trivialHom_apply, trivialHom_apply, map_sub, h, h, smul_neg]

end

/-- {lean}`Φ.kZeroMap` commutes with pullback along every continuous map. -/
@[simp]
theorem pullback_kZeroMap [(Φ.atlasFunctor X).Additive] [(Φ.atlasFunctor Y).Additive]
    (f : C(X, Y)) (a : TopologicalKZero 𝕜 Y) :
    pullback 𝕜' f (Φ.kZeroMap Y a) = Φ.kZeroMap X (pullback 𝕜 f a) := by
  induction a using SplitK0.induction_on with
  | zero => simp only [map_zero]
  | of A =>
    rw [kZeroMap_of, pullback_of, pullback_of, kZeroMap_of]
    exact SplitK0.of_congr (Φ.pullbackMapAtlasIso f A).symm
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

end TauCeti.CoordinateFunctor
