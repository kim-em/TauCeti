/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateHom
public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback
public import TauCeti.Topology.VectorBundle.Core.Congr
public import TauCeti.Topology.VectorBundle.Core.LocallyConstant
import scripts.DocRoles

set_option doc.verso true

/-!
# Combining variable-rank bundle atlases stratum by stratum

A construction $`\operatorname{combine}` of finite-rank bundle cores over a common base, whose rank
is $`\operatorname{op}` of the ranks of its two inputs, extends to variable-rank bundle atlases $`A`
and $`D`: the Whitney sum ($`op = (\cdot + \cdot)`) and the tensor product
($`op = (\cdot \cdot \cdot)`) arise this way. The output cores may be over another field
$`\mathbb{k}'`, and $`\operatorname{combine}` may ignore one of its inputs: with $`D = A` and
$`\operatorname{op}(p, q) = \Phi.\operatorname{rank}(p)`, the bundle operation of a continuous
coordinate functor $`\Phi` on a single atlas arises this way too
({name (scope := "TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateFunctor")}`TauCeti.CoordinateFunctor.mapAtlas`).
The combined atlas has a locally constant rank $`r` with
$`r(x) = \operatorname{op}(\operatorname{rank}_A(x), \operatorname{rank}_D(x))`. On the stratum of
$`X` where $`r` takes the value $`n`, the ranks of $`A` and $`D` may still vary, but only between
clopen pieces, recorded by the locally constant map
{forward (full := TauCeti.FiniteRankAtlas.rankSplit)}`FiniteRankAtlas.rankSplit`. On the piece where
they are $`(p, q)`,
{forward (full := TauCeti.FiniteRankAtlas.combinePieceCore)}`FiniteRankAtlas.combinePieceCore`
applies $`\operatorname{combine}` to the pullbacks of the stratum cores
{name}`TauCeti.FiniteRankAtlas.stratumCore` of $`A` at $`p` and of $`D` at $`q` along the inclusion
{forward (full := TauCeti.FiniteRankAtlas.rankInclusion)}`FiniteRankAtlas.rankInclusion` of the
piece into the joint rank stratum
{name}`TauCeti.FiniteRankAtlas.StratumPair` of $`A`, $`D`, $`p`, $`q`, followed by its projections.
{forward (full := TauCeti.FiniteRankAtlas.combineStratumCore)}`FiniteRankAtlas.combineStratumCore`
transports the model of every piece to {forward_lean}`Fin n → 𝕜'` and glues the pieces by
{name}`IsLocallyConstant.pointIndexedVectorBundleCore`. Every point of the stratum is its own
preferred chart index
({forward (full := TauCeti.FiniteRankAtlas.indexAt_combineStratumCore)}`FiniteRankAtlas.indexAt_combineStratumCore`),
so these cores are the charts of a variable-rank atlas, and when
$`\operatorname{combine}` intersects chart domains, the chart domains of that atlas are
the intersections of those of $`A` and $`D`
({forward (full := TauCeti.FiniteRankAtlas.image_baseSet_combineStratumCore)}`FiniteRankAtlas.image_baseSet_combineStratumCore`).

## Main definitions

* {forward (full := TauCeti.FiniteRankAtlas.rankSplit)}`FiniteRankAtlas.rankSplit`: the pair of
  ranks of $`A` and $`D` on a stratum of $`r`.
* {forward (full := TauCeti.FiniteRankAtlas.rankInclusion)}`FiniteRankAtlas.rankInclusion`: the
  inclusion of a piece into a joint rank stratum.
* {forward (full := TauCeti.FiniteRankAtlas.combinePieceCore)}`FiniteRankAtlas.combinePieceCore`:
  the construction $`\operatorname{combine}` on the piece of a stratum where the pair of ranks is
  fixed.
* {forward (full := TauCeti.FiniteRankAtlas.combineStratumCore)}`FiniteRankAtlas.combineStratumCore`:
  the glued core on a stratum of $`r`.

## Main results

* {forward (full := TauCeti.FiniteRankAtlas.coordChange_combineStratumCore)}`FiniteRankAtlas.coordChange_combineStratumCore`:
  on a piece, the transitions of the glued core are those of $`\operatorname{combine}` of the
  pulled-back stratum cores, transported along {name}`finCongr`.
* {forward (full := TauCeti.FiniteRankAtlas.continuous_mk_combineStratumCore_iff)}`FiniteRankAtlas.continuous_mk_combineStratumCore_iff`:
  a map into the glued core is continuous if and only if it is continuous into
  $`\operatorname{combine}` of the pulled-back stratum cores on every piece.
* {forward (full := TauCeti.FiniteRankAtlas.baseSet_combineStratumCore)}`FiniteRankAtlas.baseSet_combineStratumCore`,
  {forward (full := TauCeti.FiniteRankAtlas.image_baseSet_combineStratumCore)}`FiniteRankAtlas.image_baseSet_combineStratumCore`:
  the chart domains of the glued core.

## References

* M. F. Atiyah, _K-Theory_, W. A. Benjamin (1967), §1.2.
-/

public section

open Bundle

namespace TauCeti.FiniteRankAtlas

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {𝕜' : Type w} [NontriviallyNormedField 𝕜']
  {X : Type u} [TopologicalSpace X] {op : ℕ → ℕ → ℕ} {A D : FiniteRankAtlas 𝕜 X}
  {r : LocallyConstant X ℕ}
  (hr : ∀ x, r x = op (A.rank x) (D.rank x))

/-- On the rank-{lean}`n` stratum of {lean}`r`, the pair of ranks of {lean}`A` and {lean}`D`, where
{lean}`r x = op (A.rank x) (D.rank x)`. -/
def rankSplit (n : ℕ) (x : {x : X // r x = n}) : {pq : ℕ × ℕ // op pq.1 pq.2 = n} :=
  ⟨(A.rank x.val, D.rank x.val), (hr x.val).symm.trans x.property⟩

/-- The pair {name}`FiniteRankAtlas.rankSplit` at a point is the pair of ranks of {lean}`A` and
{lean}`D` there. -/
@[simp] theorem coe_rankSplit (n : ℕ) (x : {x : X // r x = n}) :
    (rankSplit hr n x : ℕ × ℕ) = (A.rank x.val, D.rank x.val) := (rfl)

/-- The pair of ranks of {lean}`A` and {lean}`D` is locally constant on every stratum of {lean}`r`.
-/
theorem isLocallyConstant_rankSplit (n : ℕ) : IsLocallyConstant (rankSplit hr n) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  filter_upwards [((A.rank.isLocallyConstant.comp_continuous continuous_subtypeVal).prodMk
    (D.rank.isLocallyConstant.comp_continuous continuous_subtypeVal)).eventually_eq x] with y hy
  exact Subtype.ext hy

/-- The inclusion of the piece of the rank-{lean}`n` stratum of {lean}`r` where the ranks of
{lean}`A` and {lean}`D` are {lean}`pq` into the joint rank stratum
{lean}`StratumPair A D pq.val.1 pq.val.2`. -/
def rankInclusion (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n}) :
    C({x : {x : X // r x = n} // rankSplit hr n x = pq}, StratumPair A D pq.val.1 pq.val.2) :=
  ⟨fun x ↦ ⟨x.val.val,
      Prod.ext_iff.1 ((coe_rankSplit hr n x.val).symm.trans (congrArg Subtype.val x.property))⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩

/-- {name}`FiniteRankAtlas.rankInclusion` does not move the underlying point of {lean}`X`. -/
@[simp] theorem coe_rankInclusion_apply (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n})
    (x : {x : {x : X // r x = n} // rankSplit hr n x = pq}) :
    (rankInclusion hr n pq x : X) = x.val.val := (rfl)

variable (combine : ∀ {S : Type u} [TopologicalSpace S],
  FiniteRankBundleCore 𝕜 S → FiniteRankBundleCore 𝕜 S → FiniteRankBundleCore 𝕜' S)

/-- On the piece of the rank-{lean}`n` stratum of {lean}`r` where the ranks of {lean}`A` and
{lean}`D` are {lean}`pq`, the construction {name}`combine` applied to the pullbacks of the stratum
cores of {lean}`A` and {lean}`D` of these ranks. -/
def combinePieceCore (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n}) :
    FiniteRankBundleCore 𝕜' {x : {x : X // r x = n} // rankSplit hr n x = pq} :=
  combine
    ((A.stratumCore pq.val.1).pullback ((stratumPairFst A D _ _).comp (rankInclusion hr n pq)))
    ((D.stratumCore pq.val.2).pullback ((stratumPairSnd A D _ _).comp (rankInclusion hr n pq)))

/-- {name}`FiniteRankAtlas.combinePieceCore` is {name}`combine` applied to the pulled-back stratum
cores. -/
theorem combinePieceCore_def (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n}) :
    combinePieceCore hr combine n pq =
      combine
        ((A.stratumCore pq.val.1).pullback ((stratumPairFst A D _ _).comp (rankInclusion hr n pq)))
        ((D.stratumCore pq.val.2).pullback
          ((stratumPairSnd A D _ _).comp (rankInclusion hr n pq))) := (rfl)

/-- When {name}`combine` has rank {lean}`op` of the ranks of its inputs, every piece of the
rank-{lean}`n` stratum of {lean}`r` has rank {lean}`n`. -/
theorem rank_combinePieceCore
    (rank_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S),
      (combine P Q).rank = op P.rank Q.rank)
    (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n}) :
    (combinePieceCore hr combine n pq).rank = n :=
  (rank_combine _ _).trans pq.property

/-- The core of the combination of {lean}`A` and {lean}`D` on the rank-{lean}`n` stratum of
{lean}`r`: the pieces {name}`FiniteRankAtlas.combinePieceCore`, with their models transported to
{lean}`Fin n → 𝕜'`, glued along the locally constant pair of ranks. -/
noncomputable def combineStratumCore
    (rank_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S),
      (combine P Q).rank = op P.rank Q.rank)
    (n : ℕ) : VectorBundleCore 𝕜' {x : X // r x = n} (Fin n → 𝕜') {x : X // r x = n} :=
  (isLocallyConstant_rankSplit hr n).pointIndexedVectorBundleCore fun pq ↦
    (combinePieceCore hr combine n pq).core.congrModel
      (ContinuousLinearEquiv.piCongrLeft 𝕜' (fun _ : Fin n ↦ 𝕜')
        (finCongr (rank_combinePieceCore hr combine rank_combine n pq)))

/-- Every point of a stratum of {lean}`r` is its own preferred chart index in
{name}`FiniteRankAtlas.combineStratumCore`. -/
@[simp] theorem indexAt_combineStratumCore
    (rank_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S),
      (combine P Q).rank = op P.rank Q.rank)
    (n : ℕ) (x : {x : X // r x = n}) :
    (combineStratumCore hr combine rank_combine n).indexAt x = x :=
  (isLocallyConstant_rankSplit hr n).indexAt_pointIndexedVectorBundleCore _
    (fun pq y ↦ ((combinePieceCore hr combine n pq).core.indexAt_congrModel _ y).trans
      ((combinePieceCore hr combine n pq).indexAt_eq y)) x

/-- On the piece of the rank-{lean}`n` stratum of {lean}`r` where the ranks of {lean}`A` and
{lean}`D` are {lean}`pq`, the transitions of {name}`FiniteRankAtlas.combineStratumCore` are those of
{name}`combine` applied to the pulled-back stratum cores of {lean}`A` and {lean}`D`, transported to
{lean}`Fin n → 𝕜'` along {name}`finCongr`. -/
theorem coordChange_combineStratumCore
    (rank_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S),
      (combine P Q).rank = op P.rank Q.rank)
    (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n})
    (i j x : {x : {x : X // r x = n} // rankSplit hr n x = pq}) :
    (combineStratumCore hr combine rank_combine n).coordChange i.val j.val x.val =
      (ContinuousLinearEquiv.piCongrLeft 𝕜' (fun _ : Fin n ↦ 𝕜')
          (finCongr ((rank_combine _ _).trans pq.property))).arrowCongr
        (ContinuousLinearEquiv.piCongrLeft 𝕜' (fun _ : Fin n ↦ 𝕜')
          (finCongr ((rank_combine _ _).trans pq.property)))
        ((combine ((A.stratumCore pq.val.1).pullback
            ((stratumPairFst A D _ _).comp (rankInclusion hr n pq)))
          ((D.stratumCore pq.val.2).pullback
            ((stratumPairSnd A D _ _).comp (rankInclusion hr n pq)))).core.coordChange i j x) :=
  ((isLocallyConstant_rankSplit hr n).coordChange_pointIndexedVectorBundleCore_same _ pq i j
    x).trans (VectorBundleCore.coordChange_congrModel _ _ i j x)

/-- The chart domain at {lean}`x` of {name}`FiniteRankAtlas.combineStratumCore` is the image of the
chart domain at {lean}`x` of {name}`combine` applied to the pulled-back stratum cores of the piece
containing {lean}`x`. -/
theorem baseSet_combineStratumCore
    (rank_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S),
      (combine P Q).rank = op P.rank Q.rank)
    (n : ℕ) (x : {x : X // r x = n}) :
    (combineStratumCore hr combine rank_combine n).baseSet x =
      Subtype.val '' (combine
        ((A.stratumCore (rankSplit hr n x).val.1).pullback
          ((stratumPairFst A D _ _).comp (rankInclusion hr n (rankSplit hr n x))))
        ((D.stratumCore (rankSplit hr n x).val.2).pullback
          ((stratumPairSnd A D _ _).comp (rankInclusion hr n (rankSplit hr n x))))).core.baseSet
        ⟨x, rfl⟩ :=
  ((isLocallyConstant_rankSplit hr n).baseSet_pointIndexedVectorBundleCore _ x).trans
    (congrArg (Subtype.val '' ·) (VectorBundleCore.baseSet_congrModel _ _ _))

/-- *Chart domains of a glued core.* When {name}`combine` intersects chart domains, the chart domain
of {name}`FiniteRankAtlas.combineStratumCore` at {lean}`z`, viewed in {lean}`X`, is the intersection
of the chart domains of {lean}`A` and {lean}`D` at {lean}`z`. -/
theorem image_baseSet_combineStratumCore
    (rank_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S),
      (combine P Q).rank = op P.rank Q.rank)
    (baseSet_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S)
      (i : S), (combine P Q).core.baseSet i = P.core.baseSet i ∩ Q.core.baseSet i) (z : X) :
    Subtype.val '' (combineStratumCore hr combine rank_combine (r z)).baseSet ⟨z, rfl⟩ =
      A.chartBaseSet z ∩ D.chartBaseSet z := by
  ext x
  simp only [baseSet_combineStratumCore, baseSet_combine, Set.mem_image, Set.mem_inter_iff,
    FiniteRankBundleCore.mem_baseSet_pullback, ContinuousMap.comp_apply, stratumPairFst_apply,
    stratumPairSnd_apply, core_stratumCore, mem_chartBaseSet_iff]
  constructor
  · rintro ⟨_, ⟨⟨⟨y, hy⟩, hpq⟩, ⟨hA, hD⟩, rfl⟩, rfl⟩
    exact ⟨⟨_, hA⟩, ⟨_, hD⟩⟩
  · rintro ⟨⟨hA, hmA⟩, ⟨hD, hmD⟩⟩
    have hx : r x = r z := by rw [hr x, hA, hD, hr z]
    exact ⟨⟨x, hx⟩, ⟨⟨⟨x, hx⟩, Subtype.ext (Prod.ext hA hD)⟩, ⟨hmA, hmD⟩, rfl⟩, rfl⟩

/-- *Continuity into a glued stratum core.* Over a continuous map {lean}`b` into the rank-{lean}`n`
stratum of {lean}`r`, a map into the total space of {name}`FiniteRankAtlas.combineStratumCore` is
continuous if and only if, over the preimage of every piece, the map into the total space of
{name}`combine` applied to the pulled-back stratum cores, with coordinates transported back along
{name}`finCongr`, is continuous. -/
theorem continuous_mk_combineStratumCore_iff {Y : Type*} [TopologicalSpace Y]
    (rank_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S),
      (combine P Q).rank = op P.rank Q.rank)
    (n : ℕ) {b : Y → {x : X // r x = n}} (hb : Continuous b) (s : Y → Fin n → 𝕜') :
    Continuous (fun y ↦
        (⟨b y, s y⟩ : (combineStratumCore hr combine rank_combine n).TotalSpace)) ↔
      ∀ pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n},
        Continuous (fun y : {y : Y // rankSplit hr n (b y) = pq} ↦
          (⟨⟨b y.val, y.property⟩, (ContinuousLinearEquiv.piCongrLeft 𝕜' (fun _ : Fin n ↦ 𝕜')
              (finCongr ((rank_combine _ _).trans pq.property))).symm (s y.val)⟩ :
            (combine ((A.stratumCore pq.val.1).pullback
                ((stratumPairFst A D _ _).comp (rankInclusion hr n pq)))
              ((D.stratumCore pq.val.2).pullback
                ((stratumPairSnd A D _ _).comp (rankInclusion hr n pq)))).core.TotalSpace)) :=
  ((isLocallyConstant_rankSplit hr n).continuous_mk_pointIndexedVectorBundleCore_iff _ hb s).trans
    (forall_congr' fun _ ↦ VectorBundleCore.continuous_mk_congrModel_iff _ _)

end TauCeti.FiniteRankAtlas
