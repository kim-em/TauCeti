/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Delayed
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative CW approximation

Let $`f : Z \longrightarrow X` be a map out of a Hausdorff space $`Z`, and $`z` a point of $`Z`.
Attaching cells to $`Z` dimension by dimension extends $`f` to a weak homotopy equivalence when $`Z`
and $`X` are path-connected (Hatcher, Proposition 4.13 and Example 4.14, where the cells are
attached to a CW approximation of a subspace). This file builds the resulting space
{forward_lean}`TauCeti.relCWApproximation f z`, a relative CW complex over $`Z`
({forward}`TauCeti.relCWApproximationRelativeCWComplex`), with the inclusion
{forward_lean}`TauCeti.relCWApproximationIncl f z` of $`Z` and the extension
{forward_lean}`TauCeti.relCWApproximationMap f z` of $`f`. The tower of stages is:

* stage $`0` is $`Z` itself, and no $`0`-cells are attached;
* stage $`1` attaches a circle at $`z` for every loop of $`X` at $`f(z)`, sent onto that loop, so
  that the map is surjective on $`\pi_1`;
* stage $`n + 1`, for $`n \ge 1`, is the inductive step {name}`TauCeti.cwApproximationStep` applied
  to stage $`n`: it attaches $`(n + 1)`-cells killing the kernel of the map on $`\pi_n`, and
  $`(n + 1)`-spheres sent onto representatives of every class of $`\pi_{n+1}(X, f z)`.

Thus {forward}`TopCat.Hom.cwApproximationCircleMap` gives the initial map for
{name}`TopCat.Hom.delayedCWStage` starting in degree one.

Let $`k \ge 1`. The stage carrying the cells of dimension at most $`k + 1` maps onto $`\pi_k` of the
colimit (Hatcher, Corollary 4.12), and its map to $`X` is bijective on $`\pi_k` by the inductive
step. So the extension of $`f` is bijective on $`\pi_k` at the image of $`z`
({forward}`TauCeti.bijective_homotopyGroupMap_relCWApproximationMap`). No $`0`-cells are attached,
so the colimit is path-connected when $`Z` is, and then the extension is a weak homotopy equivalence
as soon as $`X` is path-connected
({forward}`TauCeti.isWeakHomotopyEquivalence_relCWApproximationMap`).

The CW approximation of a path-connected space
({name (scope := "TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic")}`TauCeti.cwApproximation`)
is the case of the inclusion of a single point, and the CW approximation of a pair
({name (scope := "TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic")}`TauCeti.exists_relativeCWComplex_cwApproximation_pair`)
is the case of a CW approximation of a subspace followed by its inclusion.

## Main definitions

* {forward_lean}`TopCat.Hom.cwApproximationCircleMap f z`: the extension of $`f` across the circles
  at $`z`.
* {forward_lean}`TauCeti.relCWApproximationStage f z m`: stage $`m + 1` of the tower, with its base
  point and its map to $`X`.
* {forward_lean}`TauCeti.relCWApproximationTower f z`: the tower, as a functor from $`\mathbb{N}` to
  {name}`TopCat`, starting with $`Z` twice.
* {forward_lean}`TauCeti.relCWApproximation f z`: its colimit, with the inclusion
  {forward_lean}`TauCeti.relCWApproximationIncl f z` of $`Z` and the map
  {forward_lean}`TauCeti.relCWApproximationMap f z` to $`X`.
* {forward_lean}`TauCeti.relCWApproximationRelativeCWComplex f z`: the categorical relative CW
  structure of the inclusion of $`Z`.
* {forward}`TauCeti.relCWApproximationHomotopyGroupMulEquiv` applied to $`f`, $`z` and $`j`: for
  Hausdorff $`Z` and $`j \ge 1`, the isomorphism of $`\pi_j` of the colimit at the image of $`z`
  with $`\pi_j(X, f z)` induced by the map to $`X`.

## Main results

* {forward}`TauCeti.relCWApproximationIncl_comp_relCWApproximationMap`: the map to $`X` extends
  $`f`.
* {forward}`TauCeti.bijective_homotopyGroupMap_relCWApproximationMap`: for Hausdorff $`Z`, the map
  to $`X` is bijective on $`\pi_k` for $`k \ge 1` at the image of $`z`.
* {forward}`TauCeti.isWeakHomotopyEquivalence_relCWApproximationMap`: for Hausdorff, path-connected
  $`Z` and path-connected $`X`, the map to $`X` is a weak homotopy equivalence.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Proposition 4.13 (CW approximation), Example 4.14 (CW approximation of pairs) and
  Corollary 4.12.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Topology HomotopicalAlgebra
open scoped Topology.Homotopy unitInterval

namespace TauCeti

/-- The attaching maps of the circles of CW approximation: the constant map at the point {lean}`y`,
once for every loop of {lean}`X` at the image of {lean}`y` under {lean}`g`. -/
@[expose] def cwApproximationCircleAttachingMap (X : TopCat.{u}) {Y : TopCat.{u}} (g : Y ⟶ X)
    (y : Y) : Ω^ (Fin 1) X (g y) → (TopCat.diskBoundary.{u} 1 ⟶ Y) :=
  fun _ ↦ TopCat.ofHom (ContinuousMap.const _ y)

variable {Z X : TopCat.{u}} (f : Z ⟶ X) (z : Z)

/-- Extend {lean}`f` over the circles attached at {lean}`z`, sending each circle along its indexing
loop. -/
abbrev _root_.TopCat.Hom.cwApproximationCircleMap :
    cellAttachment (cwApproximationCircleAttachingMap X f z) ⟶ X :=
  cellAttachmentLift _ f GenLoop.diskMap
    fun γ ↦ (GenLoop.diskBoundaryInclusion_comp_diskMap γ).symm

/-- The stages of the tower of the relative CW approximation of $`f : Z \longrightarrow X` built
from {lean}`z`, each with a base point and a map to {lean}`X`.
{forward_lean}`relCWApproximationStage f z m` is stage $`m + 1` of the tower, which starts with
{lean}`Z`:

* stage $`1` attaches a circle at {lean}`z` for every loop of {lean}`X` at {lean}`f z`, sent onto
  that loop;
* stage $`n + 1` is {name}`TauCeti.cwApproximationStep` applied to stage $`n`, for $`n \ge 1`.

The body is exposed so that each stage is a cell attachment to the previous one by definition. -/
@[expose] def relCWApproximationStage : ℕ → Σ Y : TopCat.{u}, Y × (Y ⟶ X) :=
  (f.cwApproximationCircleMap z).delayedCWStage (cellAttachmentIncl _ z) 1

/-- The inclusion of {lean}`Z` into the first stage of the tower, which attaches circles. -/
abbrev relCWApproximationStageZeroIncl : Z ⟶ (relCWApproximationStage f z 0).1 :=
  cellAttachmentIncl (cwApproximationCircleAttachingMap X f z)

/-- The inclusion of each stage of the tower into the next. -/
abbrev relCWApproximationStageIncl (m : ℕ) :
    (relCWApproximationStage f z m).1 ⟶ (relCWApproximationStage f z (m + 1)).1 :=
  (f.cwApproximationCircleMap z).delayedCWStageIncl (relCWApproximationStageZeroIncl f z z) 1 m

/-- The base point of the first stage is the image of {lean}`z`. -/
@[simp]
lemma relCWApproximationStageZeroIncl_apply :
    relCWApproximationStageZeroIncl f z z = (relCWApproximationStage f z 0).2.1 :=
  (rfl)

/-- The inclusion of each stage into the next preserves the base points. -/
@[simp]
lemma relCWApproximationStageIncl_basepoint (m : ℕ) :
    relCWApproximationStageIncl f z m (relCWApproximationStage f z m).2.1 =
      (relCWApproximationStage f z (m + 1)).2.1 :=
  (f.cwApproximationCircleMap z).delayedCWStageIncl_basepoint _ 1 m

/-- The map of the first stage to {lean}`X` extends {lean}`f`. -/
@[reassoc (attr := simp)]
lemma relCWApproximationStageZeroIncl_comp :
    relCWApproximationStageZeroIncl f z ≫ (relCWApproximationStage f z 0).2.2 = f :=
  cellAttachmentIncl_lift _ _ _ _

/-- The map of each stage to {lean}`X` extends the map of the previous stage. -/
@[reassoc (attr := simp)]
lemma relCWApproximationStageIncl_comp (m : ℕ) :
    relCWApproximationStageIncl f z m ≫ (relCWApproximationStage f z (m + 1)).2.2 =
      (relCWApproximationStage f z m).2.2 :=
  (f.cwApproximationCircleMap z).delayedCWStageIncl_comp _ 1 m

/-- The map of each stage to {lean}`X` sends the base point of the stage to {lean}`f z`. -/
@[simp]
lemma relCWApproximationStage_map_basepoint (m : ℕ) :
    (relCWApproximationStage f z m).2.2 (relCWApproximationStage f z m).2.1 = f z :=
  ((f.cwApproximationCircleMap z).delayedCWStage_map_basepoint _ 1 m).trans
    (ConcreteCategory.congr_hom (relCWApproximationStageZeroIncl_comp f z) z)

/-- Every stage of the tower over a Hausdorff space is Hausdorff. -/
instance instT2SpaceRelCWApproximationStage [T2Space Z] (m : ℕ) :
    T2Space (relCWApproximationStage f z m).1 :=
  (f.cwApproximationCircleMap z).instT2SpaceDelayedCWStage _ 1 m

/-- The tower of the relative CW approximation of {lean}`f` built from {lean}`z`, as a functor
{lean}`ℕ ⥤ TopCat`: {lean}`Z` twice, followed by the stages
{lean}`TauCeti.relCWApproximationStage f z` and their inclusions. Its object $`m + 2` is stage
$`m + 1`. Step $`m` of the tower attaches $`m`-cells, and step $`0` attaches none. The body is
exposed so that its objects are {lean}`Z` and the stages by definition. -/
@[expose] def relCWApproximationTower : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := fun | 0 => Z | 1 => Z | m + 2 => (relCWApproximationStage f z m).1)
    fun
    | 0 => 𝟙 Z
    | 1 => relCWApproximationStageZeroIncl f z
    | m + 2 => relCWApproximationStageIncl f z m

/-- The step from {lean}`Z` to {lean}`Z` at the start of the tower is the identity. -/
@[simp]
lemma relCWApproximationTower_map_homOfLE_zero :
    (relCWApproximationTower f z).map (homOfLE (Order.le_succ 0)) = 𝟙 Z :=
  Functor.ofSequence_map_homOfLE_succ _ 0

/-- The step from {lean}`Z` to the first stage of the tower is the inclusion of {lean}`Z`. -/
@[simp]
lemma relCWApproximationTower_map_homOfLE_one :
    (relCWApproximationTower f z).map (homOfLE (Order.le_succ 1)) =
      relCWApproximationStageZeroIncl f z :=
  Functor.ofSequence_map_homOfLE_succ _ 1

/-- The step from stage $`m + 1` to stage $`m + 2` of the tower is the inclusion of the stages. -/
@[simp]
lemma relCWApproximationTower_map_homOfLE_succ (m : ℕ) :
    (relCWApproximationTower f z).map (homOfLE (Order.le_succ (m + 2))) =
      relCWApproximationStageIncl f z m :=
  Functor.ofSequence_map_homOfLE_succ _ (m + 2)

/-- The relative CW approximation of $`f : Z \longrightarrow X` built from {lean}`z`: the colimit of
the tower {lean}`TauCeti.relCWApproximationTower f z`. The body is exposed so that the colimit
inclusions of the stages are maps into this space by definition. -/
@[expose] def relCWApproximation : TopCat.{u} :=
  colimit (relCWApproximationTower f z)

/-- The inclusion of {lean}`Z` into its relative CW approximation. -/
def relCWApproximationIncl : Z ⟶ relCWApproximation f z :=
  colimit.ι (relCWApproximationTower f z) 0

/-- The colimit inclusion of the second copy of {lean}`Z` in the tower is the inclusion of
{lean}`Z`. -/
@[simp]
lemma colimit_ι_relCWApproximationTower_one :
    colimit.ι (relCWApproximationTower f z) 1 = relCWApproximationIncl f z := by
  -- The colimit relation for the identity step from `Z` to `Z`. Its indices (`Order.succ 0`) and
  -- objects (`Z`) agree with the goal's only up to unfolding, so it is rewritten in place and
  -- then closed by `exact`.
  have h := colimit.w (relCWApproximationTower f z) (homOfLE (Order.le_succ 0))
  rw [relCWApproximationTower_map_homOfLE_zero] at h
  exact (Category.id_comp _).symm.trans h

/-- The inclusion of {lean}`Z` factors through the first stage of the tower. -/
@[simp, reassoc]
lemma relCWApproximationStageZeroIncl_comp_colimit_ι :
    relCWApproximationStageZeroIncl f z ≫ colimit.ι (relCWApproximationTower f z) 2 =
      relCWApproximationIncl f z := by
  -- The colimit relation for the step from `Z` to the first stage, as in the previous lemma.
  have h := colimit.w (relCWApproximationTower f z) (homOfLE (Order.le_succ 1))
  rw [relCWApproximationTower_map_homOfLE_one, colimit_ι_relCWApproximationTower_one] at h
  exact h

/-- The maps of the tower to {lean}`X`. -/
private def towerToX : (m : ℕ) → ((relCWApproximationTower f z).obj m ⟶ X)
  | 0 => f
  | 1 => f
  | m + 2 => (relCWApproximationStage f z m).2.2

/-- The maps of the tower to {lean}`X`, as a cocone on the tower. -/
private def towerCocone : Cocone (relCWApproximationTower f z) where
  pt := X
  ι := NatTrans.ofSequence (towerToX f z) fun m ↦ by
    -- `Order.succ m` is `m + 1` on `ℕ`, so the tower lemmas apply up to unfolding.
    match m with
    | 0 =>
      refine (congrArg (· ≫ towerToX f z 1) (relCWApproximationTower_map_homOfLE_zero f z)).trans ?_
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    | 1 =>
      refine (congrArg (· ≫ towerToX f z 2) (relCWApproximationTower_map_homOfLE_one f z)).trans ?_
      exact (relCWApproximationStageZeroIncl_comp f z).trans (Category.comp_id _).symm
    | m + 2 =>
      refine (congrArg (· ≫ towerToX f z (m + 3))
        (relCWApproximationTower_map_homOfLE_succ f z m)).trans ?_
      exact (relCWApproximationStageIncl_comp f z m).trans (Category.comp_id _).symm

/-- The map from the relative CW approximation of {lean}`f` to {lean}`X`, induced by the maps of the
stages. It extends {lean}`f` ({forward}`TauCeti.relCWApproximationIncl_comp_relCWApproximationMap`).
-/
def relCWApproximationMap : relCWApproximation f z ⟶ X :=
  colimit.desc _ (towerCocone f z)

/-- On each stage, the map {lean}`TauCeti.relCWApproximationMap f z` is the map of the stage. -/
@[simp, reassoc]
lemma colimit_ι_relCWApproximationMap (m : ℕ) :
    colimit.ι (relCWApproximationTower f z) (m + 2) ≫ relCWApproximationMap f z =
      (relCWApproximationStage f z m).2.2 :=
  colimit.ι_desc (towerCocone f z) (m + 2)

/-- *The relative CW approximation extends {lean}`f`.* -/
@[reassoc (attr := simp)]
theorem relCWApproximationIncl_comp_relCWApproximationMap :
    relCWApproximationIncl f z ≫ relCWApproximationMap f z = f :=
  colimit.ι_desc (towerCocone f z) 0

/-- The map {lean}`TauCeti.relCWApproximationMap f z` agrees with {lean}`f` on the points of
{lean}`Z`. -/
@[simp]
theorem relCWApproximationMap_relCWApproximationIncl_apply (w : Z) :
    relCWApproximationMap f z (relCWApproximationIncl f z w) = f w :=
  ConcreteCategory.congr_hom (relCWApproximationIncl_comp_relCWApproximationMap f z) w

/-- The first step of the tower, from {lean}`Z` to {lean}`Z`, is an isomorphism. -/
private instance isIso_relCWApproximationTower_map_zero :
    IsIso ((relCWApproximationTower f z).map (homOfLE (Order.le_succ 0))) := by
  rw [relCWApproximationTower_map_homOfLE_zero]
  exact IsIso.id Z

/-- Step {lean}`m` of the tower attaches {lean}`m`-cells: none for $`m = 0`, circles for $`m = 1`,
and the cells of the inductive step afterwards. -/
private def towerAttachCells : (m : ℕ) →
    AttachCells.{u} (TopCat.RelativeCWComplex.basicCell m)
      ((relCWApproximationTower f z).map (homOfLE (Order.le_succ m)))
  | 0 => AttachCells.ofIsIso _ _
  | 1 => (cellAttachmentAttachCells _).ofArrowIso
      (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
        rw [relCWApproximationTower_map_homOfLE_one]
        exact (Category.id_comp _).trans (Category.comp_id _).symm))
  | k + 2 => (cellAttachmentAttachCells _).ofArrowIso
      (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
        rw [relCWApproximationTower_map_homOfLE_succ]
        exact (Category.id_comp _).trans (Category.comp_id _).symm))

/-- *The relative CW approximation is a relative CW complex* over {lean}`Z`, in Mathlib's
categorical sense: step $`m` of its tower attaches $`m`-cells to the previous stage. -/
def relCWApproximationRelativeCWComplex :
    TopCat.RelativeCWComplex (relCWApproximationIncl f z) where
  F := relCWApproximationTower f z
  isoBot := Iso.refl _
  incl := (colimit.cocone (relCWApproximationTower f z)).ι
  isColimit := colimit.isColimit _
  fac := Category.id_comp _
  attachCells m _ := towerAttachCells f z m

/-- The relative CW approximation attaches no $`0`-cells. -/
instance isEmpty_relCWApproximationRelativeCWComplex_attachCells_zero :
    IsEmpty ((relCWApproximationRelativeCWComplex f z).attachCells 0 (not_isMax 0)).ι :=
  -- By definition, step `0` of the structure is `towerAttachCells f z 0`, which is
  -- `AttachCells.ofIsIso`: it attaches no cells, since the first step of the tower is an identity.
  inferInstanceAs (IsEmpty (AttachCells.ofIsIso (TopCat.RelativeCWComplex.basicCell 0)
    ((relCWApproximationTower f z).map (homOfLE (Order.le_succ 0)))).ι)

/-- The relative CW approximation of a map out of a Hausdorff space is Hausdorff. -/
instance instT2SpaceRelCWApproximation [T2Space Z] : T2Space (relCWApproximation f z) :=
  (relCWApproximationRelativeCWComplex f z).t2Space

/-- *The relative CW approximation of a map out of a path-connected Hausdorff space is
path-connected*: no $`0`-cells are attached. -/
instance instPathConnectedSpaceRelCWApproximation [T2Space Z] [PathConnectedSpace Z] :
    PathConnectedSpace (relCWApproximation f z) :=
  (relCWApproximationRelativeCWComplex f z).pathConnectedSpace inferInstance

/-- The base point of each stage goes to the image of {lean}`z` in the relative CW approximation. -/
@[simp]
lemma colimit_ι_relCWApproximationStage_basepoint (m : ℕ) :
    colimit.ι (relCWApproximationTower f z) (m + 2) (relCWApproximationStage f z m).2.1 =
      relCWApproximationIncl f z z := by
  induction m with
  | zero => exact ConcreteCategory.congr_hom (relCWApproximationStageZeroIncl_comp_colimit_ι f z) z
  | succ m ih =>
    have h := colimit.w_apply (F := relCWApproximationTower f z) (homOfLE (Order.le_succ (m + 2)))
      (relCWApproximationStage f z m).2.1
    rw [relCWApproximationTower_map_homOfLE_succ] at h
    exact h.trans ih

/-- Stage $`k + 1` of the tower maps onto $`\pi_{k+1}(X)`: stage $`1` by its circles, and stage
$`k + 2` by its spheres. Here {lean}`b` is the image of the base point of the stage, that is
{lean}`f z` ({name}`TauCeti.relCWApproximationStage_map_basepoint`), under any name, passed through
{lean}`h`. -/
theorem surjective_homotopyGroupMap_relCWApproximationStage (k : ℕ) {b : X}
    (h : (relCWApproximationStage f z k).2.2 (relCWApproximationStage f z k).2.1 = b) :
    Function.Surjective
      (HomotopyGroup.map (N := Fin (k + 1)) (relCWApproximationStage f z k).2.2.hom h) := by
  rw [Nat.add_comm k 1]
  refine (HomotopyGroup.surjective_map_congr rfl rfl h).1
    ((f.cwApproximationCircleMap z).surjective_homotopyGroupMap_delayedCWStage
      (relCWApproximationStageZeroIncl f z z) 1 k fun _ ↦ ?_)
  -- Each loop of `X` lifts to its circle at the first stage.
  refine (HomotopyGroup.surjective_map_congr rfl
    (relCWApproximationStage_map_basepoint f z 0) rfl).1 ?_
  exact Quotient.ind fun γ ↦ mk_mem_range_homotopyGroupMap_of_cellAttachmentCell_comp _ rfl _ _ γ
    (cellAttachmentCell_lift _ _ _ _ γ)

/-- Stage $`k + 2` of the tower still maps onto $`\pi_{k+1}(X)`, since its map extends that of stage
$`k + 1`. -/
theorem surjective_homotopyGroupMap_relCWApproximationStage_succ (k : ℕ) {b : X}
    (h : (relCWApproximationStage f z (k + 1)).2.2 (relCWApproximationStage f z (k + 1)).2.1 = b) :
    Function.Surjective
      (HomotopyGroup.map (N := Fin (k + 1)) (relCWApproximationStage f z (k + 1)).2.2.hom h) := by
  have h' : (relCWApproximationStage f z k).2.2 (relCWApproximationStage f z k).2.1 = b :=
    (ConcreteCategory.congr_hom (relCWApproximationStageIncl_comp f z k) _).symm.trans h
  have hcomp :
      HomotopyGroup.map (N := Fin (k + 1)) (relCWApproximationStage f z (k + 1)).2.2.hom h ∘
        HomotopyGroup.map (relCWApproximationStageIncl f z k).hom
          (relCWApproximationStageIncl_basepoint f z k) =
      HomotopyGroup.map (relCWApproximationStage f z k).2.2.hom h' :=
    HomotopyGroup.map_comp_map_of_comp_eq
      (congrArg TopCat.Hom.hom (relCWApproximationStageIncl_comp f z k)) _ _ _
  exact Function.Surjective.of_comp
    (hcomp ▸ surjective_homotopyGroupMap_relCWApproximationStage f z k h')

/-- The map of stage $`k + 2` of the tower to {lean}`X` is injective on $`\pi_{k+1}` for a Hausdorff
space {lean}`Z`: its $`(k + 2)`-cells kill the kernel. -/
theorem injective_homotopyGroupMap_relCWApproximationStage [T2Space Z] (k : ℕ) {b : X}
    (h : (relCWApproximationStage f z (k + 1)).2.2 (relCWApproximationStage f z (k + 1)).2.1 = b) :
    Function.Injective
      (HomotopyGroup.map (N := Fin (k + 1)) (relCWApproximationStage f z (k + 1)).2.2.hom h) := by
  refine (HomotopyGroup.injective_map_congr rfl rfl h).1
    ((f.cwApproximationCircleMap z).bijective_homotopyGroupMap_delayedCWStage_of_lt
      (relCWApproximationStageZeroIncl f z z) 1 (k + 1) (k + 1) (by omega)
      (by intros; omega) fun _ ↦ ?_).injective
  exact surjective_homotopyGroupMap_relCWApproximationStage f z 0 rfl

/-- *The relative CW approximation is bijective on $`\pi_{k+1}`* at the image of {lean}`z`, for a
map out of a Hausdorff space. -/
theorem bijective_homotopyGroupMap_relCWApproximationMap [T2Space Z] (k : ℕ) :
    Function.Bijective
      (HomotopyGroup.map (N := Fin (k + 1)) (relCWApproximationMap f z).hom
        (rfl : (relCWApproximationMap f z).hom (relCWApproximationIncl f z z) = _)) := by
  -- Stage `k + 2` carries the cells of dimension at most `k + 2`, so it maps onto `πₖ₊₁` of the
  -- colimit, and its map to `X` is bijective on `πₖ₊₁`.
  rw [← colimit_ι_relCWApproximationStage_basepoint f z (k + 1)]
  exact (relCWApproximationRelativeCWComplex f z).bijective_homotopyGroupMap_of_incl_app_comp
    (n := k + 2) _ (colimit_ι_relCWApproximationMap f z (k + 1)) (by simp) _
    ⟨injective_homotopyGroupMap_relCWApproximationStage f z k _,
      surjective_homotopyGroupMap_relCWApproximationStage_succ f z k _⟩

/-- For $`j \ge 1`, the map {lean}`TauCeti.relCWApproximationMap f z` identifies $`\pi_j` of the
relative CW approximation at the image of {lean}`z` with $`\pi_j(X, f z)`, for a map out of a
Hausdorff space. -/
def relCWApproximationHomotopyGroupMulEquiv [T2Space Z] (j : ℕ) [NeZero j] :
    π_ j (relCWApproximation f z) (relCWApproximationIncl f z z) ≃* π_ j X (f z) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (relCWApproximationMap f z).hom
    (relCWApproximationMap_relCWApproximationIncl_apply f z z)) <| by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne j)
    exact (HomotopyGroup.bijective_map_congr rfl rfl _).1
      (bijective_homotopyGroupMap_relCWApproximationMap f z k)

/-- The isomorphism {lean}`TauCeti.relCWApproximationHomotopyGroupMulEquiv f z j` is the map induced
by {lean}`TauCeti.relCWApproximationMap f z`. -/
@[simp]
theorem relCWApproximationHomotopyGroupMulEquiv_apply [T2Space Z] (j : ℕ) [NeZero j]
    (c : π_ j (relCWApproximation f z) (relCWApproximationIncl f z z)) :
    relCWApproximationHomotopyGroupMulEquiv f z j c =
      HomotopyGroup.map (relCWApproximationMap f z).hom
        (relCWApproximationMap_relCWApproximationIncl_apply f z z) c :=
  HomotopyGroup.mapHom_apply _ _ c

/-- *Relative CW approximation* (Hatcher, Proposition 4.13 and Example 4.14). For a map
$`f : Z \longrightarrow X` from a Hausdorff, path-connected space to a path-connected space, the map
{lean}`TauCeti.relCWApproximationMap f z` from the relative CW complex
{lean}`TauCeti.relCWApproximation f z` over {lean}`Z` to {lean}`X`, which extends {lean}`f`, is a
weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_relCWApproximationMap [T2Space Z] [PathConnectedSpace Z]
    [PathConnectedSpace X] : (relCWApproximationMap f z).hom.IsWeakHomotopyEquivalence :=
  ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ rfl
    (bijective_homotopyGroupMap_relCWApproximationMap f z)

end TauCeti
