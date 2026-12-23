/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicTopology.EilenbergMacLane.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.Homotopy.CellAttachment
public import TauCeti.Topology.CWComplex.Abstract.Trans
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Killing the homotopy groups of a space from a given dimension on

Let $`X` be a Hausdorff space with a base point $`x`, and let $`n \ge 1`. Attaching $`(n + 1)`-cells
along every generalized loop of dimension $`n` at $`x` kills $`\pi_n` without changing the lower
homotopy groups ({name}`TauCeti.subsingleton_homotopyGroup_cellAttachment`). Iterating, and
attaching cells of dimension $`k + 1` along every generalized loop of dimension $`k` at the image of
$`x` for $`k = n, n + 1, \ldots` in turn, gives an expanding sequence of spaces, the tower
{forward}`TauCeti.killingTower` of $`n`, $`X` and $`x`. Its colimit
{forward}`TauCeti.killHomotopyGroups` of $`n`, $`X` and $`x` contains $`X`, and

* the inclusion $`X \longrightarrow \operatorname{killHomotopyGroups}(n, X, x)` induces a bijection
  on $`\pi_k` for $`k < n` ({forward}`TauCeti.bijective_homotopyGroupMap_killHomotopyGroupsIncl`);
* $`\pi_k` of $`\operatorname{killHomotopyGroups}(n, X, x)` at the image of $`x` vanishes for
  $`k \ge n` ({forward}`TauCeti.subsingleton_homotopyGroup_killHomotopyGroups`);
* so the inclusion is surjective on every homotopy group
  ({forward}`TauCeti.surjective_homotopyGroupMap_killHomotopyGroupsIncl`).

For $`n = 2` and a path-connected $`X` this makes
{forward_lean (ns := TauCeti)}`killHomotopyGroups 2 X x` an Eilenberg--Mac Lane space of type
$`K(\pi_1(X, x), 1)` containing $`X`
({forward}`TauCeti.isEilenbergMacLaneSpaceOne_killHomotopyGroups`). This is Hatcher's construction
of a $`K(G, 1)` from a presentation complex of $`G`, carried out here for an arbitrary Hausdorff
space. More generally, for $`n \ge 1` and a Hausdorff, path-connected $`X` whose homotopy groups
$`\pi_k(X, x)` vanish for $`0 < k < n`, the space
{forward_lean (ns := TauCeti)}`killHomotopyGroups (n + 1) X x` is an Eilenberg--Mac Lane space of
type $`K(\pi_n(X, x), n)` containing $`X`
({forward}`TauCeti.isEilenbergMacLaneSpace_killHomotopyGroups`), the inclusion inducing the
isomorphism on $`\pi_n` ({forward}`TauCeti.killHomotopyGroupsHomotopyGroupMulEquiv`). If the
homotopy groups of a path-connected $`X` already vanish from dimension $`n` on, the inclusion of
$`X` is a weak homotopy equivalence
({forward}`TauCeti.isWeakHomotopyEquivalence_killHomotopyGroupsIncl`): the attached cells change no
homotopy group.

The cells attached at step $`m` of the tower have dimension $`m`, so the tower is a categorical
relative CW complex in Mathlib's sense, relative to $`X`
({forward}`TauCeti.killHomotopyGroupsRelativeCWComplex`). This is what controls the colimit: it is
Hausdorff, $`X` and every stage are closed subspaces, the stage after step $`m` is the classical
skeleton of dimension $`m`, and Hatcher's Corollary 4.12 identifies the homotopy groups of the
colimit in each dimension with those of a finite stage
({name}`TopCat.RelativeCWComplex.surjective_homotopyGroupMap_incl_app`,
{name}`TopCat.RelativeCWComplex.bijective_homotopyGroupMap`).

When $`X` is itself a Hausdorff CW complex with no cells of dimension greater than $`n`, this
relative CW structure, read classically, composes with the CW structure of $`X`
({name}`TopCat.RelativeCWComplex.cwComplexTrans`): the cells of the tower have dimension greater
than $`n`, so their boundaries meet $`X` inside its skeleton below their dimension. So
$`\operatorname{killHomotopyGroups}(n, X, x)` is then a CW complex
({forward}`TauCeti.killHomotopyGroupsCWComplex`), whose cells are those of $`X` and those of the
tower, and in particular it has CW type ({forward}`TauCeti.cwType_killHomotopyGroups`).

Maps out of the colimit are built in the same way, stage by stage. Every cell of the tower is
attached along a based map, so a map $`f : X \longrightarrow Z` into a space whose homotopy groups
$`\pi_k(Z, f x)` vanish for $`k \ge n` extends over each new cell, and these extensions form a
cocone on the tower: $`f` extends over $`\operatorname{killHomotopyGroups}(n, X, x)`
({forward}`TopCat.Hom.exists_killHomotopyGroupsIncl_comp_eq`). For $`n \ge 2` the extension induces
on $`\pi_1` the map induced by $`f`
({forward}`TauCeti.exists_mapOfEq_comp_killHomotopyGroupsFundamentalGroupMulEquiv`). In particular,
for $`n = 2` every map from $`X` into a $`K(H, 1)` space extends over
{forward_lean (ns := TauCeti)}`killHomotopyGroups 2 X x`, realizing the same homomorphism of
fundamental groups; for a Hausdorff, path-connected $`X` that space is a $`K(\pi_1(X, x), 1)`. In
every degree $`n \ge 1`, a map from an $`(n - 1)`-connected $`X` into a $`K(G, n)` space that is
bijective on $`\pi_n` extends to a weak homotopy equivalence out of
{forward_lean (ns := TauCeti)}`killHomotopyGroups (n + 1) X x`
({forward}`TopCat.Hom.exists_killHomotopyGroupsIncl_comp_eq_and_isWeakHomotopyEquivalence`): this
$`K(\pi_n(X, x), n)` is unique up to weak homotopy equivalence among the $`K(G, n)` spaces receiving
such a map from $`X`.

## Main definitions

* {name}`TauCeti.killingStage` applied to $`n`, $`X`, $`x` and $`m`: the pointed space after the
  first $`m` steps.
* {forward}`TauCeti.killingTower` of $`n`, $`X` and $`x`: the tower of stages, as a functor
  {lean}`CategoryTheory.Functor ℕ TopCat`.
* {forward}`TauCeti.killHomotopyGroups` of $`n`, $`X` and $`x`: its colimit, with the inclusion
  {forward}`TauCeti.killHomotopyGroupsIncl` of $`n`, $`X` and $`x` from $`X`.
* {forward}`TauCeti.killHomotopyGroupsRelativeCWComplex` of $`n`, $`X` and $`x`: the relative CW
  structure.
* {forward}`TauCeti.killHomotopyGroupsFundamentalGroupMulEquiv` of $`n`, $`X` and $`x`: for
  $`n \ge 2`, the isomorphism of fundamental groups induced by the inclusion.
* {forward}`TauCeti.killHomotopyGroupsHomotopyGroupMulEquiv` of $`n`, $`X`, $`x` and $`k`: for
  $`0 < k < n`, the isomorphism of $`\pi_k` induced by the inclusion.
* {forward}`TauCeti.killHomotopyGroupsCWComplex` of $`n`, $`X`, $`x` and a hypothesis hX: for a
  Hausdorff CW complex $`X` without cells of dimension greater than $`n`, the CW structure on the
  colimit, with its cells described by {forward}`TauCeti.killHomotopyGroupsCWComplexCellEquiv`.

## Main results

* {forward}`TauCeti.bijective_homotopyGroupMap_killHomotopyGroupsIncl`: the homotopy groups below
  dimension $`n` are unchanged.
* {forward}`TauCeti.subsingleton_homotopyGroup_killHomotopyGroups`: the homotopy groups from
  dimension $`n` on vanish.
* {forward}`TauCeti.isEilenbergMacLaneSpaceOne_killHomotopyGroups`: for $`n = 2` and path-connected
  $`X`, the colimit is a $`K(\pi_1(X, x), 1)`.
* {forward}`TauCeti.isEilenbergMacLaneSpace_killHomotopyGroups_of_lt`: for $`0 < m < n` and a
  path-connected $`X` whose homotopy groups $`\pi_k(X, x)` vanish for $`0 < k < n`, $`k \ne m`, the
  space $`\operatorname{killHomotopyGroups}(n, X, x)` is a $`K(\pi_m(X, x), m)`.
* {forward}`TauCeti.isEilenbergMacLaneSpace_killHomotopyGroups`: for an $`(n - 1)`-connected $`X`,
  the space {forward_lean (ns := TauCeti)}`killHomotopyGroups (n + 1) X x` is a
  $`K(\pi_n(X, x), n)`.
* {forward}`TauCeti.isNConnected_killHomotopyGroupsIncl`: for a path-connected $`X`, the inclusion
  is an $`n`-connected map.
* {forward}`TauCeti.isWeakHomotopyEquivalence_killHomotopyGroupsIncl`: if the homotopy groups of a
  path-connected $`X` already vanish from dimension $`n` on, the inclusion is a weak homotopy
  equivalence.
* {forward}`TauCeti.cwType_killHomotopyGroups`: for a Hausdorff CW complex $`X` without cells of
  dimension greater than $`n`, the colimit has CW type.
* {forward}`TopCat.Hom.exists_killHomotopyGroupsIncl_comp_eq`: maps into a space whose homotopy
  groups vanish from dimension $`n` on extend over the colimit.
* {forward}`TauCeti.exists_mapOfEq_comp_killHomotopyGroupsFundamentalGroupMulEquiv`: for $`n \ge 2`,
  the extension induces the given map on fundamental groups.
* {forward}`TopCat.Hom.exists_killHomotopyGroupsIncl_comp_eq_and_isWeakHomotopyEquivalence`: a map
  from an $`(n - 1)`-connected $`X` into a $`K(G, n)` space that is bijective on $`\pi_n` extends to
  a weak homotopy equivalence out of {forward_lean (ns := TauCeti)}`killHomotopyGroups (n + 1) X x`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 1.B, the construction of a $`K(G, 1)` from a presentation complex, and Section 4.1,
  Corollary 4.12 and Example 4.16 on killing homotopy groups by attaching cells, and Lemma 4.7
  and Proposition 1B.9 on extending maps over cells into a space without higher homotopy.
-/

public section

noncomputable section

universe u v

open CategoryTheory Limits Topology
open scoped Topology.Homotopy

namespace TauCeti

variable (n : ℕ) [NeZero n]

/-- The attaching maps of the cells attached at step {lean}`m` of the tower killing the homotopy
groups of a pointed space $`(Y, y)` from dimension {lean}`n` on. At step $`0` no cell is attached.
At step $`k + 1` one $`(k + 1)`-cell is attached along every generalized loop of dimension $`k` at
{lean}`y` when $`n \le k`, and no cell otherwise. The body is exposed so that the stages of the
tower are cell attachments by definition. -/
@[expose] def killingAttachingMaps (Y : TopCat.{u}) (y : Y) :
    (m : ℕ) → Σ ι : Type u, ι → (TopCat.diskBoundary m ⟶ Y)
  | 0 => ⟨PEmpty, PEmpty.elim⟩
  | k + 1 => ⟨Subtype fun _ : Ω^ (Fin k) Y y ↦ n ≤ k, fun q ↦
      haveI : NeZero k := ⟨((NeZero.pos n).trans_le q.property).ne'⟩
      GenLoop.diskBoundaryMap q.val⟩

/-- The stages of the tower killing the homotopy groups of $`(X, x)` from dimension {lean}`n` on:
$`\operatorname{killingStage}(n, X, x, m)` is the pointed space obtained from $`(X, x)` by the first
$`m` steps, each attaching cells along the maps {name}`TauCeti.killingAttachingMaps`. The body is
exposed so that each stage is the cell attachment to the previous one by definition. -/
@[expose] def killingStage (X : TopCat.{u}) (x : X) : ℕ → Σ Y : TopCat.{u}, Y
  | 0 => ⟨X, x⟩
  | m + 1 =>
    ⟨cellAttachment (killingAttachingMaps n (killingStage X x m).1 (killingStage X x m).2 m).2,
      cellAttachmentIncl _ (killingStage X x m).2⟩

variable (X : TopCat.{u}) (x : X)

/-- The inclusion of each stage of the tower into the next. -/
def killingStageIncl (m : ℕ) : (killingStage n X x m).1 ⟶ (killingStage n X x (m + 1)).1 :=
  cellAttachmentIncl _

/-- The inclusion of each stage of the tower into the next is the inclusion of the cell
attachment. -/
lemma killingStageIncl_def (m : ℕ) :
    killingStageIncl n X x m =
      cellAttachmentIncl (killingAttachingMaps n (killingStage n X x m).1
        (killingStage n X x m).2 m).2 :=
  (rfl)

/-- The inclusion of each stage of the tower into the next preserves the base points. -/
@[simp]
lemma killingStageIncl_basepoint (m : ℕ) :
    killingStageIncl n X x m (killingStage n X x m).2 = (killingStage n X x (m + 1)).2 :=
  (rfl)

/-- The tower killing the homotopy groups of $`(X, x)` from dimension {lean}`n` on, as a sequence of
spaces and inclusions. The body is exposed so that its objects are the stages
{name}`TauCeti.killingStage` applied to $`n`, $`X`, $`x` and $`m` by definition. -/
@[expose] def killingTower : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (killingStageIncl n X x)

/-- The space obtained from {lean}`X` by killing its homotopy groups at {lean}`x` from dimension
{lean}`n` on: the colimit of the tower {lean}`TauCeti.killingTower n X x`. The body is exposed so
that the colimit inclusions of the stages are maps into this space by definition. -/
@[expose] def killHomotopyGroups : TopCat.{u} :=
  colimit (killingTower n X x)

/-- The inclusion of {lean}`X` into {lean}`TauCeti.killHomotopyGroups n X x`: the colimit inclusion
of stage $`0`. The body is exposed so that the relative CW structure below is a structure on this
map. -/
@[expose] def killHomotopyGroupsIncl : X ⟶ killHomotopyGroups n X x :=
  colimit.ι (killingTower n X x) 0

/-- The step from stage {lean}`m` to stage $`m + 1` of the tower is the inclusion of the cell
attachment. -/
@[simp]
lemma killingTower_map_homOfLE_succ (m : ℕ) :
    (killingTower n X x).map (homOfLE (Order.le_succ m)) = killingStageIncl n X x m :=
  Functor.ofSequence_map_homOfLE_succ _ m

/-- *The tower is a relative CW complex*: the step from stage $`m` to stage $`m + 1` attaches
$`m`-cells, along the maps {name}`TauCeti.killingAttachingMaps`. The body is exposed so that its
stages and their inclusions are those of the tower by definition, as recorded by
{forward}`killHomotopyGroupsRelativeCWComplex_F` and
{forward}`killHomotopyGroupsRelativeCWComplex_incl_app`. -/
@[expose] def killHomotopyGroupsRelativeCWComplex :
    TopCat.RelativeCWComplex (killHomotopyGroupsIncl n X x) where
  F := killingTower n X x
  isoBot := Iso.refl _
  incl := (colimit.cocone (killingTower n X x)).ι
  isColimit := colimit.isColimit _
  fac := Category.id_comp _
  -- `Order.succ m` is `m + 1` on `ℕ`, and `Functor.ofSequence` has the stages as its objects by
  -- definition, so the source and target of step `m` of the tower are by definition those of the
  -- cell attachment, and identity isomorphisms identify the two arrows.
  attachCells m _ := (cellAttachmentAttachCells _).ofArrowIso
    (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
      rw [killingTower_map_homOfLE_succ]
      exact (Category.id_comp _).trans (Category.comp_id _).symm))

/-- The stages of the relative CW complex are the stages of the tower. -/
lemma killHomotopyGroupsRelativeCWComplex_F :
    (killHomotopyGroupsRelativeCWComplex n X x).F = killingTower n X x :=
  (rfl)

/-- The inclusions of the stages of the relative CW complex are the colimit inclusions. -/
lemma killHomotopyGroupsRelativeCWComplex_incl_app (m : ℕ) :
    (killHomotopyGroupsRelativeCWComplex n X x).incl.app m = colimit.ι (killingTower n X x) m :=
  (rfl)

/-- The cells attached at step {lean}`m` of the relative CW complex are indexed as in
{name}`TauCeti.killingAttachingMaps`. -/
lemma killHomotopyGroupsRelativeCWComplex_attachCells_ι (m : ℕ) :
    ((killHomotopyGroupsRelativeCWComplex n X x).attachCells m (not_isMax m)).ι =
      (killingAttachingMaps n (killingStage n X x m).1 (killingStage n X x m).2 m).1 :=
  (rfl)

/-- The base point of each stage goes to the image of {lean}`x` in the colimit. -/
@[simp]
lemma colimit_ι_killingStage_basepoint (m : ℕ) :
    colimit.ι (killingTower n X x) m (killingStage n X x m).2 = killHomotopyGroupsIncl n X x x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, ← colimit.w (killingTower n X x) (homOfLE (Order.le_succ m)),
      killingTower_map_homOfLE_succ]
    -- `Order.succ m` is `m + 1`, and the base point of stage `m + 1` is by definition the image
    -- of the base point of stage `m`; the rewrite `ConcreteCategory.comp_apply` does not apply
    -- because the two presentations of stage `m + 1` agree only up to unfolding.
    rfl

/-- Every stage of the tower over a Hausdorff space is Hausdorff. -/
instance instT2SpaceKillingStage [T2Space X] (m : ℕ) : T2Space (killingStage n X x m).1 := by
  induction m with
  | zero => assumption
  | succ m ih => exact instT2SpaceCellAttachment _

/-- No cells of dimension at most {lean}`n` are attached in the tower. -/
lemma isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι {m : ℕ} (hm : m ≤ n) :
    IsEmpty ((killHomotopyGroupsRelativeCWComplex n X x).attachCells m (not_isMax m)).ι := by
  rw [killHomotopyGroupsRelativeCWComplex_attachCells_ι]
  match m, hm with
  | 0, _ => exact inferInstanceAs (IsEmpty PEmpty)
  | k + 1, hk => exact ⟨fun p ↦ absurd p.property (by omega)⟩

/-- {lean}`TauCeti.killHomotopyGroups n X x` is Hausdorff when {lean}`X` is. -/
instance instT2SpaceKillHomotopyGroups [T2Space X] : T2Space (killHomotopyGroups n X x) :=
  (killHomotopyGroupsRelativeCWComplex n X x).t2Space

/-- The inclusion of {lean}`X` into {lean}`TauCeti.killHomotopyGroups n X x` is a closed embedding.
-/
theorem isClosedEmbedding_killHomotopyGroupsIncl :
    IsClosedEmbedding (killHomotopyGroupsIncl n X x) :=
  (killHomotopyGroupsRelativeCWComplex n X x).isClosedEmbedding

/-- *Killing the homotopy groups from dimension {lean}`n` on does not change them below {lean}`n`.*
For a Hausdorff space {lean}`X`, the inclusion {lean}`X ⟶ killHomotopyGroups n X x` induces a
bijection on $`\pi_k` at {lean}`x`, where $`k` equal to {lean}`Nat.card N`, with
{lean}`Nat.card N < n`. -/
theorem bijective_homotopyGroupMap_killHomotopyGroupsIncl [T2Space X] {N : Type v} [Finite N]
    (hN : Nat.card N < n) :
    Function.Bijective
      (HomotopyGroup.map (N := N) (x := x) (killHomotopyGroupsIncl n X x).hom rfl) :=
  (killHomotopyGroupsRelativeCWComplex n X x).bijective_homotopyGroupMap
    (fun _ hm ↦ isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι n X x hm) hN x

/-- *The homotopy groups of {lean}`killHomotopyGroups n X x` vanish from dimension {lean}`n` on*, at
the image of {lean}`x`, for a Hausdorff space {lean}`X`. -/
theorem subsingleton_homotopyGroup_killHomotopyGroups [T2Space X] {k : ℕ} (hk : n ≤ k) :
    Subsingleton (π_ k (killHomotopyGroups n X x) (killHomotopyGroupsIncl n X x x)) := by
  have : NeZero k := ⟨((NeZero.pos n).trans_le hk).ne'⟩
  -- Step `k + 1` attaches a cell along every generalized loop of dimension `k`, killing `πₖ`.
  have hkill : Subsingleton (π_ k (killingStage n X x (k + 2)).1 (killingStage n X x (k + 2)).2) :=
    subsingleton_homotopyGroup_cellAttachment (X := (killingStage n X x (k + 1)).1)
      (p := fun q : Subtype fun _ : Ω^ (Fin k) _ (killingStage n X x (k + 1)).2 ↦ n ≤ k ↦ q.val) (by
        refine eq_top_iff.2 fun g _ ↦ Subgroup.subset_normalClosure ?_
        induction g using Quotient.inductionOn with
        | h q => exact ⟨⟨q, hk⟩, rfl⟩)
  -- The stage after step `k + 1` carries the cells of dimension at most `k + 1`, so it is
  -- surjective on `πₖ`.
  have hsurj := (killHomotopyGroupsRelativeCWComplex n X x).surjective_homotopyGroupMap_incl_app
    (n := k + 1) (N := Fin k) (by simp) (killingStage n X x (k + 2)).2
  rw [← colimit_ι_killingStage_basepoint n X x (k + 2)]
  exact Function.Surjective.subsingleton (α := π_ k (killingStage n X x (k + 2)).1 _) hsurj

/-- The inclusion {lean}`X ⟶ killHomotopyGroups n X x` of a Hausdorff space {lean}`X` is surjective
on every homotopy group at {lean}`x`: it is bijective in dimensions below {lean}`n`, and the
homotopy groups of the target vanish from dimension {lean}`n` on. -/
theorem surjective_homotopyGroupMap_killHomotopyGroupsIncl [T2Space X] {N : Type v} [Finite N] :
    Function.Surjective
      (HomotopyGroup.map (N := N) (x := x) (killHomotopyGroupsIncl n X x).hom rfl) := by
  rcases lt_or_ge (Nat.card N) n with hN | hN
  · exact (bijective_homotopyGroupMap_killHomotopyGroupsIncl n X x hN).2
  · have := subsingleton_homotopyGroup_killHomotopyGroups n X x hN
    have := (HomotopyGroup.congrEquiv (X := killHomotopyGroups n X x)
      (x := killHomotopyGroupsIncl n X x x) (Finite.equivFin N)).subsingleton
    exact fun _ ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩

/-- {lean}`TauCeti.killHomotopyGroups n X x` is path-connected when {lean}`X` is Hausdorff and
path-connected: attaching cells of positive dimension creates no new path components. -/
instance instPathConnectedSpaceKillHomotopyGroups [T2Space X] [PathConnectedSpace X] :
    PathConnectedSpace (killHomotopyGroups n X x) :=
  (killHomotopyGroupsRelativeCWComplex n X x).pathConnectedSpace
    (isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι n X x (Nat.zero_le n))

/-- For $`n \ge 2`, the inclusion of {lean}`X` into {lean}`TauCeti.killHomotopyGroups n X x` induces
an isomorphism of fundamental groups at {lean}`x`. -/
def killHomotopyGroupsFundamentalGroupMulEquiv [T2Space X] (hn : 1 < n) :
    FundamentalGroup X x ≃*
      FundamentalGroup (killHomotopyGroups n X x) (killHomotopyGroupsIncl n X x x) :=
  (killHomotopyGroupsRelativeCWComplex n X x).fundamentalGroupMulEquiv
    (fun _ hm ↦ isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι n X x (by omega)) x

/-- The isomorphism of fundamental groups is the map induced by the inclusion of {lean}`X`. -/
@[simp]
lemma killHomotopyGroupsFundamentalGroupMulEquiv_apply [T2Space X] (hn : 1 < n)
    (g : FundamentalGroup X x) :
    killHomotopyGroupsFundamentalGroupMulEquiv n X x hn g =
      FundamentalGroup.mapOfEq (killHomotopyGroupsIncl n X x).hom rfl g :=
  (killHomotopyGroupsRelativeCWComplex n X x).fundamentalGroupMulEquiv_apply _ x g


/-- For $`0 < k < n`, the inclusion of {lean}`X` into {lean}`TauCeti.killHomotopyGroups n X x`
induces an isomorphism of $`\pi_k` at {lean}`x`. -/
def killHomotopyGroupsHomotopyGroupMulEquiv [T2Space X] (k : ℕ) [NeZero k] (hk : k < n) :
    π_ k X x ≃* π_ k (killHomotopyGroups n X x) (killHomotopyGroupsIncl n X x x) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (killHomotopyGroupsIncl n X x).hom rfl)
    (bijective_homotopyGroupMap_killHomotopyGroupsIncl n X x (N := Fin k) (by simpa using hk))

/-- The isomorphism of $`\pi_k` is the map induced by the inclusion of {lean}`X`. -/
@[simp]
lemma killHomotopyGroupsHomotopyGroupMulEquiv_apply [T2Space X] (k : ℕ) [NeZero k] (hk : k < n)
    (a : π_ k X x) :
    killHomotopyGroupsHomotopyGroupMulEquiv n X x k hk a =
      HomotopyGroup.map (killHomotopyGroupsIncl n X x).hom rfl a :=
  HomotopyGroup.mapHom_apply _ _ a

/-- *Killing the homotopy groups from dimension {lean}`n` on of a space with a single homotopy group
below {lean}`n` gives an Eilenberg--Mac Lane space.* For $`0 < m < n` and a Hausdorff,
path-connected space {lean}`X` whose homotopy groups $`\pi_k(X, x)` vanish for $`0 < k < n`,
$`k \ne m`, the space {lean}`TauCeti.killHomotopyGroups n X x`, obtained by attaching cells of
dimension at least $`n + 1`, is an Eilenberg--Mac Lane space of type $`K(\pi_m(X, x), m)`, the
isomorphism on $`\pi_m` being induced by the inclusion of {lean}`X`
({name}`TauCeti.killHomotopyGroupsHomotopyGroupMulEquiv`). -/
theorem isEilenbergMacLaneSpace_killHomotopyGroups_of_lt [T2Space X] [PathConnectedSpace X]
    (m : ℕ) [NeZero m] (hm : m < n)
    (hX : ∀ k, k ≠ 0 → k < n → k ≠ m → Subsingleton (π_ k X x)) :
    IsEilenbergMacLaneSpace (π_ m X x) m (killHomotopyGroups n X x)
      (killHomotopyGroupsIncl n X x x) := by
  refine .mk inferInstance (fun k hk0 hk ↦ ?_)
    ⟨(killHomotopyGroupsHomotopyGroupMulEquiv n X x m hm).symm⟩
  rcases lt_or_ge k n with hkn | hkn
  · -- Below dimension `n` the inclusion of `X` is an isomorphism of trivial groups.
    have : NeZero k := ⟨hk0⟩
    have := hX k hk0 hkn hk
    exact (killHomotopyGroupsHomotopyGroupMulEquiv n X x k hkn).toEquiv.subsingleton_congr.mp
      inferInstance
  · exact subsingleton_homotopyGroup_killHomotopyGroups n X x hkn

/-- *Killing the homotopy groups above dimension {lean}`n` of an $`(n - 1)`-connected space gives a
$`K(\pi_n, n)`.* For $`n \ge 1` and a Hausdorff, path-connected space {lean}`X` whose homotopy
groups $`\pi_k(X, x)` vanish for $`0 < k < n`, the space
{lean}`TauCeti.killHomotopyGroups (n + 1) X x`, obtained by attaching cells of dimension at least
$`n + 2`, is an Eilenberg--Mac Lane space of type $`K(\pi_n(X, x), n)`, the isomorphism on $`\pi_n`
being induced by the inclusion of {lean}`X`
({name}`TauCeti.killHomotopyGroupsHomotopyGroupMulEquiv`). -/
theorem isEilenbergMacLaneSpace_killHomotopyGroups [T2Space X] [PathConnectedSpace X]
    (hX : ∀ k, k ≠ 0 → k < n → Subsingleton (π_ k X x)) :
    IsEilenbergMacLaneSpace (π_ n X x) n (killHomotopyGroups (n + 1) X x)
      (killHomotopyGroupsIncl (n + 1) X x x) :=
  isEilenbergMacLaneSpace_killHomotopyGroups_of_lt (n + 1) X x n n.lt_succ_self
    fun k hk0 hk hkn ↦ hX k hk0 (by omega)

/-- *Killing the higher homotopy groups of a path-connected space gives a $`K(\pi_1, 1)`.* For a
Hausdorff, path-connected space {lean}`X`, the space {lean}`TauCeti.killHomotopyGroups 2 X x`
obtained by attaching cells of dimension at least $`3` is aspherical, and the inclusion of {lean}`X`
identifies its fundamental group with $`\pi_1(X, x)`. -/
theorem isEilenbergMacLaneSpaceOne_killHomotopyGroups [T2Space X] [PathConnectedSpace X] :
    IsEilenbergMacLaneSpaceOne (FundamentalGroup X x) (killHomotopyGroups 2 X x)
      (killHomotopyGroupsIncl 2 X x x) :=
  -- The degree-one case: there are no homotopy groups strictly between `0` and `1`.
  isEilenbergMacLaneSpace_one_iff.1 <|
    (isEilenbergMacLaneSpace_killHomotopyGroups 1 X x fun _ hk0 hk ↦ absurd hk (by omega))
      |>.of_mulEquiv HomotopyGroup.pi1MulEquivFundamentalGroup

/-- *The inclusion into {lean}`TauCeti.killHomotopyGroups n X x` is {lean}`n`-connected.* For a
Hausdorff, path-connected space {lean}`X`, the inclusion {lean}`X ⟶ killHomotopyGroups n X x`
induces a bijection on $`\pi_k` for $`k < n` and a surjection for $`k \le n`, at every point of
{lean}`X`: below dimension {lean}`n` the homotopy groups are unchanged, and in dimension {lean}`n`
the target group is trivial. -/
theorem isNConnected_killHomotopyGroupsIncl [T2Space X] [PathConnectedSpace X] :
    (killHomotopyGroupsIncl n X x).hom.IsNConnected n := by
  refine ⟨fun y ↦ ⟨x, PathConnectedSpace.joined _ y⟩, fun k hk y ↦ ?_, fun k hk y ↦ ?_⟩
  · -- Move the base point from `x`, where the map is bijective, to `y`.
    exact ((killHomotopyGroupsIncl n X x).hom.injective_map_iff_of_path
      (PathConnectedSpace.somePath x y)).1
      (bijective_homotopyGroupMap_killHomotopyGroupsIncl n X x (by simpa using hk)).1
  · refine ((killHomotopyGroupsIncl n X x).hom.surjective_map_iff_of_path
      (PathConnectedSpace.somePath x y)).1 ?_
    rcases hk.lt_or_eq with hk | hk
    · exact (bijective_homotopyGroupMap_killHomotopyGroupsIncl n X x (by simpa using hk)).2
    · -- In dimension `n` the target group is trivial.
      have := subsingleton_homotopyGroup_killHomotopyGroups n X x hk.ge
      exact fun _ ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩

/-- *Killing homotopy groups which already vanish changes nothing up to weak homotopy equivalence.*
If the homotopy groups $`\pi_k(X, x)` of a Hausdorff, path-connected space {lean}`X` vanish for
$`k \ge n`, the inclusion of {lean}`X` into {lean}`TauCeti.killHomotopyGroups n X x` is a weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_killHomotopyGroupsIncl [T2Space X] [PathConnectedSpace X]
    (hX : ∀ k, n ≤ k → Subsingleton (π_ k X x)) :
    (killHomotopyGroupsIncl n X x).hom.IsWeakHomotopyEquivalence := by
  refine (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective x).2 fun k ↦ ?_
  rcases lt_or_ge k n with hk | hk
  · exact bijective_homotopyGroupMap_killHomotopyGroupsIncl n X x (by simpa using hk)
  · -- From dimension `n` on, both homotopy groups are trivial.
    have := hX k hk
    have := subsingleton_homotopyGroup_killHomotopyGroups n X x hk
    exact Function.bijective_of_subsingleton' _

/-! ### The CW structure on the colimit -/

section CWComplex

open Topology Topology.RelCWComplex

variable [T2Space X] [CWComplex (Set.univ : Set X)]
  (hX : ∀ m, n < m → IsEmpty (cell (Set.univ : Set X) m))

include hX in
/-- *The colimit of the tower is a CW complex.* If {lean}`X` is a Hausdorff CW complex all of whose
cells have dimension at most {lean}`n`, then {lean}`TauCeti.killHomotopyGroups n X x` is a CW
complex. Its $`m`-cells are the $`m`-cells of {lean}`X`, included by
{lean}`TauCeti.killHomotopyGroupsIncl n X x`, and the cells attached at step $`m` of the tower,
which all have dimension greater than {lean}`n`
({forward}`TauCeti.killHomotopyGroupsCWComplexCellEquiv`). -/
@[instance_reducible]
def killHomotopyGroupsCWComplex : CWComplex (Set.univ : Set (killHomotopyGroups n X x)) :=
  (killHomotopyGroupsRelativeCWComplex n X x).cwComplexTrans hX fun _ hm ↦
    isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι n X x (Nat.le_of_lt_succ hm)

/-- The {lean}`m`-cells of {name}`TauCeti.killHomotopyGroupsCWComplex` are the {lean}`m`-cells of
{lean}`X` together with the cells attached at step {lean}`m` of the tower. -/
def killHomotopyGroupsCWComplexCellEquiv (m : ℕ) :
    @cell _ _ (Set.univ : Set (killHomotopyGroups n X x)) ∅
      (killHomotopyGroupsCWComplex n X x hX).instRelCWComplex m ≃
      cell (Set.univ : Set X) m ⊕
        ((killHomotopyGroupsRelativeCWComplex n X x).attachCells m (not_isMax m)).ι :=
  TopCat.RelativeCWComplex.cwComplexTransCellEquiv _ _ _ m

/-- The characteristic map of an {lean}`m`-cell of {lean}`X`, as a cell of
{name}`TauCeti.killHomotopyGroupsCWComplex`, is its characteristic map in {lean}`X` followed by the
inclusion {lean}`TauCeti.killHomotopyGroupsIncl n X x`. -/
@[simp]
lemma coe_map_killHomotopyGroupsCWComplexCellEquiv_symm_inl (m : ℕ)
    (i : cell (Set.univ : Set X) m) :
    ⇑(@map _ _ (Set.univ : Set (killHomotopyGroups n X x)) ∅
      (killHomotopyGroupsCWComplex n X x hX).instRelCWComplex m
        ((killHomotopyGroupsCWComplexCellEquiv n X x hX m).symm (.inl i))) =
      killHomotopyGroupsIncl n X x ∘ map m i :=
  TopCat.RelativeCWComplex.coe_map_cwComplexTransCellEquiv_symm_inl _ _ _ m i

/-- The characteristic map of a cell attached at step {lean}`m` of the tower, as a cell of
{name}`TauCeti.killHomotopyGroupsCWComplex`, is the inclusion of the attached disk, read on the
closed unit ball of the sup norm through the radial homeomorphism
{name}`TauCeti.diskHomeomorphClosedBall`. -/
@[simp]
lemma map_killHomotopyGroupsCWComplexCellEquiv_symm_inr (m : ℕ)
    (i : ((killHomotopyGroupsRelativeCWComplex n X x).attachCells m (not_isMax m)).ι)
    (y : Metric.closedBall (0 : Fin m → ℝ) 1) :
    @map _ _ (Set.univ : Set (killHomotopyGroups n X x)) ∅
      (killHomotopyGroupsCWComplex n X x hX).instRelCWComplex m
        ((killHomotopyGroupsCWComplexCellEquiv n X x hX m).symm (.inr i)) y =
      (⟨m, not_isMax m, i⟩ : (killHomotopyGroupsRelativeCWComplex n X x).Cells).ι
        ((diskHomeomorphClosedBall m).symm y) :=
  TopCat.RelativeCWComplex.map_cwComplexTransCellEquiv_symm_inr _ _ _ m i y

include hX in
/-- If {lean}`X` is a Hausdorff CW complex all of whose cells have dimension at most {lean}`n`, then
{lean}`TauCeti.killHomotopyGroups n X x` has CW type. -/
theorem cwType_killHomotopyGroups : CWType (killHomotopyGroups n X x) :=
  letI := killHomotopyGroupsCWComplex n X x hX
  inferInstance

end CWComplex

/-! ### Extending maps over the tower -/

section Extension

variable {n X x} {Z : TopCat.{u}}

/-- At every step of the tower the cells are attached along based maps: the composite of an
attaching map at the base point {lean}`y` with a based map $`g : Y \longrightarrow Z` is
null-homotopic when the homotopy group of {lean}`Z` in the dimension of the attaching spheres
vanishes. -/
private lemma nullhomotopic_killingAttachingMaps_comp {Y : TopCat.{u}} {y : Y} {m : ℕ}
    (g : Y ⟶ Z) (hZ : ∀ k, m = k + 1 → n ≤ k → Subsingleton (π_ k Z (g y)))
    (i : (killingAttachingMaps n Y y m).1) :
    ((killingAttachingMaps n Y y m).2 i ≫ g).hom.Nullhomotopic :=
  -- At step `0` no cell is attached, so only the successor case remains.
  match m, i with
  | k + 1, q => by
    have : NeZero k := ⟨((NeZero.pos n).trans_le q.property).ne'⟩
    -- The image of the attaching loop is trivial in `πₖ(Z, g y)`.
    exact (HomotopyGroup.map_mk_eq_one_iff_nullhomotopic_diskBoundaryMap_comp g rfl q.val).1
      ((hZ k rfl q.property).elim _ _)

/-- *A based map extends over one step of the tower.* If the homotopy group of {lean}`Z` vanishes in
the dimension of the spheres attached at step {lean}`m`, every map {lean}`g` out of stage {lean}`m`
extends over stage $`m + 1`. -/
theorem _root_.TopCat.Hom.exists_killingStageIncl_comp_eq {m : ℕ}
    (g : (killingStage n X x m).1 ⟶ Z)
    (hZ : ∀ k, m = k + 1 → n ≤ k → Subsingleton (π_ k Z (g (killingStage n X x m).2))) :
    ∃ g' : (killingStage n X x (m + 1)).1 ⟶ Z, killingStageIncl n X x m ≫ g' = g :=
  (exists_cellAttachmentIncl_comp_eq_iff_nullhomotopic _ g).2 fun i ↦
    nullhomotopic_killingAttachingMaps_comp (m := m) g hZ i

/-- The extensions of a map $`f : X \longrightarrow Z` over the successive stages of the tower, each
extending the previous one by {name}`TopCat.Hom.exists_killingStageIncl_comp_eq`. They all send the
base point of their stage to {lean}`f x`. -/
private def killingStageExtension (f : X ⟶ Z) (hZ : ∀ k, n ≤ k → Subsingleton (π_ k Z (f x))) :
    (m : ℕ) → {g : (killingStage n X x m).1 ⟶ Z // g (killingStage n X x m).2 = f x}
  | 0 => ⟨f, rfl⟩
  | m + 1 =>
    have hm := (killingStageExtension f hZ m).property
    have h := (killingStageExtension f hZ m).val.exists_killingStageIncl_comp_eq
      (by rw [hm]; exact fun k _ ↦ hZ k)
    ⟨h.choose, by
      rw [← killingStageIncl_basepoint, ← ConcreteCategory.comp_apply, h.choose_spec, hm]⟩

/-- Each extension in {name}`TauCeti.killingStageExtension` extends the previous one. -/
private lemma killingStageIncl_comp_killingStageExtension (f : X ⟶ Z)
    (hZ : ∀ k, n ≤ k → Subsingleton (π_ k Z (f x))) (m : ℕ) :
    killingStageIncl n X x m ≫ (killingStageExtension f hZ (m + 1)).val =
      (killingStageExtension f hZ m).val :=
  ((killingStageExtension f hZ m).val.exists_killingStageIncl_comp_eq
    (by rw [(killingStageExtension f hZ m).property]; exact fun k _ ↦ hZ k)).choose_spec

/-- *Maps into a space without homotopy from dimension {lean}`n` on extend over
{lean}`TauCeti.killHomotopyGroups n X x`.* If the homotopy groups $`\pi_k(Z, f x)` vanish for every
$`k \ge n`, then $`f : X \longrightarrow Z` extends along the inclusion
{lean}`X ⟶ killHomotopyGroups n X x`. Only the homotopy groups at the base point {lean}`f x` enter,
because every cell of the tower is attached along a based map. -/
theorem _root_.TopCat.Hom.exists_killHomotopyGroupsIncl_comp_eq (f : X ⟶ Z)
    (hZ : ∀ k, n ≤ k → Subsingleton (π_ k Z (f x))) :
    ∃ F : killHomotopyGroups n X x ⟶ Z, killHomotopyGroupsIncl n X x ≫ F = f := by
  -- The extensions over the stages are compatible, so they form a cocone on the tower.
  let c : Cocone (killingTower n X x) :=
    ⟨Z, NatTrans.ofSequence (fun m ↦ (killingStageExtension f hZ m).val) fun m ↦ by
      simp only [killingTower, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (killingStageIncl_comp_killingStageExtension f hZ m).trans (Category.comp_id _).symm⟩
  exact ⟨colimit.desc _ c, colimit.ι_desc c 0⟩

/-- *The extension realizes the map on fundamental groups.* For $`n \ge 2` and a Hausdorff space
{lean}`X`, if the homotopy groups $`\pi_k(Z, f x)` vanish for every $`k \ge n`, then
$`f : X \longrightarrow Z` extends to a based map $`F` out of
{lean}`TauCeti.killHomotopyGroups n X x` that induces on $`\pi_1` the map induced by {lean}`f`, read
through the isomorphism {name}`TauCeti.killHomotopyGroupsFundamentalGroupMulEquiv`. -/
theorem exists_mapOfEq_comp_killHomotopyGroupsFundamentalGroupMulEquiv [T2Space X] (hn : 1 < n)
    (f : X ⟶ Z) (hZ : ∀ k, n ≤ k → Subsingleton (π_ k Z (f x))) :
    ∃ (F : killHomotopyGroups n X x ⟶ Z) (hF : F (killHomotopyGroupsIncl n X x x) = f x),
      (FundamentalGroup.mapOfEq F.hom hF).comp
          (killHomotopyGroupsFundamentalGroupMulEquiv n X x hn).toMonoidHom =
        FundamentalGroup.mapOfEq f.hom rfl := by
  obtain ⟨F, hF⟩ := f.exists_killHomotopyGroupsIncl_comp_eq hZ
  have hFx : F (killHomotopyGroupsIncl n X x x) = f x := by
    rw [← ConcreteCategory.comp_apply, hF]
  refine ⟨F, hFx, MonoidHom.ext fun g ↦ ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    killHomotopyGroupsFundamentalGroupMulEquiv_apply, FundamentalGroup.mapOfEq_comp]
  exact FundamentalGroup.mapOfEq_congr (congrArg TopCat.Hom.hom hF) _ _ g

/-- *The $`K(\pi_n, n)` of an $`(n - 1)`-connected space is unique up to weak homotopy equivalence.*
Let $`n \ge 1` and let {lean}`X` be a Hausdorff, path-connected space whose homotopy groups
$`\pi_k(X, x)` vanish for $`0 < k < n`. A map $`f : X \longrightarrow Z` into a $`K(G, n)` space
that induces a bijection on $`\pi_n` extends along the inclusion of {lean}`X` to a weak homotopy
equivalence from the $`K(\pi_n(X, x), n)` space {lean}`TauCeti.killHomotopyGroups (n + 1) X x`. -/
theorem _root_.TopCat.Hom.exists_killHomotopyGroupsIncl_comp_eq_and_isWeakHomotopyEquivalence
    [T2Space X] [PathConnectedSpace X] (hX : ∀ k, k ≠ 0 → k < n → Subsingleton (π_ k X x))
    {G : Type*} [Group G] (f : X ⟶ Z) (hZ : IsEilenbergMacLaneSpace G n Z (f x))
    (hf : Function.Bijective (HomotopyGroup.map (N := Fin n) (x := x) f.hom rfl)) :
    ∃ F : killHomotopyGroups (n + 1) X x ⟶ Z,
      killHomotopyGroupsIncl (n + 1) X x ≫ F = f ∧ F.hom.IsWeakHomotopyEquivalence := by
  obtain ⟨F, hF⟩ := f.exists_killHomotopyGroupsIncl_comp_eq (n := n + 1) fun k hk ↦
    hZ.subsingleton_homotopyGroup (by omega)
  have hFx : F (killHomotopyGroupsIncl (n + 1) X x x) = f x := by
    rw [← ConcreteCategory.comp_apply, hF]
  have hK := isEilenbergMacLaneSpace_killHomotopyGroups n X x hX
  refine ⟨F, hF, (hK.isWeakHomotopyEquivalence_iff hZ hFx).2 ?_⟩
  -- On `πₙ`, the map induced by `F` after the bijection induced by the inclusion is the map
  -- induced by `f`.
  rw [← HomotopyGroup.map_comp_map_of_comp_eq (by rw [← TopCat.hom_comp, hF]) hFx rfl] at hf
  exact (Function.Bijective.of_comp_iff _
    (bijective_homotopyGroupMap_killHomotopyGroupsIncl (n + 1) X x (N := Fin n) (by simp))).1 hf

end Extension

end TauCeti
