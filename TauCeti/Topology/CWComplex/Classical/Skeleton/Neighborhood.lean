/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Push
public import TauCeti.Topology.CWComplex.Classical.Skeleton.CellDeformation
import scripts.DocRoles

set_option doc.verso true

/-!
# The skeleton with the cores of its top cells removed

Let $`C` be a relative CW complex and $`n : \mathbb{N}`, and write
$`X^n = \operatorname{skeletonLT}(C, n + 1)` and $`X^{n-1} = \operatorname{skeletonLT}(C, n)` for
the skeleta made of the cells of dimension at most $`n` and below $`n`. Removing from $`X^n` the
image $`\operatorname{map}(n, j)[\operatorname{ball}(0, 2^{-1})]` of the inner half of every open
$`n`-cell leaves {forward}`TauCeti.skeletonNeighborhood` of $`C` and $`n`: $`X^{n-1}` together with
the outer halves of the open $`n`-cells. It is a neighbourhood of $`X^{n-1}` in $`X^n`, and it
deformation retracts onto $`X^{n-1}`, so $`(X^n, X^{n-1})` is a good pair in the sense of Hatcher.

The deformation is one homotopy {forward}`TauCeti.skeletonNeighborhoodHomotopy` of $`C` and $`n` of
the whole of $`X^n`, starting at the identity. Inside each closed $`n`-cell, read through the
characteristic map, it pushes points radially outwards: the point $`y` of the closed unit ball moves
along the segment from $`y` to $`2 \cdot y` if $`\|y\| \le 2^{-1}`, and to $`\|y\|^{-1} \cdot y`
otherwise. It fixes $`X^{n-1}` pointwise at all times, keeps {forward}`TauCeti.skeletonNeighborhood`
of $`C` and $`n` inside itself at all times, and at the end sends
{forward}`TauCeti.skeletonNeighborhood` of $`C` and $`n` into $`X^{n-1}`. Consequently the inclusion
of pairs $`(X^n, X^{n-1}) \longrightarrow (X^n, \operatorname{skeletonNeighborhood}(C, n))` is a
homotopy equivalence of pairs, while in the second pair $`X^{n-1}` lies in the interior of the
subspace and can be excised.

## Main definitions

* {forward}`TauCeti.skeletonNeighborhood` of $`C` and $`n`: $`X^n` minus the inner halves of the
  open $`n`-cells.
* {forward}`TauCeti.skeletonNeighborhoodHomotopy` of $`C` and $`n`: the homotopy of $`X^n` from the
  identity to {forward}`TauCeti.skeletonNeighborhoodEndpoint` of $`C` and $`n`.
* {forward}`TauCeti.skeletonNeighborhoodHomotopyRel` of $`C` and $`n`: the same deformation read on
  {forward}`TauCeti.skeletonNeighborhood` of $`C` and $`n`, a homotopy relative to $`X^{n-1}` from
  the identity to a map into $`X^{n-1}`.

## Main results

* {forward}`TauCeti.isClosed_iUnion_map_closedBall`: the closed cores of radius $`r < 1` of the open
  $`n`-cells form a closed set.
* {forward}`TauCeti.skeletonLT_subset_interior_skeletonNeighborhood`:
  {forward}`TauCeti.skeletonNeighborhood` of $`C` and $`n` is a neighbourhood of $`X^{n-1}` in
  $`X^n`.
* {forward}`TauCeti.skeletonNeighborhoodHomotopy_apply_of_mem`: the homotopy fixes $`X^{n-1}`.
* {forward}`TauCeti.skeletonNeighborhoodHomotopy_mem`: the homotopy keeps
  {forward}`TauCeti.skeletonNeighborhood` of $`C` and $`n` inside itself.
* {forward}`TauCeti.skeletonNeighborhoodEndpoint_mem`: its endpoint sends
  {forward}`TauCeti.skeletonNeighborhood` of $`C` and $`n` into $`X^{n-1}`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.1 (good pairs) and Section 2.2, Lemma 2.34, whose proof uses that $`(X^n, X^{n-1})` is a
  good pair.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex unitInterval

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The {lean}`n`-skeleton $`X^n = \operatorname{skeletonLT}(C, n + 1)` of a relative CW complex
with the inner half $`\operatorname{map}(n, j)[\operatorname{ball}(0, 2^{-1})]` of every open
{lean}`n`-cell removed: $`X^{n-1} = \operatorname{skeletonLT}(C, n)` together with the outer halves
of the open {lean}`n`-cells. It is a neighbourhood of $`X^{n-1}` in $`X^n`
({forward}`TauCeti.skeletonLT_subset_interior_skeletonNeighborhood`) which deformation retracts onto
$`X^{n-1}` through {forward}`TauCeti.skeletonNeighborhoodHomotopy`. -/
def skeletonNeighborhood (n : ℕ) : Set X :=
  (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) \ ⋃ j : cell C n, map n j '' ball 0 2⁻¹

variable {C}

lemma mem_skeletonNeighborhood {n : ℕ} {x : X} :
    x ∈ skeletonNeighborhood C n ↔ x ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) ∧
      ∀ (j : cell C n) (y : Fin n → ℝ), ‖y‖ < 2⁻¹ → map n j y ≠ x := by
  simp [skeletonNeighborhood]

variable (C)

lemma skeletonNeighborhood_subset_skeletonLT_succ (n : ℕ) :
    skeletonNeighborhood C n ⊆ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) :=
  sdiff_subset

variable {C}

lemma skeletonLT_subset_skeletonNeighborhood (n : ℕ) :
    (skeletonLT C (n : ℕ∞) : Set X) ⊆ skeletonNeighborhood C n := by
  refine fun x hx ↦ mem_skeletonNeighborhood.2 ⟨skeletonLT_mono (mod_cast n.le_succ) hx, ?_⟩
  rintro j y hy rfl
  exact map_notMem_skeletonLT j (hy.trans (by norm_num)) hx

/-- *The closed cores of the open {lean}`n`-cells form a closed set*: for $`r < 1`, the union over
all {lean}`n`-cells of the images of the closed ball of radius {lean}`r` under the characteristic
maps is closed. Each core lies in its open cell. A closed cell of dimension {lean}`n` meets the
union only in its own compact core; open cells of other dimensions are disjoint from it. -/
theorem isClosed_iUnion_map_closedBall (n : ℕ) {r : ℝ} (hr : r < 1) :
    IsClosed (⋃ j : cell C n, map n j '' closedBall 0 r) := by
  have hcore (j : cell C n) : map n j '' closedBall 0 r ⊆ openCell n j :=
    image_mono (closedBall_subset_ball hr)
  refine isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := C) ?_ ?_
    fun m _ i ↦ ?_
  · exact iUnion_subset fun j ↦ (hcore j).trans (openCell_subset_complex n j)
  · convert isClosed_empty
    refine eq_empty_of_forall_notMem fun x ⟨hx, hxD⟩ ↦ ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact (disjointBase n j).notMem_of_mem_left (hcore j hj) hxD
  by_cases hm : m = n
  · subst hm
    right
    -- Only the core of `i` meets the closed cell of `i`: a point of another open `m`-cell lies
    -- neither in the open cell of `i` nor in its frontier, which is in `skeletonLT C m`.
    convert (isCompact_closedBall (0 : Fin m → ℝ) r |>.image_of_continuousOn
      ((continuousOn m i).mono (closedBall_subset_closedBall hr.le))).isClosed using 1
    refine subset_antisymm (fun x ⟨hx, hxi⟩ ↦ ?_) fun x hx ↦
      ⟨mem_iUnion.2 ⟨i, hx⟩, openCell_subset_closedCell m i (hcore i hx)⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    rw [← cellFrontier_union_openCell_eq_closedCell] at hxi
    obtain hxi | hxi := hxi
    · exact absurd (hcore j hj) fun h ↦ (disjoint_skeletonLT_openCell le_rfl).notMem_of_mem_left
        (cellFrontier_subset_skeletonLT m i hxi) h
    · obtain rfl : j = i := by
        by_contra hne
        exact (disjoint_openCell_of_ne (by simpa using hne)).notMem_of_mem_left (hcore j hj) hxi
      exact hj
  · left
    refine disjoint_iUnion_left.2 fun j ↦ ((disjoint_openCell_of_ne ?_).mono_left (hcore j))
    simp [Ne.symm hm]

variable (C) in
/-- *{lean}`TauCeti.skeletonNeighborhood C n` is a neighbourhood of
$`X^{n-1} = \operatorname{skeletonLT}(C, n)` in $`X^n = \operatorname{skeletonLT}(C, n + 1)`.* -/
theorem skeletonLT_subset_interior_skeletonNeighborhood (n : ℕ) :
    (Subtype.val ⁻¹' (skeletonLT C n : Set X) : Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) ⊆
      interior (Subtype.val ⁻¹' skeletonNeighborhood C n) := by
  -- The complement of the closed cores of radius `2⁻¹` is open, contains `skeletonLT C n`, and
  -- lies in `TauCeti.skeletonNeighborhood C n`.
  have hK := isClosed_iUnion_map_closedBall (C := C) n (r := 2⁻¹) (by norm_num)
  refine fun x hx ↦ interior_maximal (t := (Subtype.val ⁻¹'
    (⋃ j : cell C n, map n j '' closedBall 0 2⁻¹))ᶜ) (fun y hy ↦ ?_)
    (hK.preimage continuous_subtypeVal).isOpen_compl ?_
  · refine mem_skeletonNeighborhood.2 ⟨y.property, fun j z hz h ↦ hy (mem_iUnion.2 ⟨j, z, ?_, h⟩)⟩
    exact mem_closedBall_zero_iff.2 hz.le
  · rintro hx'
    obtain ⟨j, y, hy, hxy⟩ := mem_iUnion.1 hx'
    exact map_notMem_skeletonLT j ((mem_closedBall_zero_iff.1 hy).trans_lt (by norm_num))
      (hxy ▸ hx)

/-- The radial push {lean}`TauCeti.radialPush (E := Fin n → ℝ) 2⁻¹` of the closed unit ball, as a
continuous map. -/
private def radialPushMap (n : ℕ) : C(I × (Fin n → ℝ), Fin n → ℝ) :=
  ⟨fun q ↦ radialPush 2⁻¹ q.1 q.2, continuous_radialPush (by norm_num)⟩

private lemma radialPushMap_of_norm_eq_one (n : ℕ) (t : I) (y : Fin n → ℝ) (hy : ‖y‖ = 1) :
    radialPushMap n (t, y) = y :=
  radialPush_of_norm_eq_one (by norm_num) (by norm_num) t hy

private lemma norm_radialPushMap_le_one (n : ℕ) (t : I) (y : Fin n → ℝ) (hy : ‖y‖ ≤ 1) :
    ‖radialPushMap n (t, y)‖ ≤ 1 :=
  norm_radialPush_le_one t hy

omit [T2Space X] in
/-- Through the characteristic map of an {lean}`n`-cell, the radial push of the cells is the radial
push of the closed unit ball. -/
private lemma cellDeformation_radialPushMap_map {n : ℕ} (t : I) (j : cell C n) {y : Fin n → ℝ}
    (hy : ‖y‖ ≤ 1) :
    cellDeformation (univ : Set (cell C n)) (radialPushMap n) (t, map n j y) =
      map n j (radialPush 2⁻¹ t y) :=
  cellDeformation_map (radialPushMap_of_norm_eq_one n) (mem_univ j) t hy

/-- A point of a closed {lean}`n`-cell belongs to the skeletal neighborhood exactly when it lies
outside the inner half of its cell. -/
@[simp]
lemma map_mem_skeletonNeighborhood_iff {n : ℕ} (j : cell C n) {y : Fin n → ℝ}
    (hy : ‖y‖ ≤ 1) : map n j y ∈ skeletonNeighborhood C n ↔ (2 : ℝ)⁻¹ ≤ ‖y‖ := by
  rcases hy.lt_or_eq with hy | hy
  · constructor
    · intro h
      exact not_lt.1 fun hlt ↦ (mem_skeletonNeighborhood.1 h).2 j y hlt rfl
    · intro h
      refine mem_skeletonNeighborhood.2 ⟨map_mem_skeletonLT_succ j hy.le, ?_⟩
      intro i z hz heq
      obtain ⟨_, rfl⟩ := (map_eq_map_iff (hz.le.trans (by norm_num)) hy).1 heq
      exact (not_lt.2 h) hz
  · -- A point of the boundary sphere lands in the cell frontier, inside `Xⁿ⁻¹`.
    refine iff_of_true (skeletonLT_subset_skeletonNeighborhood n ?_) (by rw [hy]; norm_num)
    exact map_mem_skeletonLT_of_norm_eq_one j hy

variable (C) in
/-- The radial push of the {lean}`n`-cells as a homotopy of {lean}`skeletonLT C (n + 1)`. -/
private def pushMap (n : ℕ) :
    C(I × (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X), (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) :=
  ⟨fun p ↦ ⟨cellDeformation (univ : Set (cell C n)) (radialPushMap n) (p.1, p.2),
      cellDeformation_mem (norm_radialPushMap_le_one n) p.1 p.2.property⟩,
    (continuous_cellDeformation univ (radialPushMap_of_norm_eq_one n)
      (norm_radialPushMap_le_one n)).subtype_mk _⟩

private lemma pushMap_apply_coe {n : ℕ} (p : I × (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) :
    (pushMap C n p : X) =
      cellDeformation (univ : Set (cell C n)) (radialPushMap n) (p.1, (p.2 : X)) :=
  (rfl)

variable (C) in
/-- The endpoint of {forward}`TauCeti.skeletonNeighborhoodHomotopy`: the self-map of
$`X^n = \operatorname{skeletonLT}(C, n + 1)` which pushes the outer half of every open
{lean}`n`-cell onto its boundary and expands the inner half over the whole cell. It sends
{lean}`TauCeti.skeletonNeighborhood C n` into $`X^{n-1} = \operatorname{skeletonLT}(C, n)`. -/
def skeletonNeighborhoodEndpoint (n : ℕ) :
    C(skeletonLT C ((n + 1 : ℕ) : ℕ∞), skeletonLT C ((n + 1 : ℕ) : ℕ∞)) :=
  (pushMap C n).curry 1

variable (C) in
/-- The radial deformation of the {lean}`n`-skeleton $`X^n = \operatorname{skeletonLT}(C, n + 1)` of
a relative CW complex: inside each closed {lean}`n`-cell, read through the characteristic map, it
moves $`y` along the segment from $`y` to $`2 \cdot y` if $`\|y\| \le 2^{-1}` and to
$`\|y\|^{-1} \cdot y` otherwise. It fixes $`X^{n-1} = \operatorname{skeletonLT}(C, n)`, keeps
{lean}`TauCeti.skeletonNeighborhood C n` inside itself, and ends at
{lean}`TauCeti.skeletonNeighborhoodEndpoint C n`. -/
def skeletonNeighborhoodHomotopy (n : ℕ) :
    (ContinuousMap.id _).Homotopy (skeletonNeighborhoodEndpoint C n) where
  toContinuousMap := pushMap C n
  map_zero_left x := by
    refine Subtype.ext ?_
    obtain hx | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_succ_iff.1 x.property
    · exact cellDeformation_of_mem_skeletonLT hx
    · rw [ContinuousMap.toFun_eq_coe, pushMap_apply_coe, ContinuousMap.id_apply, ← hxy,
        cellDeformation_radialPushMap_map 0 j hy.le, radialPush_zero]
  map_one_left _ := rfl

private lemma coe_skeletonNeighborhoodHomotopy_apply {n : ℕ} (t : I)
    (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) :
    (skeletonNeighborhoodHomotopy C n (t, x) : X) =
      cellDeformation (univ : Set (cell C n)) (radialPushMap n) (t, (x : X)) :=
  (rfl)

/-- On a closed {lean}`n`-cell, the skeletal deformation is the straight-line homotopy
{lean}`TauCeti.radialPush (E := Fin n → ℝ) 2⁻¹` to the scaled radial retraction, read through the
characteristic map. -/
lemma skeletonNeighborhoodHomotopy_map {n : ℕ} (t : I) (j : cell C n)
    {y : Fin n → ℝ} (hy : ‖y‖ ≤ 1)
    (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) (hx : (x : X) = map n j y) :
    ((skeletonNeighborhoodHomotopy C n (t, x) : X)) = map n j (radialPush 2⁻¹ t y) := by
  rw [coe_skeletonNeighborhoodHomotopy_apply, hx, cellDeformation_radialPushMap_map t j hy]

/-- The deformation fixes $`X^{n-1} = \operatorname{skeletonLT}(C, n)` pointwise. -/
@[simp]
lemma skeletonNeighborhoodHomotopy_apply_of_mem {n : ℕ} (t : I)
    (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) (hx : (x : X) ∈ (skeletonLT C n : Set X)) :
    skeletonNeighborhoodHomotopy C n (t, x) = x :=
  Subtype.ext (cellDeformation_of_mem_skeletonLT hx)

/-- The endpoint of the deformation fixes $`X^{n-1} = \operatorname{skeletonLT}(C, n)` pointwise. -/
@[simp]
lemma skeletonNeighborhoodEndpoint_apply_of_mem {n : ℕ}
    (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
    (hx : (x : X) ∈ (skeletonLT C n : Set X)) :
    skeletonNeighborhoodEndpoint C n x = x := by
  rw [← (skeletonNeighborhoodHomotopy C n).apply_one,
    skeletonNeighborhoodHomotopy_apply_of_mem 1 x hx]

/-- The deformation keeps {lean}`TauCeti.skeletonNeighborhood C n` inside itself at every time. -/
lemma skeletonNeighborhoodHomotopy_mem {n : ℕ} (t : I)
    (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
    (hx : (x : X) ∈ skeletonNeighborhood C n) :
    (skeletonNeighborhoodHomotopy C n (t, x) : X) ∈ skeletonNeighborhood C n := by
  obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_succ_iff.1 x.property
  · rw [skeletonNeighborhoodHomotopy_apply_of_mem t x hx']
    exact hx
  have hy2 : (2 : ℝ)⁻¹ ≤ ‖y‖ := not_lt.1 fun h ↦ (mem_skeletonNeighborhood.1 hx).2 j y h hxy
  rw [coe_skeletonNeighborhoodHomotopy_apply, ← hxy,
    cellDeformation_radialPushMap_map t j hy.le]
  have hz : ‖y‖ ≤ ‖radialPush 2⁻¹ t y‖ :=
    norm_le_norm_radialPush (by norm_num) (by norm_num) t hy.le
  rcases (norm_radialPush_le_one (r := 2⁻¹) t hy.le).lt_or_eq with
      hz1 | hz1
  · refine mem_skeletonNeighborhood.2 ⟨map_mem_skeletonLT_succ j hz1.le, fun i w hw h ↦ ?_⟩
    obtain ⟨-, rfl⟩ := (map_eq_map_iff (hw.le.trans (by norm_num)) hz1).1 h
    linarith
  · exact skeletonLT_subset_skeletonNeighborhood n
      (map_mem_skeletonLT_of_norm_eq_one j hz1)

/-- The endpoint of the deformation sends {lean}`TauCeti.skeletonNeighborhood C n` into
$`X^{n-1} = \operatorname{skeletonLT}(C, n)`. -/
lemma skeletonNeighborhoodEndpoint_mem {n : ℕ} (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
    (hx : (x : X) ∈ skeletonNeighborhood C n) :
    (skeletonNeighborhoodEndpoint C n x : X) ∈ (skeletonLT C n : Set X) := by
  obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_succ_iff.1 x.property
  · rw [← (skeletonNeighborhoodHomotopy C n).apply_one,
      skeletonNeighborhoodHomotopy_apply_of_mem 1 x hx']
    exact hx'
  have hy2 : (2 : ℝ)⁻¹ ≤ ‖y‖ := not_lt.1 fun h ↦ (mem_skeletonNeighborhood.1 hx).2 j y h hxy
  rw [← (skeletonNeighborhoodHomotopy C n).apply_one, coe_skeletonNeighborhoodHomotopy_apply, ← hxy,
    cellDeformation_radialPushMap_map 1 j hy.le]
  exact map_mem_skeletonLT_of_norm_eq_one j (norm_radialPush_one (by norm_num) hy2)

variable (C) in
/-- *The skeletal neighbourhood deforms onto the $`(n-1)`-skeleton relative to it.* The deformation
{name}`TauCeti.skeletonNeighborhoodHomotopy` of $`X^n`, read on the points of
$`N` = {lean}`TauCeti.skeletonNeighborhood C n`, is a homotopy relative to
$`X^{n-1} = \operatorname{skeletonLT}(C, n)` from the identity of $`N` to a map with values in
$`X^{n-1}`. -/
def skeletonNeighborhoodHomotopyRel (n : ℕ) :
    (ContinuousMap.id (skeletonNeighborhood C n)).HomotopyRel
      ⟨fun x ↦ ⟨skeletonNeighborhoodEndpoint C n ⟨x, skeletonNeighborhood_subset_skeletonLT_succ C n
          x.property⟩, skeletonLT_subset_skeletonNeighborhood n (skeletonNeighborhoodEndpoint_mem _
              x.property)⟩,
        by fun_prop⟩
      (Subtype.val ⁻¹' (skeletonLT C n : Set X)) where
  toFun z := ⟨skeletonNeighborhoodHomotopy C n
      (z.1, ⟨z.2, skeletonNeighborhood_subset_skeletonLT_succ C n z.2.property⟩),
    skeletonNeighborhoodHomotopy_mem _ _ z.2.property⟩
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext <| by
    -- Read the deformation of `Xⁿ` on the points of `N`, as points of `X`.
    change (skeletonNeighborhoodHomotopy C n (0, _) : X) = x
    rw [ContinuousMap.Homotopy.apply_zero]
    rfl
  map_one_left x := Subtype.ext <| by
    -- As above, read the deformation on the points of `N`.
    change (skeletonNeighborhoodHomotopy C n (1, _) : X) = skeletonNeighborhoodEndpoint C n _
    rw [ContinuousMap.Homotopy.apply_one]
  prop' t x hx := Subtype.ext <| by
    -- As above, read the deformation on the points of `N`.
    change (skeletonNeighborhoodHomotopy C n (t, _) : X) = x
    rw [skeletonNeighborhoodHomotopy_apply_of_mem t
      ⟨x.val, skeletonNeighborhood_subset_skeletonLT_succ C n x.property⟩ (by exact hx)]

/-- {lean}`TauCeti.skeletonNeighborhoodHomotopyRel C n` is the deformation
{lean}`TauCeti.skeletonNeighborhoodHomotopy C n` of $`X^n`, read on the points of
{lean}`TauCeti.skeletonNeighborhood C n`. -/
@[simp]
lemma coe_skeletonNeighborhoodHomotopyRel_apply {n : ℕ} (t : I)
    (x : skeletonNeighborhood C n) :
    (skeletonNeighborhoodHomotopyRel C n (t, x) : X) =
      skeletonNeighborhoodHomotopy C n
        (t, ⟨x, skeletonNeighborhood_subset_skeletonLT_succ C n x.property⟩) :=
  (rfl)

end TauCeti
