/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.WarsawCircle.Basic
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.Topology.UnitInterval.PathConnected
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy groups and non-contractibility of the Warsaw circle

The Warsaw circle {name}`TauCeti.WarsawCircle` is the standard counterexample showing that
Whitehead's theorem ({name}`ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv`,
{name}`TauCeti.contractibleSpace_of_subsingleton_homotopyGroup`) and the uniqueness of $`K(G, 1)`
spaces
({name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness")}`TauCeti.IsAspherical.exists_homotopyEquiv`)
genuinely require CW type.

On the one hand, every continuous map from a compact locally path-connected space $`K` into
{forward_lean (ns := TauCeti.WarsawCircle)}`WarsawCircle` lifts uniquely along
{name (full := TauCeti.WarsawCircle.ofHalfLine)}`WarsawCircle.ofHalfLine` to the convex half-line
$`[0, \infty)`
({name (full := TauCeti.WarsawCircle.existsUnique_lift_ofHalfLine)}`WarsawCircle.existsUnique_lift_ofHalfLine`).
Straight-line interpolation in $`[0, \infty)` therefore makes any two maps $`f_0`, $`f_1` in
{forward_lean (ns := TauCeti.WarsawCircle)}`C(K, WarsawCircle)` agreeing on a subset
$`S \subseteq K` homotopic relative to $`S`
({forward (full := TauCeti.WarsawCircle.homotopicRel_of_eqOn)}`WarsawCircle.homotopicRel_of_eqOn`).
Taking $`K = I` and $`K = I^N` shows that {forward_lean (ns := TauCeti.WarsawCircle)}`WarsawCircle`
is simply connected and that
{forward_lean (ns := TauCeti.WarsawCircle)}`HomotopyGroup N WarsawCircle w` is a subsingleton for
every indexing type $`N` and base point $`w`. Hence
{forward_lean (ns := TauCeti.WarsawCircle)}`WarsawCircle` is aspherical
({forward (full := TauCeti.WarsawCircle.isAspherical)}`WarsawCircle.isAspherical`), is an
Eilenberg--Mac Lane space of type $`K(G, 1)` for every trivial group $`G`
({forward (full := TauCeti.WarsawCircle.isEilenbergMacLaneSpaceOne)}`WarsawCircle.isEilenbergMacLaneSpaceOne`),
and every map in either direction between {forward_lean (ns := TauCeti.WarsawCircle)}`WarsawCircle`
and a contractible space is a weak homotopy equivalence by
{name}`ContinuousMap.isWeakHomotopyEquivalence_of_subsingleton_homotopyGroup`.

On the other hand, collapsing the vertical limit segment $`\{0\} \times [-1, 1]` to $`0` defines a
surjective quotient map
{forward_lean (ns := TauCeti.WarsawCircle)}`(WarsawCircle.collapse : C(WarsawCircle, AddCircle (1 : ℝ)))`
that is *not* nullhomotopic
({forward (full := TauCeti.WarsawCircle.not_nullhomotopic_collapse)}`WarsawCircle.not_nullhomotopic_collapse`).
Indeed, by homotopy lifting along the universal cover {lean}`ℝ → AddCircle (1 : ℝ)`, a nullhomotopy
of {forward (full := TauCeti.WarsawCircle.collapse)}`collapse` would yield a continuous lift
{forward_lean (ns := TauCeti.WarsawCircle)}`(g : C(WarsawCircle, ℝ))`. Connectedness forces
{forward_lean (ns := TauCeti.WarsawCircle)}`g ∘ ofHalfLine` to be a constant $`c` on $`[0, 2]`, to
reach $`c + 1/2` at the junction $`t = 5`, and to equal $`c + 1 - (2 \cdot (t - 4))^{-1}` on
$`[5, \infty)`. Along $`t_n = 4 + 2\pi(n + 1) \to \infty`, the points
$`\operatorname{ofHalfLine}(t_n)` converge in
{forward_lean (ns := TauCeti.WarsawCircle)}`WarsawCircle` to
{name (full := TauCeti.WarsawCircle.origin)}`WarsawCircle.origin`, which is
$`\operatorname{ofHalfLine}(1)`, forcing $`c = c + 1`. Consequently
{forward_lean (ns := TauCeti.WarsawCircle)}`WarsawCircle` is neither contractible
({forward (full := TauCeti.WarsawCircle.not_contractibleSpace)}`WarsawCircle.not_contractibleSpace`)
nor of CW type ({forward (full := TauCeti.WarsawCircle.not_cwType)}`WarsawCircle.not_cwType`), and
pairing {forward_lean (ns := TauCeti.WarsawCircle)}`WarsawCircle` with {name}`Unit` shows that
{forward_lean (ns := TauCeti.WarsawCircle)}`CWType` on only the source or only the target does not
suffice in Whitehead's theorem
({forward}`TauCeti.exists_isWeakHomotopyEquivalence_cwType_left_isEmpty_homotopyEquiv`,
{forward}`TauCeti.exists_isWeakHomotopyEquivalence_cwType_right_isEmpty_homotopyEquiv`).

## Main definitions

* {forward}`TauCeti.WarsawCircle.homotopyRelOfEqOn`: relative homotopy between maps from a compact
  locally path-connected space into {forward_lean (ns := TauCeti.WarsawCircle)}`WarsawCircle`
  agreeing on $`S`.
* {forward}`TauCeti.WarsawCircle.collapse`: the quotient map
  {forward_lean (ns := TauCeti.WarsawCircle)}`C(WarsawCircle, AddCircle (1 : ℝ))` collapsing
  {forward_lean (ns := TauCeti.WarsawCircle)}`warsawCircleLimitSegment` to $`0`.

## Main results

* {lean}`SimplyConnectedSpace TauCeti.WarsawCircle` and
  {forward_lean}`Subsingleton (HomotopyGroup N TauCeti.WarsawCircle w)`: simple connectedness and
  vanishing of all cubical homotopy groups.
* {forward}`TauCeti.WarsawCircle.isAspherical` and
  {forward}`TauCeti.WarsawCircle.isEilenbergMacLaneSpaceOne`:
  {forward_lean (ns := TauCeti.WarsawCircle)}`WarsawCircle` is aspherical and a $`K(1, 1)` space.
* {forward}`TauCeti.WarsawCircle.isQuotientMap_collapse` and
  {forward}`TauCeti.WarsawCircle.collapse_eq_collapse_iff`:
  {forward (full := TauCeti.WarsawCircle.collapse)}`collapse` identifies {lean}`AddCircle (1 : ℝ)`
  with the quotient of {forward_lean (ns := TauCeti.WarsawCircle)}`WarsawCircle` collapsing the
  vertical limit segment.
* {forward}`TauCeti.WarsawCircle.not_nullhomotopic_collapse`,
  {forward}`TauCeti.WarsawCircle.not_contractibleSpace`, and
  {forward}`TauCeti.WarsawCircle.not_cwType`:
  {forward (full := TauCeti.WarsawCircle.collapse)}`collapse` is essential, so
  {forward_lean (ns := TauCeti.WarsawCircle)}`WarsawCircle` is neither contractible nor of CW type.
* {forward}`TauCeti.exists_isWeakHomotopyEquivalence_cwType_left_isEmpty_homotopyEquiv` and
  {forward}`TauCeti.exists_isWeakHomotopyEquivalence_cwType_right_isEmpty_homotopyEquiv`:
  {forward_lean (ns := TauCeti.WarsawCircle)}`CWType` on only the source or only the target does not
  suffice in Whitehead's theorem.

## References

* R. Schwamberger and R. M. Vogt, _Dold spaces in homotopy theory_, Algebr. Geom. Topol. *9*
  (2009), 1585--1622.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 1.3 and Section 4.1.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ContinuousMap Topology.Homotopy unitInterval

namespace TauCeti.WarsawCircle

/-! ### Weak contractibility via lifting to $`[0, \infty)` -/

/-- *Relative homotopy via $`[0, \infty)`.* Any two continuous maps from a compact locally
path-connected space {lean}`K` into {name}`WarsawCircle` that agree on {lean}`S : Set K` are joined
by a canonical homotopy relative to {lean}`S`, obtained by pushing forward straight-line
interpolation between their lifts in $`[0, \infty)`. -/
def homotopyRelOfEqOn {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [LocallyPathConnectedSpace K] {f₀ f₁ : C(K, WarsawCircle)} {S : Set K}
    (hS : S.EqOn f₀ f₁) : f₀.HomotopyRel f₁ S where
  toContinuousMap := ofHalfLine.comp
    { toFun := fun sk : I × K ↦
        ⟨(1 - (sk.1 : ℝ)) * (liftOfHalfLine f₀ sk.2 : ℝ) +
          (sk.1 : ℝ) * (liftOfHalfLine f₁ sk.2 : ℝ),
          mem_Ici.mpr (add_nonneg
            (mul_nonneg (sub_nonneg.mpr sk.1.property.2) (liftOfHalfLine f₀ sk.2).property)
            (mul_nonneg sk.1.property.1 (liftOfHalfLine f₁ sk.2).property))⟩
      continuous_toFun := by fun_prop }
  map_zero_left k := by
    simp
  map_one_left k := by
    simp
  prop' s k hk := by
    have hlift : liftOfHalfLine f₀ k = liftOfHalfLine f₁ k :=
      ofHalfLine_injective (by simp [hS hk])
    have hline :
        (⟨(1 - (s : ℝ)) * (liftOfHalfLine f₀ k : ℝ) + (s : ℝ) * (liftOfHalfLine f₁ k : ℝ),
          mem_Ici.mpr (add_nonneg
            (mul_nonneg (sub_nonneg.mpr s.property.2) (liftOfHalfLine f₀ k).property)
            (mul_nonneg s.property.1 (liftOfHalfLine f₁ k).property))⟩ : Ici (0 : ℝ)) =
        liftOfHalfLine f₀ k := by
      ext; dsimp; rw [hlift]; ring
    simp [hline]

/-- Evaluation formula for {name}`homotopyRelOfEqOn`: at $`(s, k)`, it applies {name}`ofHalfLine` to
the straight-line interpolation between {lean}`liftOfHalfLine f₀ k` and {lean}`liftOfHalfLine f₁ k`
in $`[0, \infty)`. -/
theorem homotopyRelOfEqOn_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [LocallyPathConnectedSpace K] {f₀ f₁ : C(K, WarsawCircle)} {S : Set K}
    (hS : S.EqOn f₀ f₁) (s : I) (k : K) :
    homotopyRelOfEqOn hS (s, k) =
      ofHalfLine
        ⟨(1 - (s : ℝ)) * (liftOfHalfLine f₀ k : ℝ) + (s : ℝ) * (liftOfHalfLine f₁ k : ℝ),
          mem_Ici.mpr (add_nonneg
            (mul_nonneg (sub_nonneg.mpr s.property.2) (liftOfHalfLine f₀ k).property)
            (mul_nonneg s.property.1 (liftOfHalfLine f₁ k).property))⟩ :=
  (rfl)

/-- Two continuous maps from a compact locally path-connected space into {name}`WarsawCircle`
agreeing on {lean}`S` are homotopic relative to {lean}`S`. -/
theorem homotopicRel_of_eqOn {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [LocallyPathConnectedSpace K] {f₀ f₁ : C(K, WarsawCircle)} {S : Set K}
    (hS : S.EqOn f₀ f₁) : f₀.HomotopicRel f₁ S :=
  ⟨homotopyRelOfEqOn hS⟩

/-- Any two continuous maps from a compact locally path-connected space into {name}`WarsawCircle`
are homotopic. -/
theorem homotopic_of_compactSpace {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [LocallyPathConnectedSpace K] (f₀ f₁ : C(K, WarsawCircle)) : f₀.Homotopic f₁ :=
  ⟨(homotopyRelOfEqOn (S := ∅) (eqOn_empty f₀ f₁)).toHomotopy⟩

/-- Every continuous map from a compact locally path-connected space into {name}`WarsawCircle` is
nullhomotopic. -/
theorem nullhomotopic_of_compactSpace {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [LocallyPathConnectedSpace K] (f : C(K, WarsawCircle)) : f.Nullhomotopic :=
  ⟨basepoint, homotopic_of_compactSpace f (ContinuousMap.const K basepoint)⟩

/-- *The Warsaw circle is simply connected.* -/
instance instSimplyConnectedSpace : SimplyConnectedSpace WarsawCircle := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, fun {x y} p₁ p₂ ↦ ?_⟩
  refine homotopicRel_of_eqOn (f₀ := p₁.toContinuousMap) (f₁ := p₂.toContinuousMap) ?_
  rintro s (rfl | rfl) <;> simp

/-- *All cubical homotopy groups of the Warsaw circle are trivial*, for any indexing type {lean}`N`
of cube directions and any base point {lean}`w`. -/
instance instSubsingletonHomotopyGroup (N : Type*) (w : WarsawCircle) :
    Subsingleton (HomotopyGroup N WarsawCircle w) :=
  ⟨Quotient.ind₂ fun p q ↦ Quotient.sound <| homotopicRel_of_eqOn fun y hy ↦
    (GenLoop.boundary p y hy).trans (GenLoop.boundary q y hy).symm⟩

/-- *The Warsaw circle is aspherical* at every base point. -/
theorem isAspherical (w : WarsawCircle) : IsAspherical WarsawCircle w :=
  IsAspherical.mk inferInstance fun _ ↦ inferInstance

/-- *The Warsaw circle is an Eilenberg--Mac Lane space of type $`K(G, 1)`* for every trivial group
{lean}`G`. -/
theorem isEilenbergMacLaneSpaceOne (G : Type*) [Group G] [Subsingleton G] (w : WarsawCircle) :
    IsEilenbergMacLaneSpaceOne G WarsawCircle w :=
  IsEilenbergMacLaneSpaceOne.mk (isAspherical w)
    ⟨MulEquiv.ofBijective (1 : FundamentalGroup WarsawCircle w →* G) (bijective_of_subsingleton' _)⟩

/-! ### The quotient map {forward}`WarsawCircle.collapse` onto {lean}`AddCircle (1 : ℝ)` -/

/-- Phase function on {name}`warsawCircleSineCurve`: maps $`x \in [0, 1]` to
$`1 - x / 2 \in [1/2, 1]`, sending the vertical limit segment $`x = 0` to
$`1 \equiv 0 (\operatorname{mod}(1))` and $`(1, \sin 1)` to $`1/2`. -/
private def sinePhase (p : ℝ × ℝ) : ℝ :=
  1 - p.1 / 2

/-- Polynomial phase function on {name}`warsawCircleClosingArc`: maps $`(0, -1)` to $`0` and
increases strictly along the three segments of the closing arc to $`1/2` at $`(1, \sin 1)`. -/
private def arcPhase (p : ℝ × ℝ) : ℝ :=
  (p.1 + 1 + (1 - 2 * p.1) * (-2 - p.2)) / (2 * (4 + Real.sin 1))

/-- {name}`sinePhase` evaluates to $`1` along the vertical axis $`x = 0`. -/
private theorem sinePhase_zero_fst (y : ℝ) : sinePhase (0, y) = 1 := by
  simp [sinePhase]

/-- {name}`sinePhase` evaluates to $`1 / 2` along the vertical line $`x = 1`. -/
private theorem sinePhase_one_fst (y : ℝ) : sinePhase (1, y) = 1 / 2 := by
  simp [sinePhase]; norm_num

/-- {name}`arcPhase` vanishes at $`(0, -1)`. -/
private theorem arcPhase_zero_neg_one : arcPhase (0, -1) = 0 := by
  unfold arcPhase; dsimp; norm_num

/-- {lean}`Real.sin 1 + 2` is strictly positive, since $`-1 \le \sin 1`. -/
private theorem sin_one_add_two_pos : 0 < Real.sin 1 + 2 := by
  linarith [Real.neg_one_le_sin 1]

/-- {lean}`4 + Real.sin 1` is strictly positive, since $`0 < \sin 1 + 2`. -/
private theorem four_add_sin_one_pos : 0 < 4 + Real.sin 1 := by
  linarith [sin_one_add_two_pos]

/-- {name}`arcPhase` evaluates to $`1 / 2` at $`(1, \sin 1)`. -/
private theorem arcPhase_one_sin_one : arcPhase (1, Real.sin 1) = 1 / 2 := by
  unfold arcPhase
  dsimp
  have hnum : 1 + 1 + (1 - 2 * 1) * (-2 - Real.sin 1) = 4 + Real.sin 1 := by ring
  rw [hnum, mul_comm 2 (4 + Real.sin 1), div_mul_eq_div_div, div_self four_add_sin_one_pos.ne']

/-- At both junction points $`(0, -1)` and $`(1, \sin 1)` where {name}`warsawCircleSineCurve` meets
{name}`warsawCircleClosingArc`, {name}`sinePhase` and {name}`arcPhase` agree in
{lean}`AddCircle (1 : ℝ)`. -/
private theorem coe_sinePhase_eq_coe_arcPhase_of_mem_inter {p : ℝ × ℝ}
    (hp : p ∈ warsawCircleSineCurve ∩ warsawCircleClosingArc) :
    (sinePhase p : AddCircle (1 : ℝ)) = (arcPhase p : AddCircle (1 : ℝ)) := by
  rw [warsawCircleSineCurve_inter_warsawCircleClosingArc] at hp
  rcases hp with rfl | rfl
  · rw [sinePhase_zero_fst, arcPhase_zero_neg_one, AddCircle.coe_period, QuotientAddGroup.mk_zero]
  · rw [sinePhase_one_fst, arcPhase_one_sin_one]

/-- Glued raw phase map {lean}`ℝ × ℝ → AddCircle (1 : ℝ)`. -/
private def rawCollapse (p : ℝ × ℝ) : AddCircle (1 : ℝ) := by
  classical
  exact if p ∈ warsawCircleSineCurve then (sinePhase p : AddCircle (1 : ℝ))
    else (arcPhase p : AddCircle (1 : ℝ))

/-- Formula for {name}`rawCollapse` on {name}`warsawCircleSineCurve`. -/
private theorem rawCollapse_eq_of_mem_warsawCircleSineCurve {p : ℝ × ℝ}
    (hp : p ∈ warsawCircleSineCurve) :
    rawCollapse p = (sinePhase p : AddCircle (1 : ℝ)) := by
  simp [rawCollapse, hp]

/-- Formula for {name}`rawCollapse` on {name}`warsawCircleClosingArc`. -/
private theorem rawCollapse_eq_of_mem_warsawCircleClosingArc {p : ℝ × ℝ}
    (hp : p ∈ warsawCircleClosingArc) :
    rawCollapse p = (arcPhase p : AddCircle (1 : ℝ)) := by
  unfold rawCollapse
  split_ifs with hs
  · exact coe_sinePhase_eq_coe_arcPhase_of_mem_inter ⟨hs, hp⟩
  · rfl

/-- Continuity of {name}`rawCollapse` on {name}`warsawCircleSet` via the pasting lemma for closed
subsets. -/
private theorem continuousOn_rawCollapse : ContinuousOn rawCollapse warsawCircleSet := by
  have hs : ContinuousOn rawCollapse warsawCircleSineCurve :=
    ((continuous_quotient_mk'.comp (by unfold sinePhase; fun_prop)).continuousOn).congr
      fun _ hp ↦ rawCollapse_eq_of_mem_warsawCircleSineCurve hp
  have hc : ContinuousOn rawCollapse warsawCircleClosingArc :=
    ((continuous_quotient_mk'.comp (by unfold arcPhase; fun_prop)).continuousOn).congr
      fun _ hp ↦ rawCollapse_eq_of_mem_warsawCircleClosingArc hp
  rw [warsawCircleSet_eq_union]
  exact hs.union_of_isClosed hc isClosed_warsawCircleSineCurve isClosed_warsawCircleClosingArc

/-- *The canonical collapse map {lean}`C(WarsawCircle, AddCircle (1 : ℝ))`*, sending the vertical
limit segment $`\{0\} \times [-1, 1]` to $`0` and wrapping the rest of the Warsaw circle
homeomorphically around the punctured circle. -/
def collapse : C(WarsawCircle, AddCircle (1 : ℝ)) where
  toFun := warsawCircleSet.domRestrict rawCollapse
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp continuousOn_rawCollapse

/-- Pointwise evaluation of {name}`collapse` as {name}`rawCollapse` on the underlying point in
$`\mathbb{R} \times \mathbb{R}`. -/
private theorem collapse_apply (w : WarsawCircle) : collapse w = rawCollapse w :=
  rfl

/-- On {name}`warsawCircleSineCurve`, {name}`collapse` is $`1 - x / 2`, viewed in
{lean}`AddCircle (1 : ℝ)`. -/
theorem collapse_eq_of_mem_warsawCircleSineCurve {w : WarsawCircle}
    (hw : (w : ℝ × ℝ) ∈ warsawCircleSineCurve) :
    collapse w = ((1 - (w : ℝ × ℝ).1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [collapse_apply, rawCollapse_eq_of_mem_warsawCircleSineCurve hw, sinePhase]

/-- On {name}`warsawCircleClosingArc`, {name}`collapse` is given by the rational phase formula from
$`0` at $`(0, -1)` to $`1 / 2` at $`(1, \sin 1)`. -/
theorem collapse_eq_of_mem_warsawCircleClosingArc {w : WarsawCircle}
    (hw : (w : ℝ × ℝ) ∈ warsawCircleClosingArc) :
    collapse w =
      ((((w : ℝ × ℝ).1 + 1 + (1 - 2 * (w : ℝ × ℝ).1) * (-2 - (w : ℝ × ℝ).2)) /
        (2 * (4 + Real.sin 1)) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [collapse_apply, rawCollapse_eq_of_mem_warsawCircleClosingArc hw, arcPhase]

/-- On {name}`warsawCircleLimitSegment`, {name}`collapse` vanishes. -/
theorem collapse_eq_zero_of_mem_warsawCircleLimitSegment {w : WarsawCircle}
    (hw : (w : ℝ × ℝ) ∈ warsawCircleLimitSegment) : collapse w = 0 := by
  rw [collapse_eq_of_mem_warsawCircleSineCurve (mem_warsawCircleSineCurve_iff.mpr (Or.inl hw)),
    (mem_warsawCircleLimitSegment_iff.mp hw).1]
  simp

/-- At {lean}`(basepoint : ℝ × ℝ) = (0, -1)`, {name}`collapse` vanishes. -/
@[simp]
theorem collapse_basepoint : collapse basepoint = 0 :=
  collapse_eq_zero_of_mem_warsawCircleLimitSegment <| by
    rw [mem_warsawCircleLimitSegment_iff, coe_basepoint]; norm_num

/-- At {lean}`(origin : ℝ × ℝ) = (0, 0)`, {name}`collapse` vanishes. -/
@[simp]
theorem collapse_origin : collapse origin = 0 :=
  collapse_eq_zero_of_mem_warsawCircleLimitSegment <| by
    rw [mem_warsawCircleLimitSegment_iff, coe_origin]; norm_num

/-- At {lean}`(rightEndpoint : ℝ × ℝ) = (1, Real.sin 1)`, {name}`collapse` equals $`1 / 2`. -/
@[simp]
theorem collapse_rightEndpoint : collapse rightEndpoint = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  have hmem : (rightEndpoint : ℝ × ℝ) ∈ warsawCircleSineCurve :=
    mem_warsawCircleSineCurve_iff.mpr (Or.inr (mem_warsawCircleSineGraph_iff.mpr
      ⟨by rw [coe_rightEndpoint]; exact ⟨zero_lt_one, le_rfl⟩, by rw [coe_rightEndpoint]; simp⟩))
  rw [collapse_eq_of_mem_warsawCircleSineCurve hmem, coe_rightEndpoint]
  exact congrArg (QuotientAddGroup.mk' _) (by norm_num)

/-- Explicit real lift of {lean}`collapse (ofHalfLine t)` mapping $`[0, 2]` to $`0` and
$`(2, \infty)` strictly monotonically onto $`(0, 1)`. -/
private def halfLinePhase (t : Ici (0 : ℝ)) : ℝ :=
  if (t : ℝ) ≤ 2 then 0
  else if (t : ℝ) ≤ 5 then arcPhase (ofHalfLine t : ℝ × ℝ)
  else sinePhase (ofHalfLine t : ℝ × ℝ)

/-- {lean}`halfLinePhase t` lifts {lean}`collapse (ofHalfLine t)` to $`\mathbb{R}`. -/
private theorem coe_halfLinePhase (t : Ici (0 : ℝ)) :
    (halfLinePhase t : AddCircle (1 : ℝ)) = collapse (ofHalfLine t) := by
  unfold halfLinePhase
  split_ifs with h2 h5
  · rw [QuotientAddGroup.mk_zero, collapse_eq_zero_of_mem_warsawCircleLimitSegment
      (coe_ofHalfLine_mem_warsawCircleLimitSegment_of_le_two h2)]
  · rw [collapse_apply, rawCollapse_eq_of_mem_warsawCircleClosingArc
      (coe_ofHalfLine_mem_warsawCircleClosingArc_of_mem_Icc ⟨le_of_not_ge h2, h5⟩)]
  · rw [collapse_apply, rawCollapse_eq_of_mem_warsawCircleSineCurve
      (mem_warsawCircleSineCurve_iff.mpr
        (Or.inr (coe_ofHalfLine_mem_warsawCircleSineGraph_of_five_le (le_of_not_ge h5))))]

/-- Algebraic formula for {lean}`arcPhase (ofHalfLine t)` on $`[0, 4]` and $`(4, 5]`. -/
private theorem arcPhase_ofHalfLine_formula {t : Ici (0 : ℝ)} (ht5 : (t : ℝ) ≤ 5) :
    arcPhase (ofHalfLine t : ℝ × ℝ) =
      if (t : ℝ) ≤ 4 then ((t : ℝ) - 2) / (2 * (4 + Real.sin 1))
      else (2 + ((t : ℝ) - 4) * (Real.sin 1 + 2)) / (2 * (4 + Real.sin 1)) := by
  split_ifs with h4
  · rcases le_or_gt (t : ℝ) 3 with h3 | h3
    · rw [coe_ofHalfLine_of_le_three h3]; unfold arcPhase; dsimp; ring
    · rw [coe_ofHalfLine_of_mem_Icc_three_four ⟨h3.le, h4⟩]; unfold arcPhase; dsimp; ring
  · rw [coe_ofHalfLine_of_mem_Icc_four_five ⟨le_of_not_ge h4, ht5⟩]; unfold arcPhase; dsimp; ring

/-- For $`t > 2`, {lean}`halfLinePhase t` lies strictly between $`0` and $`1`. -/
private theorem halfLinePhase_mem_Ioo_of_two_lt {t : Ici (0 : ℝ)} (ht2 : 2 < (t : ℝ)) :
    halfLinePhase t ∈ Ioo (0 : ℝ) 1 := by
  have hL := four_add_sin_one_pos
  have hsin := sin_one_add_two_pos
  unfold halfLinePhase
  rw [ite_eq_right (not_le.mpr ht2)]
  split_ifs with h5
  · rw [arcPhase_ofHalfLine_formula h5]
    split_ifs with h4
    · exact ⟨div_pos (by linarith) (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith)⟩
    · refine ⟨div_pos (by nlinarith) (by positivity), (div_lt_one (by positivity)).mpr ?_⟩
      nlinarith
  · rw [coe_ofHalfLine_of_five_le (le_of_not_ge h5)]
    unfold sinePhase; dsimp
    have hinv_le : ((t : ℝ) - 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hinv_pos : 0 < ((t : ℝ) - 4)⁻¹ := inv_pos.mpr (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- Every value {lean}`halfLinePhase t` lies in the fundamental domain $`[0, 1)`. -/
private theorem halfLinePhase_mem_Ico (t : Ici (0 : ℝ)) : halfLinePhase t ∈ Ico (0 : ℝ) 1 := by
  rcases le_or_gt (t : ℝ) 2 with h2 | h2
  · simp [halfLinePhase, h2]
  · exact Ioo_subset_Ico_self (halfLinePhase_mem_Ioo_of_two_lt h2)

/-- {name}`halfLinePhase` is strictly monotone on $`(2, \infty)`. -/
private theorem strictMonoOn_halfLinePhase :
    StrictMonoOn halfLinePhase {t : Ici (0 : ℝ) | 2 < (t : ℝ)} := by
  intro s hs t ht hst
  have hs2 : 2 < (s : ℝ) := hs
  have ht2 : 2 < (t : ℝ) := ht
  have hst' : (s : ℝ) < (t : ℝ) := Subtype.coe_lt_coe.mpr hst
  have hL : 0 < 2 * (4 + Real.sin 1) := mul_pos two_pos four_add_sin_one_pos
  have hsin := sin_one_add_two_pos
  unfold halfLinePhase
  rw [ite_eq_right (not_le.mpr hs2), ite_eq_right (not_le.mpr ht2)]
  rcases le_or_gt (s : ℝ) 5 with hs5 | hs5 <;> rcases le_or_gt (t : ℝ) 5 with ht5 | ht5
  · simp only [hs5, ht5, ↓reduceIte]
    rw [arcPhase_ofHalfLine_formula hs5, arcPhase_ofHalfLine_formula ht5]
    split_ifs with hs4 ht4
    · exact div_lt_div_of_pos_right (by linarith) hL
    · exact div_lt_div_of_pos_right (by nlinarith) hL
    · linarith
    · exact div_lt_div_of_pos_right (by nlinarith) hL
  · simp only [hs5, not_le.mpr ht5, ↓reduceIte]
    rw [arcPhase_ofHalfLine_formula hs5, coe_ofHalfLine_of_five_le ht5.le]
    unfold sinePhase; dsimp
    have hle_half : (if (s : ℝ) ≤ 4 then ((s : ℝ) - 2) / (2 * (4 + Real.sin 1))
        else (2 + ((s : ℝ) - 4) * (Real.sin 1 + 2)) / (2 * (4 + Real.sin 1))) ≤ 1 / 2 := by
      split_ifs with hs4 <;> rw [div_le_iff₀ hL] <;> nlinarith
    have hgt_half : 1 / 2 < 1 - ((t : ℝ) - 4)⁻¹ / 2 := by
      have : ((t : ℝ) - 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    exact lt_of_le_of_lt hle_half hgt_half
  · linarith
  · simp only [not_le.mpr hs5, not_le.mpr ht5, ↓reduceIte]
    rw [coe_ofHalfLine_of_five_le hs5.le, coe_ofHalfLine_of_five_le ht5.le]
    unfold sinePhase; dsimp
    have : ((t : ℝ) - 4)⁻¹ < ((s : ℝ) - 4)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
    linarith

/-- *{lean}`collapse w = 0` if and only if {lean}`w` lies on the vertical limit segment
$`\{0\} \times [-1, 1]`.* -/
@[simp]
theorem collapse_eq_zero_iff {w : WarsawCircle} :
    collapse w = 0 ↔ (w : ℝ × ℝ) ∈ warsawCircleLimitSegment := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨t, rfl⟩ := ofHalfLine_surjective w
  rw [← coe_halfLinePhase, AddCircle.coe_eq_zero_iff_of_mem_Ico (halfLinePhase_mem_Ico t),
    coe_ofHalfLine_mem_warsawCircleLimitSegment_iff]
  rcases le_or_gt (t : ℝ) 2 with h2 | h2
  · simp [halfLinePhase, h2]
  · exact iff_of_false (halfLinePhase_mem_Ioo_of_two_lt h2).1.ne' (not_le.mpr h2)

/-- *Fibers of {name}`WarsawCircle.collapse`*: two points have the same image under {name}`collapse`
if and only if they are equal or both belong to {name}`warsawCircleLimitSegment`. -/
theorem collapse_eq_collapse_iff {w₁ w₂ : WarsawCircle} :
    collapse w₁ = collapse w₂ ↔
      w₁ = w₂ ∨
        ((w₁ : ℝ × ℝ) ∈ warsawCircleLimitSegment ∧ (w₂ : ℝ × ℝ) ∈ warsawCircleLimitSegment) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨t₁, rfl⟩ := ofHalfLine_surjective w₁
  obtain ⟨t₂, rfl⟩ := ofHalfLine_surjective w₂
  have hm₁ : halfLinePhase t₁ ∈ Ico (0 : ℝ) (0 + 1) := by simpa using halfLinePhase_mem_Ico t₁
  have hm₂ : halfLinePhase t₂ ∈ Ico (0 : ℝ) (0 + 1) := by simpa using halfLinePhase_mem_Ico t₂
  rw [← coe_halfLinePhase, ← coe_halfLinePhase,
    AddCircle.coe_eq_coe_iff_of_mem_Ico hm₁ hm₂,
    coe_ofHalfLine_mem_warsawCircleLimitSegment_iff,
    coe_ofHalfLine_mem_warsawCircleLimitSegment_iff]
  rcases le_or_gt (t₁ : ℝ) 2 with h₁ | h₁ <;> rcases le_or_gt (t₂ : ℝ) 2 with h₂ | h₂
  · simp [halfLinePhase, h₁, h₂]
  · have h0 : halfLinePhase t₁ = 0 := by simp [halfLinePhase, h₁]
    have hpos := (halfLinePhase_mem_Ioo_of_two_lt h₂).1
    refine iff_of_false (by linarith) ?_
    rintro (heq | ⟨-, hle⟩)
    · have := congrArg (Subtype.val : Ici (0 : ℝ) → ℝ) (ofHalfLine_injective heq); linarith
    · linarith
  · have h0 : halfLinePhase t₂ = 0 := by simp [halfLinePhase, h₂]
    have hpos := (halfLinePhase_mem_Ioo_of_two_lt h₁).1
    refine iff_of_false (by linarith) ?_
    rintro (heq | ⟨hle, -⟩)
    · have := congrArg (Subtype.val : Ici (0 : ℝ) → ℝ) (ofHalfLine_injective heq); linarith
    · linarith
  · simp only [not_le.mpr h₁, not_le.mpr h₂, and_false, or_false, ofHalfLine_injective.eq_iff]
    exact strictMonoOn_halfLinePhase.injOn.eq_iff h₁ h₂

/-- *{name}`WarsawCircle.collapse` is surjective.* -/
theorem collapse_surjective : Surjective collapse := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro z
  obtain ⟨r, hr, rfl⟩ := AddCircle.eq_coe_Ico z
  rcases le_or_gt r (1 / 2) with hr_half | hr_half
  · let t : ℝ → Ici (0 : ℝ) := fun u ↦ ⟨max u 0, le_max_right u 0⟩
    let φ : ℝ → ℝ := fun u ↦ arcPhase (ofHalfLine (t u) : ℝ × ℝ)
    have hφ_cont : Continuous φ := by unfold φ t arcPhase; fun_prop
    have hφ2 : φ 2 = 0 := by
      dsimp [φ, t]
      have hmax : (⟨max (2 : ℝ) 0, le_max_right 2 0⟩ : Ici (0 : ℝ)) = ⟨2, by norm_num⟩ := by
        ext; norm_num
      rw [hmax, ofHalfLine_two, coe_basepoint, arcPhase_zero_neg_one]
    have hφ5 : φ 5 = 1 / 2 := by
      dsimp [φ, t]
      have hmax : (⟨max (5 : ℝ) 0, le_max_right 5 0⟩ : Ici (0 : ℝ)) = ⟨5, by norm_num⟩ := by
        ext; norm_num
      rw [hmax, ofHalfLine_five, coe_rightEndpoint, arcPhase_one_sin_one]
    have hivt : Icc (0 : ℝ) (1 / 2) ⊆ φ '' Icc 2 5 := by
      simpa [hφ2, hφ5] using intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 5) hφ_cont.continuousOn
    obtain ⟨u, hu, rfl⟩ := hivt ⟨hr.1, hr_half⟩
    have ht : (t u : ℝ) ∈ Icc 2 5 := by
      dsimp [t]; rw [max_eq_left (by linarith [hu.1])]; exact hu
    refine ⟨ofHalfLine (t u), ?_⟩
    dsimp only [φ]
    rw [collapse_apply, rawCollapse_eq_of_mem_warsawCircleClosingArc
      (coe_ofHalfLine_mem_warsawCircleClosingArc_of_mem_Icc ht)]
  · let x : ℝ := 2 * (1 - r)
    have hx0 : 0 < x := by linarith [hr.2]
    have hx1 : x ≤ 1 := by linarith
    have hxinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).mpr hx1
    let t : Ici (0 : ℝ) := ⟨4 + x⁻¹, mem_Ici.mpr (by positivity)⟩
    have ht5 : 5 ≤ (t : ℝ) := by dsimp [t]; linarith
    refine ⟨ofHalfLine t, ?_⟩
    rw [collapse_eq_of_mem_warsawCircleSineCurve (mem_warsawCircleSineCurve_iff.mpr
      (Or.inr (coe_ofHalfLine_mem_warsawCircleSineGraph_of_five_le ht5))),
      coe_ofHalfLine_of_five_le ht5]
    congr 1
    dsimp [t, x]
    rw [add_sub_cancel_left, inv_inv]
    ring

/-- *{name}`WarsawCircle.collapse` is a quotient map*, exhibiting {lean}`AddCircle (1 : ℝ)` as the
quotient of {name}`WarsawCircle` obtained by collapsing the vertical limit segment
$`\{0\} \times [-1, 1]` to $`0`. -/
theorem isQuotientMap_collapse : IsQuotientMap collapse :=
  collapse.continuous.isClosedMap.isQuotientMap collapse.continuous collapse_surjective

/-! ### Non-nullhomotopy of {forward}`collapse`, non-contractibility, and failure of CW type -/

/-- Any hypothetical continuous lift {lean}`g : C(WarsawCircle, ℝ)` of {name}`collapse` satisfies
{lean}`g rightEndpoint = g origin + 1 / 2`. -/
private theorem lift_collapse_rightEndpoint_eq (g : C(WarsawCircle, ℝ))
    (hg : ∀ w, (g w : AddCircle (1 : ℝ)) = collapse w) :
    g rightEndpoint = g origin + 1 / 2 := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let ψ : C(Ici (0 : ℝ), ℝ) := g.comp ofHalfLine
  have hco : (g origin : AddCircle (1 : ℝ)) = 0 := by rw [hg, collapse_origin]
  have h12 : ψ ⟨2, by norm_num⟩ = g origin := by
    have : PreconnectedSpace (Icc (0 : ℝ) 2) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    let ι₀₂ : C(Icc (0 : ℝ) 2, Ici (0 : ℝ)) :=
      ⟨fun u ↦ ⟨u.val, u.property.1⟩, continuous_subtypeVal.subtype_mk _⟩
    have hconst := cov.const_of_comp (ψ.comp ι₀₂).continuous
      (fun u v ↦ by
        dsimp [ψ]
        rw [hg, hg, collapse_eq_zero_of_mem_warsawCircleLimitSegment
            (coe_ofHalfLine_mem_warsawCircleLimitSegment_of_le_two u.property.2),
          collapse_eq_zero_of_mem_warsawCircleLimitSegment
            (coe_ofHalfLine_mem_warsawCircleLimitSegment_of_le_two v.property.2)])
      ⟨2, by norm_num, le_rfl⟩ ⟨1, zero_le_one, by norm_num⟩
    have h2 : (ψ.comp ι₀₂) ⟨2, by norm_num, le_rfl⟩ = ψ ⟨2, by norm_num⟩ := by
      dsimp [ι₀₂]
    have h1 : (ψ.comp ι₀₂) ⟨1, zero_le_one, by norm_num⟩ = g origin := by
      dsimp [ψ, ι₀₂]
      rw [ofHalfLine_one]
    rwa [h2, h1] at hconst
  let ι₂₅ : C(Icc (2 : ℝ) 5, Ici (0 : ℝ)) :=
    ⟨fun u ↦ ⟨u.val, mem_Ici.mpr (by linarith [u.property.1])⟩, continuous_subtypeVal.subtype_mk _⟩
  have : PreconnectedSpace (Icc (2 : ℝ) 5) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let φ₂₅ : Icc (2 : ℝ) 5 → ℝ := fun u ↦ g origin + arcPhase (ofHalfLine (ι₂₅ u) : ℝ × ℝ)
  have hφ_cont : Continuous φ₂₅ := by unfold φ₂₅ arcPhase; fun_prop
  have hcomp_eq :
      ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ (ψ ∘ ι₂₅) = ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ φ₂₅ := by
    ext u
    dsimp [ψ, φ₂₅]
    rw [hco, zero_add, hg, collapse_apply, rawCollapse_eq_of_mem_warsawCircleClosingArc
      (coe_ofHalfLine_mem_warsawCircleClosingArc_of_mem_Icc u.property)]
  have h2_eq : (ψ ∘ ι₂₅) ⟨2, le_rfl, by norm_num⟩ = φ₂₅ ⟨2, le_rfl, by norm_num⟩ := by
    dsimp [φ₂₅, ι₂₅]
    rw [h12, ofHalfLine_two, coe_basepoint, arcPhase_zero_neg_one, add_zero]
  have heq := congrFun (cov.eq_of_comp_eq (ψ.continuous.comp ι₂₅.continuous) hφ_cont hcomp_eq
    ⟨2, le_rfl, by norm_num⟩ h2_eq) ⟨5, by norm_num, le_rfl⟩
  have hψ5 : (ψ ∘ ι₂₅) ⟨5, by norm_num, le_rfl⟩ = g rightEndpoint := by
    dsimp [ψ, ι₂₅]
    rw [ofHalfLine_five]
  have hφ5 : φ₂₅ ⟨5, by norm_num, le_rfl⟩ = g origin + 1 / 2 := by
    dsimp [φ₂₅, ι₂₅]
    rw [ofHalfLine_five, coe_rightEndpoint, arcPhase_one_sin_one]
  rwa [hψ5, hφ5] at heq

/-- Any hypothetical continuous lift {lean}`g : C(WarsawCircle, ℝ)` of {name}`collapse` along
{lean}`ℝ → AddCircle (1 : ℝ)` must equal {lean}`g origin + 1 - (ofHalfLine t : ℝ × ℝ).1 / 2` for all
$`t \ge 5`.
-/
private theorem lift_collapse_ofHalfLine_eq_of_five_le (g : C(WarsawCircle, ℝ))
    (hg : ∀ w, (g w : AddCircle (1 : ℝ)) = collapse w) {t : Ici (0 : ℝ)} (ht : 5 ≤ (t : ℝ)) :
    g (ofHalfLine t) = g origin + 1 - (ofHalfLine t : ℝ × ℝ).1 / 2 := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let ψ : C(Ici (0 : ℝ), ℝ) := g.comp ofHalfLine
  have hco : (g origin : AddCircle (1 : ℝ)) = 0 := by rw [hg, collapse_origin]
  let ι₅ : C(Ici (5 : ℝ), Ici (0 : ℝ)) :=
    ⟨fun u ↦ ⟨u.val, mem_Ici.mpr (by linarith [mem_Ici.mp u.property])⟩,
      continuous_subtypeVal.subtype_mk _⟩
  have : PreconnectedSpace (Ici (5 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let φ₅ : Ici (5 : ℝ) → ℝ := fun u ↦ g origin + sinePhase (ofHalfLine (ι₅ u) : ℝ × ℝ)
  have hφ₅_cont : Continuous φ₅ := by unfold φ₅ sinePhase; fun_prop
  have hcomp₅ :
      ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ (ψ ∘ ι₅) = ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ φ₅ := by
    ext u
    dsimp [ψ, φ₅]
    have hu5 : 5 ≤ (ι₅ u : ℝ) := mem_Ici.mp u.property
    rw [hco, zero_add, hg, collapse_apply, rawCollapse_eq_of_mem_warsawCircleSineCurve
      (mem_warsawCircleSineCurve_iff.mpr
        (Or.inr (coe_ofHalfLine_mem_warsawCircleSineGraph_of_five_le hu5)))]
  have h5_eq : (ψ ∘ ι₅) ⟨5, le_rfl⟩ = φ₅ ⟨5, le_rfl⟩ := by
    dsimp [ψ, φ₅, ι₅]
    rw [ofHalfLine_five, lift_collapse_rightEndpoint_eq g hg, coe_rightEndpoint, sinePhase_one_fst]
  have heq := congrFun (cov.eq_of_comp_eq (ψ.continuous.comp ι₅.continuous) hφ₅_cont hcomp₅
    ⟨5, le_rfl⟩ h5_eq) ⟨t.val, ht⟩
  have hψt : (ψ ∘ ι₅) ⟨t.val, ht⟩ = g (ofHalfLine t) := by
    dsimp [ψ, ι₅]
  have hφt : φ₅ ⟨t.val, ht⟩ = g origin + 1 - (ofHalfLine t : ℝ × ℝ).1 / 2 := by
    dsimp [φ₅, ι₅]
    rw [sinePhase, add_sub_assoc]
  rwa [hψt, hφt] at heq

/-- *{name}`WarsawCircle.collapse` admits no continuous lift to $`\mathbb{R}`* along the universal
cover {lean}`ℝ → AddCircle (1 : ℝ)`. -/
theorem not_exists_lift_collapse :
    ¬ ∃ g : C(WarsawCircle, ℝ), ∀ w, (g w : AddCircle (1 : ℝ)) = collapse w := by
  rintro ⟨g, hg⟩
  let u : ℕ → Ici (0 : ℝ) := fun n ↦ ⟨4 + (n + 1 : ℕ) * (2 * Real.pi), mem_Ici.mpr (by positivity)⟩
  have hu5 (n : ℕ) : 5 ≤ (u n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    dsimp [u]; nlinarith [Real.two_le_pi]
  have hu_coe (n : ℕ) : (ofHalfLine (u n) : ℝ × ℝ) = (((n + 1 : ℕ) * (2 * Real.pi))⁻¹, 0) := by
    rw [coe_ofHalfLine_of_five_le (hu5 n)]
    dsimp [u]
    rw [add_sub_cancel_left]
    have hsin : Real.sin ((n + 1 : ℕ) * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_add_nat_mul_two_pi 0 (n + 1)
    rw [hsin]
  have hinv_zero : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) * (2 * Real.pi))⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const (by positivity))
  have hlim_w : Tendsto (fun n ↦ ofHalfLine (u n)) atTop (𝓝 origin) := by
    rw [tendsto_subtype_rng, coe_origin]
    exact (hinv_zero.prodMk_nhds tendsto_const_nhds).congr fun n ↦ (hu_coe n).symm
  have hlim₁ : Tendsto (fun n ↦ g (ofHalfLine (u n))) atTop (𝓝 (g origin)) :=
    (g.continuous.tendsto origin).comp hlim_w
  have hlim₂ : Tendsto (fun n ↦ g (ofHalfLine (u n))) atTop (𝓝 (g origin + 1)) := by
    have hbase :
        Tendsto (fun n : ℕ ↦ g origin + 1 - (((n + 1 : ℕ) * (2 * Real.pi))⁻¹ : ℝ) / 2)
          atTop (𝓝 (g origin + 1 - 0 / 2)) :=
      tendsto_const_nhds.sub (hinv_zero.div_const 2)
    rw [zero_div, sub_zero] at hbase
    refine hbase.congr fun n ↦ ?_
    rw [lift_collapse_ofHalfLine_eq_of_five_le g hg (hu5 n), hu_coe n]
  linarith [tendsto_nhds_unique hlim₁ hlim₂]

/-- *{name}`WarsawCircle.collapse` is not nullhomotopic.* -/
theorem not_nullhomotopic_collapse : ¬ collapse.Nullhomotopic := by
  rintro ⟨z₀, ⟨H⟩⟩
  obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) z₀
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let F := H.symm
  have hF0 (w : WarsawCircle) : F (0, w) = ((ContinuousMap.const WarsawCircle r₀ w : ℝ) :
      AddCircle (1 : ℝ)) := by
    simpa [F] using hr₀.symm
  let G := cov.liftHomotopy F.toContinuousMap (ContinuousMap.const WarsawCircle r₀) hF0
  refine not_exists_lift_collapse ⟨G.curry 1, fun w ↦ ?_⟩
  have hlifts := congrFun (cov.liftHomotopy_lifts F.toContinuousMap
    (ContinuousMap.const WarsawCircle r₀) hF0) (1, w)
  simpa [G, F] using hlifts

/-- *The Warsaw circle is not contractible*, despite having trivial homotopy groups in all
dimensions. -/
theorem not_contractibleSpace : ¬ ContractibleSpace WarsawCircle := fun _ ↦
  not_nullhomotopic_collapse ((id_nullhomotopic WarsawCircle).comp_right collapse)

/-- *The Warsaw circle is not homotopy equivalent to any contractible space.* -/
theorem isEmpty_homotopyEquiv_contractibleSpace {X : Type*} [TopologicalSpace X]
    [ContractibleSpace X] : IsEmpty (WarsawCircle ≃ₕ X) :=
  ⟨fun e ↦ not_contractibleSpace e.contractibleSpace⟩

/-- *No contractible space is homotopy equivalent to the Warsaw circle.* -/
theorem isEmpty_contractibleSpace_homotopyEquiv {X : Type*} [TopologicalSpace X]
    [ContractibleSpace X] : IsEmpty (X ≃ₕ WarsawCircle) :=
  ⟨fun e ↦ not_contractibleSpace e.symm.contractibleSpace⟩

/-- *The Warsaw circle does not have CW type*: a weakly contractible space of CW type is
contractible by Whitehead's theorem
({name}`TauCeti.contractibleSpace_of_subsingleton_homotopyGroup`), whereas {name}`WarsawCircle` is
not contractible. -/
theorem not_cwType : ¬ CWType WarsawCircle := fun _ ↦
  not_contractibleSpace
    (contractibleSpace_of_subsingleton_homotopyGroup basepoint fun _ ↦ inferInstance)

end TauCeti.WarsawCircle

namespace TauCeti

/-- *Sharpness of source-only {name}`CWType` in Whitehead's theorem.* There exists a weak homotopy
equivalence $`f : C(X, Y)` in {lean}`Type` whose source $`X` has CW type while $`X \simeq_{h} Y` is
empty: take {forward_lean}`X = Unit` and {forward_lean}`Y = WarsawCircle`. -/
theorem exists_isWeakHomotopyEquivalence_cwType_left_isEmpty_homotopyEquiv :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : C(X, Y)),
      CWType X ∧ f.IsWeakHomotopyEquivalence ∧ IsEmpty (X ≃ₕ Y) :=
  ⟨Unit, WarsawCircle, inferInstance, inferInstance,
    ContinuousMap.const Unit WarsawCircle.basepoint, inferInstance,
    ContinuousMap.isWeakHomotopyEquivalence_of_subsingleton_homotopyGroup _,
    WarsawCircle.isEmpty_contractibleSpace_homotopyEquiv⟩

/-- *Sharpness of target-only {name}`CWType` in Whitehead's theorem.* There exists a weak homotopy
equivalence $`f : C(X, Y)` in {lean}`Type` whose target $`Y` has CW type while $`X \simeq_{h} Y` is
empty: take {forward_lean}`X = WarsawCircle` and {forward_lean}`Y = Unit`. -/
theorem exists_isWeakHomotopyEquivalence_cwType_right_isEmpty_homotopyEquiv :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : C(X, Y)),
      CWType Y ∧ f.IsWeakHomotopyEquivalence ∧ IsEmpty (X ≃ₕ Y) :=
  ⟨WarsawCircle, Unit, inferInstance, inferInstance,
    ContinuousMap.const WarsawCircle (), inferInstance,
    ContinuousMap.isWeakHomotopyEquivalence_of_subsingleton_homotopyGroup _,
    WarsawCircle.isEmpty_homotopyEquiv_contractibleSpace⟩

end TauCeti
