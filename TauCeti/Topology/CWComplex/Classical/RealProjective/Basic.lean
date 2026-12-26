/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Data.Fin.PartialProd
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
import scripts.DocRoles

set_option doc.verso true

/-!
# The CW structure on real projective space

Real projective space $`\mathrm{RP}^n`, the quotient of the unit sphere
$`S^n \subseteq \mathbb{R}^{n+1}` by the antipodal map ({name}`TauCeti.RealProjectiveSpace`), is a
finite CW complex with one cell in each dimension $`0, 1, \ldots, n`
({forward}`TauCeti.RealProjectiveSpace.cwComplex`).

Write $`\mathrm{RP}^i \subseteq \mathrm{RP}^n` for the classes of unit vectors whose coordinates
beyond $`i` vanish. The open $`i`-cell is $`\mathrm{RP}^i \setminus \mathrm{RP}^{i-1}`, the classes
of unit vectors $`y` with $`y_i \ne 0` and $`y_j = 0` for $`j > i`
({forward}`TauCeti.RealProjectiveSpace.openCell`). Its characteristic map
({forward}`TauCeti.RealProjectiveSpace.cellMap`) sends a point $`v` of the closed unit disk $`D^i`
to the class of the point $`(v, \sqrt{1 - \|v\|^2}, 0, \ldots, 0)` of the upper hemisphere of
$`S^i \subseteq S^n` ({forward}`TauCeti.RealProjectiveSpace.hemispherePoint`). Since every class in
the open cell has exactly one representative with $`y_i > 0`, it maps the open disk bijectively onto
the open cell, and on the boundary sphere $`S^{i-1}` it is the double cover
$`S^{i-1} \to \mathrm{RP}^{i-1}`, which lands in the cells of lower dimension. The domains of the
characteristic maps of Mathlib's {name}`Topology.CWComplex` are closed balls of the sup norm on
{forward_lean}`Fin i → ℝ`; they are carried onto Euclidean disks by the radial homeomorphism
{name}`ContinuousLinearEquiv.unitBallHomeomorph`.

## Main declarations

* {forward}`TauCeti.RealProjectiveSpace.hemispherePoint`: the upper hemisphere of
  $`S^i \subseteq S^n` over $`D^i`.
* {forward}`TauCeti.RealProjectiveSpace.openCell`: the open $`i`-cell
  $`\mathrm{RP}^i \setminus \mathrm{RP}^{i-1}`.
* {forward}`TauCeti.RealProjectiveSpace.cellMap`: the characteristic map of the $`i`-cell, with
  {forward}`TauCeti.RealProjectiveSpace.cellMap_apply` its formula on the closed ball and
  {forward}`TauCeti.RealProjectiveSpace.cellMap_symm_mk` the formula for its inverse.
* {forward}`TauCeti.RealProjectiveSpace.cwComplex`: the CW structure on $`\mathrm{RP}^n`, with
  characteristic maps {forward (full := TauCeti.RealProjectiveSpace.cellMap)}`cellMap`
  ({forward}`TauCeti.RealProjectiveSpace.map_cwComplex`); it is finite
  ({forward}`TauCeti.RealProjectiveSpace.finite_cwComplex`) with one cell in each dimension
  $`m \le n` ({forward}`TauCeti.RealProjectiveSpace.nat_card_cell_cwComplex`,
  {forward}`TauCeti.RealProjectiveSpace.nonempty_cell_cwComplex`,
  {forward}`TauCeti.RealProjectiveSpace.subsingleton_cell_cwComplex`) and none above
  ({forward}`TauCeti.RealProjectiveSpace.le_of_cell_cwComplex`).
* {forward}`TauCeti.RealProjectiveSpace.exists_openCell_cwComplex_eq`,
  {forward}`TauCeti.RealProjectiveSpace.exists_openCell_cwComplex_eq_openCell`: the cells of
  {forward_lean (ns := TauCeti.RealProjectiveSpace)}`cwComplex n` are exactly the open cells
  {forward_lean (ns := TauCeti.RealProjectiveSpace)}`openCell n i`, in dimension $`i`.
* {forward}`TauCeti.RealProjectiveSpace.mk_mem_skeletonLT_cwComplex_iff`: the $`m`-skeleton is
  $`\mathrm{RP}^m`, the classes of the unit vectors whose coordinates beyond $`m` vanish;
  {forward}`TauCeti.RealProjectiveSpace.image_homeomorphProjectivization_skeletonLT_cwComplex` reads
  it in the projectivization as the lines in the span of the first $`m + 1` coordinate vectors.
* {forward}`TauCeti.RealProjectiveSpace.finiteCWType`: $`\mathrm{RP}^n` has finite CW type.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, Example 0.4.
* {forward}`TauCeti.RealProjectiveSpace.exists_openCell_cwComplex_eq` and
  {forward}`TauCeti.RealProjectiveSpace.exists_openCell_cwComplex_eq_openCell` are adapted from
  their complex analogues
  {name (scope := "TauCeti.Topology.CWComplex.Classical.ComplexProjective")}`TauCeti.ComplexProjectiveSpace.exists_openCell_cwComplex_eq`
  and
  {name (scope := "TauCeti.Topology.CWComplex.Classical.ComplexProjective")}`TauCeti.ComplexProjectiveSpace.exists_openCell_cwComplex_eq_openCell`
  in {module -checked}`TauCeti.Topology.CWComplex.Classical.ComplexProjective`.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

namespace TauCeti

namespace RealProjectiveSpace

variable {n : ℕ}

variable (n) in
/-- The point of the upper hemisphere of $`S^k \subseteq S^n` lying over $`v \in \mathbb{R}^k`: its
first {lean}`k` coordinates are those of {lean}`v`, its coordinate {lean}`k` is
$`\sqrt{1 - \|v\|^2}`, and the remaining ones vanish. For $`k \le n` and $`\|v\| \le 1` it lies on
the unit sphere ({forward}`norm_hemispherePoint`). This is the coordinate form, for $`p = e_k` and
composed with the inclusion $`S^k \subseteq S^n`, of the lift
$`y \mapsto y + \sqrt{1 - \|y\|^2} \cdot p` inverting
{name (scope := "TauCeti.Analysis.InnerProductSpace.Hemisphere")}`TauCeti.hemisphereHomeomorph`. -/
def hemispherePoint {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j =>
    if h : (j : ℕ) < k then v ⟨j, h⟩ else if (j : ℕ) = k then √(1 - ‖v‖ ^ 2) else 0

/-- The coordinates of {lean}`hemispherePoint n v` before {lean}`k` are those of {lean}`v`. -/
theorem hemispherePoint_apply_of_lt {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) {j : Fin (n + 1)}
    (hj : (j : ℕ) < k) : hemispherePoint n v j = v ⟨j, hj⟩ := by
  simp [hemispherePoint, hj]

/-- The coordinate {lean}`k` of {lean}`hemispherePoint n v` is $`\sqrt{1 - \|v\|^2}`. -/
theorem hemispherePoint_apply_of_eq {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) {j : Fin (n + 1)}
    (hj : (j : ℕ) = k) : hemispherePoint n v j = √(1 - ‖v‖ ^ 2) := by
  simp [hemispherePoint, hj]

/-- The coordinates of {lean}`hemispherePoint n v` beyond {lean}`k` vanish. -/
theorem hemispherePoint_apply_of_gt {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) {j : Fin (n + 1)}
    (hj : k < (j : ℕ)) : hemispherePoint n v j = 0 := by
  simp [hemispherePoint, hj.not_gt, hj.ne']

/-- {lean}`hemispherePoint n` is continuous. -/
theorem continuous_hemispherePoint {k : ℕ} :
    Continuous (hemispherePoint n : EuclideanSpace ℝ (Fin k) → _) :=
  (PiLp.continuous_toLp _ _).comp <| continuous_pi fun j => by
    split_ifs <;> fun_prop

/-- For $`k \le n`, {lean}`hemispherePoint n` maps the closed unit disk of $`\mathbb{R}^k` into the
unit sphere of $`\mathbb{R}^{n+1}`. -/
theorem norm_hemispherePoint {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (hk : k ≤ n)
    (hv : ‖v‖ ≤ 1) : ‖hemispherePoint n v‖ = 1 := by
  have hsq : ‖hemispherePoint n v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_eq_sum_castLE_add ⟨k, by omega⟩ _
      fun j hj => by rw [hemispherePoint_apply_of_gt v hj, sq, zero_mul],
      hemispherePoint_apply_of_eq v rfl,
      Real.sq_sqrt (by nlinarith [norm_nonneg v] : 0 ≤ 1 - ‖v‖ ^ 2)]
    have hc (j : Fin k) : hemispherePoint n v (Fin.castLE (by omega) j) = v j := by
      simp [hemispherePoint]
    simp only [hc, ← EuclideanSpace.real_norm_sq_eq v]
    ring
  nlinarith [norm_nonneg (hemispherePoint n v)]

/-- On unit vectors {lean}`hemispherePoint n` is odd: since $`\sqrt{1 - \|v\|^2} = 0` there, every
coordinate of {lean}`hemispherePoint n v` is either a coordinate of {lean}`v` or zero. -/
@[simp]
theorem hemispherePoint_neg {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) :
    hemispherePoint n (-v) = -hemispherePoint n v := by
  ext j
  rcases lt_trichotomy (j : ℕ) k with h | h | h
  · simp [hemispherePoint_apply_of_lt _ h]
  · simp [hemispherePoint_apply_of_eq _ h, hv]
  · simp [hemispherePoint_apply_of_gt _ h]

/-- For $`k \le n + 1`, {lean}`hemispherePoint n` is injective on $`\mathbb{R}^k`, since the first
{lean}`k` coordinates of {forward_lean}`hemispherePoint n v` are those of $`v`. -/
theorem hemispherePoint_injective {k : ℕ} (hk : k ≤ n + 1) :
    Function.Injective (hemispherePoint n : EuclideanSpace ℝ (Fin k) → _) := by
  intro v w h
  ext j
  have hj := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y ⟨j, by omega⟩) h
  rwa [hemispherePoint_apply_of_lt v (j := ⟨j, by omega⟩) j.is_lt,
    hemispherePoint_apply_of_lt w (j := ⟨j, by omega⟩) j.is_lt] at hj

/-- For $`\|v\| \le 1`, embedding $`v \in \mathbb{R}^k` via {lean}`hemispherePoint k` into
$`\mathbb{R}^{k+1}` and then via {lean}`hemispherePoint n` into $`\mathbb{R}^{n+1}` agrees with
embedding it directly via {lean}`hemispherePoint n`. For $`k + 1 \le n` this says the point of the
upper hemisphere of $`S^{k+1} \subseteq S^n` over the point {lean}`hemispherePoint k v` of $`S^k` is
the point of the upper hemisphere of $`S^k \subseteq S^n` over {lean}`v`. -/
@[simp]
theorem hemispherePoint_hemispherePoint {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 1) :
    hemispherePoint n (hemispherePoint k v) = hemispherePoint n v := by
  ext j
  rcases lt_trichotomy (j : ℕ) k with h | h | h
  · rw [hemispherePoint_apply_of_lt _ (by omega : (j : ℕ) < k + 1),
      hemispherePoint_apply_of_lt _ h]
    exact hemispherePoint_apply_of_lt v (j := ⟨j, by omega⟩) h
  · rw [hemispherePoint_apply_of_lt _ (by omega : (j : ℕ) < k + 1),
      hemispherePoint_apply_of_eq _ h]
    exact hemispherePoint_apply_of_eq v (j := ⟨j, by omega⟩) h
  · rw [hemispherePoint_apply_of_gt _ h]
    rcases (Nat.succ_le_of_lt h).lt_or_eq with h' | h'
    · rw [hemispherePoint_apply_of_gt _ h']
    · rw [hemispherePoint_apply_of_eq _ h'.symm, norm_hemispherePoint le_rfl hv]
      simp

/-- The first {lean}`i` coordinates of a vector of $`\mathbb{R}^{n+1}`. -/
private def truncate (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin i) :=
  WithLp.toLp 2 fun j => y (Fin.castLE i.is_lt.le j)

private theorem continuous_truncate (i : Fin (n + 1)) : Continuous (truncate i) :=
  (PiLp.continuous_toLp _ _).comp <| continuous_pi fun _ => PiLp.continuous_apply _ _ _

private theorem truncate_neg (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    truncate i (-y) = -truncate i y := by
  ext j
  simp [truncate]

private theorem truncate_hemispherePoint (i : Fin (n + 1)) (v : EuclideanSpace ℝ (Fin i)) :
    truncate i (hemispherePoint n v) = v := by
  ext j
  simp [truncate, hemispherePoint_apply_of_lt v (j := Fin.castLE i.is_lt.le j) j.is_lt]

/-- For a vector whose coordinates beyond {lean}`i` vanish, the squared norm splits into that of its
first {lean}`i` coordinates and the square of coordinate {lean}`i`. -/
private theorem norm_truncate_sq_add_sq {i : Fin (n + 1)} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : ∀ j : Fin (n + 1), i < j → y j = 0) : ‖truncate i y‖ ^ 2 + y i ^ 2 = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_eq_sum_castLE_add i _ fun j hj => by rw [hy j hj, sq, zero_mul]]
  simp [truncate]

variable (n) in
/-- The open {lean}`i`-cell of $`\mathrm{RP}^n`: the classes of the unit vectors whose coordinate
{lean}`i` is nonzero and whose later coordinates vanish. -/
def openCell (i : Fin (n + 1)) : Set (RealProjectiveSpace n) :=
  mk n '' {y | (y : EuclideanSpace ℝ (Fin (n + 1))) i ≠ 0 ∧
    ∀ j : Fin (n + 1), i < j → (y : EuclideanSpace ℝ (Fin (n + 1))) j = 0}

/-- The class of a unit vector {lean}`y` lies in the open {lean}`i`-cell exactly when $`y_i \ne 0`
and the coordinates of {lean}`y` beyond {lean}`i` vanish. -/
@[simp]
theorem mk_mem_openCell_iff {i : Fin (n + 1)}
    {y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    mk n y ∈ openCell n i ↔ (y : EuclideanSpace ℝ (Fin (n + 1))) i ≠ 0 ∧
      ∀ j : Fin (n + 1), i < j → (y : EuclideanSpace ℝ (Fin (n + 1))) j = 0 := by
  refine ⟨?_, fun hy => ⟨y, hy, rfl⟩⟩
  rintro ⟨y', hy', h⟩
  obtain rfl | rfl := (mk_eq_mk_iff n y' y).1 h
  · exact hy'
  · simpa [coe_neg_sphere] using hy'

/-- Distinct open cells of $`\mathrm{RP}^n` are disjoint. -/
theorem disjoint_openCell {i i' : Fin (n + 1)} (h : i ≠ i') :
    Disjoint (openCell n i) (openCell n i') := by
  wlog hlt : i < i' generalizing i i'
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)).symm
  refine Set.disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨y, rfl⟩ := mk_surjective n p
  exact (mk_mem_openCell_iff.1 hp').1 ((mk_mem_openCell_iff.1 hp).2 i' hlt)

/-- The class of a unit vector whose coordinates from {lean}`k` on vanish lies in an open cell of
dimension less than {lean}`k`: the one indexed by its last nonzero coordinate. -/
theorem exists_lt_mk_mem_openCell (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {k : ℕ}
    (hy : ∀ j : Fin (n + 1), k ≤ j → (y : EuclideanSpace ℝ (Fin (n + 1))) j = 0) :
    ∃ i : Fin (n + 1), (i : ℕ) < k ∧ mk n y ∈ openCell n i := by
  set S := Finset.univ.filter fun j : Fin (n + 1) => (y : EuclideanSpace ℝ (Fin (n + 1))) j ≠ 0
  have hS : S.Nonempty := by
    by_contra hS
    have h0 : (y : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      ext j
      by_contra hj
      exact hS ⟨j, by simpa [S] using hj⟩
    simpa [h0] using norm_eq_of_mem_sphere y
  have hmem := Finset.mem_filter.1 (S.max'_mem hS)
  refine ⟨S.max' hS, ?_, mk_mem_openCell_iff.2 ⟨hmem.2, fun j hj => ?_⟩⟩
  · by_contra hk
    exact hmem.2 (hy _ (not_lt.1 hk))
  · by_contra hj'
    exact (S.le_max' j (by simpa [S] using hj')).not_gt hj

/-- The first {lean}`i` coordinates of whichever of $`\pm y` has positive coordinate {lean}`i`, read
in the sup-norm ball through the radial homeomorphism. -/
private def cellChart (i : Fin (n + 1)) (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Fin i → ℝ :=
  (EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph ((y.val i / |y.val i|) • truncate i y.val)

private theorem cellChart_neg (i : Fin (n + 1))
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    cellChart i (-y) = cellChart i y := by
  simp only [cellChart, coe_neg_sphere, truncate_neg, PiLp.neg_apply, abs_neg, neg_div, neg_smul,
    smul_neg, neg_neg]

/-- The inverse of the characteristic map of the {lean}`i`-cell on the open cell. -/
private def cellMapInv (i : Fin (n + 1)) : RealProjectiveSpace n → (Fin i → ℝ) :=
  RealProjectiveSpace.lift n (cellChart i) (cellChart_neg i)

private theorem cellMapInv_mk (i : Fin (n + 1))
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    cellMapInv i (mk n y) = (EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph
      ((y.val i / |y.val i|) • truncate i y.val) :=
  RealProjectiveSpace.lift_mk n _ (cellChart_neg i) y

/-- The point of $`S^n` over a point {lean}`x` of the closed sup-norm ball of {lean}`Fin i → ℝ`: the
radial homeomorphism onto the Euclidean disk, followed by {name}`hemispherePoint`. -/
private def cellSpherePoint (i : Fin (n + 1)) (x : closedBall (0 : Fin i → ℝ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨hemispherePoint n ((EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph.symm x),
    mem_sphere_zero_iff_norm.2 (norm_hemispherePoint i.is_le
      ((EuclideanSpace.equiv (Fin i) ℝ).norm_unitBallHomeomorph_symm_le_one_iff.2
        (mem_closedBall_zero_iff.1 x.property)))⟩

open scoped Classical in
/-- The characteristic map of the {lean}`i`-cell of $`\mathrm{RP}^n` (Hatcher, Example 0.4). On the
closed unit ball of {lean}`Fin i → ℝ` with the sup norm, it is the radial homeomorphism onto the
Euclidean disk $`D^i` followed by the upper hemisphere {name}`hemispherePoint` of
$`S^i \subseteq S^n` and the quotient map to $`\mathrm{RP}^n` ({forward}`cellMap_apply`). It maps
the open ball bijectively onto {lean}`openCell n i`. -/
def cellMap (i : Fin (n + 1)) : PartialEquiv (Fin i → ℝ) (RealProjectiveSpace n) where
  toFun x := if hx : x ∈ closedBall 0 1 then mk n (cellSpherePoint i ⟨x, hx⟩)
    else Classical.arbitrary _
  invFun := cellMapInv i
  source := ball 0 1
  target := openCell n i
  map_source' x hx := by
    rw [dite_eq_left (ball_subset_closedBall hx), mk_mem_openCell_iff]
    refine ⟨?_, fun j hj => hemispherePoint_apply_of_gt _ hj⟩
    set v := (EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph.symm x
    have hv : ‖v‖ < 1 := by simpa [v] using hx
    rw [cellSpherePoint, hemispherePoint_apply_of_eq _ rfl]
    exact (Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])).ne'
  map_target' p hp := by
    obtain ⟨y, rfl⟩ := mk_surjective n p
    obtain ⟨hyi, hy⟩ := mk_mem_openCell_iff.1 hp
    have hnorm := norm_truncate_sq_add_sq hy
    rw [norm_eq_of_mem_sphere y] at hnorm
    simp only [cellMapInv_mk, mem_ball_zero_iff,
      ContinuousLinearEquiv.norm_unitBallHomeomorph_lt_one_iff, norm_smul, norm_div,
      Real.norm_eq_abs, abs_abs, div_self (abs_ne_zero.2 hyi), one_mul]
    nlinarith [norm_nonneg (truncate i y.val), sq_pos_of_ne_zero hyi]
  left_inv' x hx := by
    set v := (EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph.symm x
    have hv : ‖v‖ < 1 := by simpa [v] using hx
    have hpos : 0 < hemispherePoint n v i := by
      rw [hemispherePoint_apply_of_eq _ rfl]
      exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])
    rw [dite_eq_left (ball_subset_closedBall hx), cellMapInv_mk, cellSpherePoint,
      abs_of_pos hpos, div_self hpos.ne', one_smul, truncate_hemispherePoint,
      Homeomorph.apply_symm_apply]
  right_inv' p hp := by
    obtain ⟨y, rfl⟩ := mk_surjective n p
    obtain ⟨hyi, hy⟩ := mk_mem_openCell_iff.1 hp
    set s := y.val i / |y.val i| with hs
    have habs : |s| = 1 := by rw [hs, abs_div, abs_abs, div_self (abs_ne_zero.2 hyi)]
    have hsy : s * y.val i = |y.val i| := by
      rw [hs, div_mul_eq_mul_div, ← sq, ← sq_abs, sq, mul_self_div_self]
    have hnorm := norm_truncate_sq_add_sq hy
    rw [norm_eq_of_mem_sphere y, one_pow] at hnorm
    have hw : ‖s • truncate i y.val‖ = ‖truncate i y.val‖ := by
      rw [norm_smul, Real.norm_eq_abs, habs, one_mul]
    have hx : cellMapInv i (mk n y) ∈ closedBall 0 1 := by
      rw [cellMapInv_mk, mem_closedBall_zero_iff,
        ContinuousLinearEquiv.norm_unitBallHomeomorph_le_one_iff, hw]
      nlinarith [norm_nonneg (truncate i y.val), sq_nonneg (y.val i)]
    have key : (cellSpherePoint i ⟨_, hx⟩ : EuclideanSpace ℝ (Fin (n + 1))) = s • y.val := by
      simp only [cellSpherePoint, cellMapInv_mk, Homeomorph.symm_apply_apply]
      ext j
      rcases lt_trichotomy (j : ℕ) i with h | h | h
      · rw [hemispherePoint_apply_of_lt _ h]
        simp [truncate, Fin.castLE, hs]
      · rw [hemispherePoint_apply_of_eq _ h, hw, show j = i from Fin.ext h, PiLp.smul_apply,
          smul_eq_mul, hsy, show 1 - ‖truncate i y.val‖ ^ 2 = y.val i ^ 2 by linarith,
          Real.sqrt_sq_eq_abs]
      · rw [hemispherePoint_apply_of_gt _ h, PiLp.smul_apply, hy j (Fin.lt_def.2 h), smul_zero]
    rw [dite_eq_left hx, mk_eq_mk_iff]
    rcases (abs_eq zero_le_one).1 habs with h | h
    · exact Or.inl (Subtype.ext (by rw [key, h, one_smul]))
    · exact Or.inr (Subtype.ext (by rw [key, h, coe_neg_sphere, neg_one_smul]))

/-- The source of the characteristic map of the {lean}`i`-cell is the open unit ball. -/
@[simp]
theorem cellMap_source (i : Fin (n + 1)) : (cellMap i).source = ball 0 1 :=
  (rfl)

/-- The target of the characteristic map of the {lean}`i`-cell is the open {lean}`i`-cell. -/
@[simp]
theorem cellMap_target (i : Fin (n + 1)) : (cellMap i).target = openCell n i :=
  (rfl)

/-- On the closed unit ball, the characteristic map of the {lean}`i`-cell is the radial
homeomorphism onto the Euclidean disk followed by {name}`hemispherePoint` and the quotient map. -/
theorem cellMap_apply (i : Fin (n + 1)) {x : Fin i → ℝ} (hx : x ∈ closedBall 0 1) :
    cellMap i x = mk n ⟨hemispherePoint n
      ((EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph.symm x),
      mem_sphere_zero_iff_norm.2 (norm_hemispherePoint i.is_le
        ((EuclideanSpace.equiv (Fin i) ℝ).norm_unitBallHomeomorph_symm_le_one_iff.2
          (mem_closedBall_zero_iff.1 hx)))⟩ :=
  dite_eq_left hx

/-- The inverse of the characteristic map of the {lean}`i`-cell sends the class of a unit vector
{lean}`y` to its first {lean}`i` coordinates, multiplied by the sign $`y_i / |y_i|` of its
coordinate {lean}`i` and read in the sup-norm ball through the radial homeomorphism. On the open
cell, where $`y_i \ne 0`, this is the truncation of whichever of $`\pm y` has positive coordinate
{lean}`i`. -/
theorem cellMap_symm_mk (i : Fin (n + 1)) (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (cellMap i).symm (mk n y) = (EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph
      ((y.val i / |y.val i|) • WithLp.toLp 2 fun j => y.val (Fin.castLE i.is_lt.le j)) :=
  cellMapInv_mk i y

/-- The characteristic map of the {lean}`i`-cell maps the open unit ball onto the open
{lean}`i`-cell. -/
theorem image_cellMap_ball (i : Fin (n + 1)) : cellMap i '' ball 0 1 = openCell n i :=
  (cellMap i).image_source_eq_target

/-- The characteristic map of the {lean}`i`-cell is continuous on the closed unit ball. -/
theorem continuousOn_cellMap (i : Fin (n + 1)) : ContinuousOn (cellMap i) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (cellSpherePoint i) := (continuous_hemispherePoint.comp
    ((Homeomorph.continuous _).comp continuous_subtypeVal)).subtype_mk _
  exact ((continuous_mk n).comp hc).congr fun x => (cellMap_apply i x.property).symm

/-- The inverse of the characteristic map of the {lean}`i`-cell is continuous on the open
{lean}`i`-cell. -/
theorem continuousOn_cellMap_symm (i : Fin (n + 1)) :
    ContinuousOn (cellMap i).symm (cellMap i).target := by
  intro p hp
  obtain ⟨y, rfl⟩ := mk_surjective n p
  have hyi := (mk_mem_openCell_iff.1 hp).1
  have hc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => y.val i :=
    (PiLp.continuous_apply _ _ _).comp continuous_subtypeVal
  refine (continuousAt_lift n (cellChart_neg i) ?_).continuousWithinAt
  exact (Homeomorph.continuous _).continuousAt.comp ((hc.continuousAt.div hc.continuousAt.abs
    (abs_ne_zero.2 hyi)).smul ((continuous_truncate i).comp continuous_subtypeVal).continuousAt)

/-- The characteristic map of the {lean}`i`-cell sends the boundary sphere of the sup-norm ball into
the open cells of dimension less than {lean}`i`. -/
theorem exists_lt_cellMap_mem_openCell (i : Fin (n + 1)) {x : Fin i → ℝ}
    (hx : x ∈ sphere 0 1) : ∃ i' : Fin (n + 1), i' < i ∧ cellMap i x ∈ openCell n i' := by
  have hv : ‖(EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph.symm x‖ = 1 := by
    simpa using hx
  rw [cellMap_apply i (sphere_subset_closedBall hx)]
  refine exists_lt_mk_mem_openCell _ fun j hj => ?_
  rcases hj.eq_or_lt with h | h
  · rw [hemispherePoint_apply_of_eq _ h.symm, hv]
    simp
  · exact hemispherePoint_apply_of_gt _ h

/-- The closed cells cover $`\mathrm{RP}^n`. -/
theorem iUnion_image_cellMap_closedBall :
    ⋃ i : Fin (n + 1), cellMap i '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨y, rfl⟩ := mk_surjective n p
  obtain ⟨i, -, hi⟩ := exists_lt_mk_mem_openCell y (k := n + 1) fun j hj => absurd j.is_lt hj.not_gt
  rw [← image_cellMap_ball] at hi
  exact mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hi⟩

variable (n) in
/-- The cells of dimension {lean}`m` of the CW structure on $`\mathrm{RP}^n`: one if $`m \le n`,
none otherwise. -/
private abbrev Cell (m : ℕ) : Type := PLift (m < n + 1)

private theorem pairwiseDisjoint_cellMap :
    (univ : Set (Σ m, Cell n m)).PairwiseDisjoint
      (fun c ↦ cellMap (⟨c.1, c.2.down⟩ : Fin (n + 1)) '' ball 0 1) := by
  rintro ⟨m, ⟨hm⟩⟩ - ⟨m', ⟨hm'⟩⟩ - hne
  simp only [Function.onFun, image_cellMap_ball]
  refine disjoint_openCell fun h => hne ?_
  obtain rfl : m = m' := congrArg Fin.val h
  rfl

private theorem mapsTo_cellMap (m : ℕ) (c : Cell n m) :
    MapsTo (cellMap (⟨m, c.down⟩ : Fin (n + 1))) (sphere 0 1)
      (⋃ (k < m) (c' : Cell n k), cellMap (⟨k, c'.down⟩ : Fin (n + 1)) '' closedBall 0 1) := by
  intro x hx
  obtain ⟨i', hi', hx'⟩ := exists_lt_cellMap_mem_openCell _ hx
  rw [← image_cellMap_ball] at hx'
  exact mem_iUnion₂.2 ⟨i', hi', mem_iUnion.2 ⟨⟨i'.is_lt⟩, image_mono ball_subset_closedBall hx'⟩⟩

variable (n) in
/-- The CW structure on $`\mathrm{RP}^n` with one cell in each dimension $`0, \ldots, n` (Hatcher,
Example 0.4): the characteristic map of the $`i`-cell is {forward_lean}`cellMap i`, which identifies
the open $`i`-cell with $`\mathrm{RP}^i \setminus \mathrm{RP}^{i-1}` and attaches it along the
double cover $`S^{i-1} \to \mathrm{RP}^{i-1}`. -/
@[instance_reducible]
def cwComplex : CWComplex (univ : Set (RealProjectiveSpace n)) :=
  CWComplex.mkFinite _ (Cell n) (fun m c => cellMap ⟨m, c.down⟩)
    (Filter.eventually_atTop.2 ⟨n + 1, fun _ hm => ⟨fun c => absurd c.down (by omega)⟩⟩)
    (fun _ => inferInstance) (fun _ _ => rfl) (fun _ _ => continuousOn_cellMap _)
    (fun _ _ => continuousOn_cellMap_symm _) pairwiseDisjoint_cellMap mapsTo_cellMap <| by
      refine eq_univ_of_forall fun p => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (iUnion_image_cellMap_closedBall ▸ mem_univ p)
      exact mem_iUnion₂.2 ⟨i, ⟨i.is_lt⟩, hi⟩

/-- The characteristic map of the {lean}`i`-cell of {lean}`cwComplex n` is {lean}`cellMap i`. -/
theorem map_cwComplex (i : Fin (n + 1))
    (c : letI := cwComplex n; cell (univ : Set (RealProjectiveSpace n)) i) :
    letI := cwComplex n
    map (C := univ) i c = cellMap i :=
  (rfl)

/-- The CW structure on $`\mathrm{RP}^n` is finite. -/
theorem finite_cwComplex :
    letI := cwComplex n
    RelCWComplex.Finite (univ : Set (RealProjectiveSpace n)) :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

/-- The CW structure on $`\mathrm{RP}^n` has one cell in each dimension $`m \le n` and none above.
-/
theorem nat_card_cell_cwComplex (m : ℕ) :
    letI := cwComplex n
    Nat.card (cell (univ : Set (RealProjectiveSpace n)) m) = if m ≤ n then 1 else 0 := by
  -- Unfolding the definition of `CWComplex.mkFinite`, the cells of `cwComplex n` in dimension `m`
  -- are `Cell n m`.
  change Nat.card (Cell n m) = _
  split_ifs with h
  · have : Unique (Cell n m) := ⟨⟨⟨by omega⟩⟩, fun _ => rfl⟩
    exact Nat.card_unique
  · have : IsEmpty (Cell n m) := ⟨fun c => h (by have := c.down; omega)⟩
    exact Nat.card_of_isEmpty

/-- A cell of dimension {lean}`m` of the CW structure on $`\mathrm{RP}^n` exists only for
$`m \le n`. -/
theorem le_of_cell_cwComplex {m : ℕ}
    (c : letI := cwComplex n; cell (univ : Set (RealProjectiveSpace n)) m) : m ≤ n :=
  -- Unfolding the definition of `CWComplex.mkFinite`, the cells of `cwComplex n` in dimension `m`
  -- are `Cell n m`, which stores the bound.
  Nat.le_of_lt_succ (c : Cell n m).down

/-- The CW structure on $`\mathrm{RP}^n` has at most one cell in each dimension. -/
instance subsingleton_cell_cwComplex (m : ℕ) :
    letI := cwComplex n
    Subsingleton (cell (univ : Set (RealProjectiveSpace n)) m) :=
  -- Unfolding the definition of `CWComplex.mkFinite`, the cells of `cwComplex n` in dimension `m`
  -- are `Cell n m`, a `PLift` of a proposition.
  inferInstanceAs (Subsingleton (Cell n m))

/-- The CW structure on $`\mathrm{RP}^n` has a cell in each dimension $`m \le n`. -/
theorem nonempty_cell_cwComplex {m : ℕ} (hm : m ≤ n) :
    letI := cwComplex n
    Nonempty (cell (univ : Set (RealProjectiveSpace n)) m) :=
  -- Unfolding the definition of `CWComplex.mkFinite`, the cells of `cwComplex n` in dimension `m`
  -- are `Cell n m`.
  ⟨(⟨by omega⟩ : Cell n m)⟩

/-- *Every cell of $`\mathrm{RP}^n` is an open cell {forward_lean}`openCell n i`*, in dimension
$`i`. -/
theorem exists_openCell_cwComplex_eq {m : ℕ}
    (j : letI := cwComplex n; cell (univ : Set (RealProjectiveSpace n)) m) :
    ∃ i : Fin (n + 1), (i : ℕ) = m ∧
      (letI := cwComplex n; RelCWComplex.openCell (C := univ) m j) = openCell n i := by
  let := cwComplex n
  refine ⟨⟨m, Nat.lt_succ_of_le (le_of_cell_cwComplex j)⟩, rfl, ?_⟩
  rw [RelCWComplex.openCell, map_cwComplex ⟨m, Nat.lt_succ_of_le (le_of_cell_cwComplex j)⟩ j,
    image_cellMap_ball]

/-- *Every open cell {lean}`openCell n i` is a cell of $`\mathrm{RP}^n`*, in dimension {lean}`i`. -/
theorem exists_openCell_cwComplex_eq_openCell (i : Fin (n + 1)) :
    letI := cwComplex n
    ∃ j : cell (univ : Set (RealProjectiveSpace n)) i,
      RelCWComplex.openCell (C := univ) i j = openCell n i := by
  let := cwComplex n
  obtain ⟨j⟩ := nonempty_cell_cwComplex (n := n) (Nat.le_of_lt_succ i.is_lt)
  exact ⟨j, by rw [RelCWComplex.openCell, map_cwComplex i j, image_cellMap_ball]⟩

/-- *The skeleta of $`\mathrm{RP}^n`.* The class of a unit vector {lean}`y` lies in
$`\operatorname{skeletonLT}(k)`, the union of the cells of dimension below {lean}`k`, exactly when
the coordinates $`y_j` with $`k \le j` vanish. So the $`m`-skeleton is
$`\mathrm{RP}^m \subseteq \mathrm{RP}^n`, the classes of the unit vectors whose coordinates beyond
$`m` vanish. -/
theorem mk_mem_skeletonLT_cwComplex_iff (k : ℕ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    letI := cwComplex n
    mk n y ∈ (skeletonLT (univ : Set (RealProjectiveSpace n)) (k : ℕ∞) :
      Set (RealProjectiveSpace n)) ↔
      ∀ j : Fin (n + 1), k ≤ (j : ℕ) → (y : EuclideanSpace ℝ (Fin (n + 1))) j = 0 := by
  let := cwComplex n
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨m, hm, c, hc⟩ j hj
    obtain ⟨i, rfl, hci⟩ := exists_openCell_cwComplex_eq c
    rw [hci, mk_mem_openCell_iff] at hc
    exact hc.2 j (Fin.lt_def.2 (by norm_cast at hm; omega))
  · intro hy
    obtain ⟨i, hi, hyi⟩ := exists_lt_mk_mem_openCell y hy
    obtain ⟨c, hc⟩ := exists_openCell_cwComplex_eq_openCell i
    exact ⟨i, by norm_cast, c, hc ▸ hyi⟩

/-- *The skeleta of $`\mathrm{RP}^n` as linear subspaces.* The homeomorphism
$`\mathrm{RP}^n \simeq_{t} \mathbb{P}(\mathbb{R}, \operatorname{Fin}(n + 1) \to \mathbb{R})` carries
$`\operatorname{skeletonLT}(k)`, the union of the cells of dimension below {lean}`k`, onto the lines
in the span of the coordinate vectors $`e_j` with $`j < k`. -/
theorem image_homeomorphProjectivization_skeletonLT_cwComplex (k : ℕ) :
    letI := cwComplex n
    homeomorphProjectivization n '' (skeletonLT (univ : Set (RealProjectiveSpace n)) (k : ℕ∞) :
      Set (RealProjectiveSpace n)) =
      (Pi.spanSubset ℝ {j : Fin (n + 1) | (j : ℕ) < k}).projectivization := by
  let := cwComplex n
  ext x
  obtain ⟨p, rfl⟩ := (homeomorphProjectivization n).surjective x
  obtain ⟨y, rfl⟩ := mk_surjective n p
  rw [(homeomorphProjectivization n).injective.mem_set_image, mk_mem_skeletonLT_cwComplex_iff,
    homeomorphProjectivization_mk, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff,
    Pi.mem_spanSubset_iff]
  simp only [mem_ofPred_eq, not_lt]

/-- Real projective space has finite CW type. -/
instance finiteCWType : FiniteCWType (RealProjectiveSpace n) :=
  letI := cwComplex n
  have := finite_cwComplex (n := n)
  (Homeomorph.Set.univ _).symm.finiteCWType

end RealProjectiveSpace

end TauCeti
