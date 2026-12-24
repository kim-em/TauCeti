/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Geometry.Euclidean.Voronoi.Cell
import scripts.DocRoles

set_option doc.verso true

/-!
# The Voronoi flower

The Voronoi flower of a set $`K` in a seminormed group is the union of the open balls
$`\operatorname{ball}(x, \|x\|)` over the points $`x` of $`K`: the points $`y` that are strictly
closer to some point of $`K` than the origin is. A point in the flower of $`K` is thus a nucleus
that takes some point of $`K` away from the Voronoi cell of the origin; this is the deterministic
half of the formula for the probability that $`K` lies in the cell of the origin of a
Poisson–Voronoi tessellation.

## Main definitions

* {forward}`TauCeti.voronoiFlower` $`K`: the Voronoi flower
  $`\bigcup_{x \in K} \operatorname{ball}(x, \|x\|)` of $`K`.

## Main results

* {forward}`TauCeti.mem_voronoiFlower`, {forward}`TauCeti.mem_voronoiFlower_iff_dist`: membership,
  in terms of the norm and of distances.
* {forward}`TauCeti.isOpen_voronoiFlower`, {forward}`TauCeti.voronoiFlower_mono`,
  {forward}`TauCeti.voronoiFlower_iUnion`, {forward}`TauCeti.voronoiFlower_union`,
  {forward}`TauCeti.voronoiFlower_singleton`: the flower is open, monotone and commutes with unions,
  and the flower of a point is a ball.
* {forward}`TauCeti.norm_pos_of_mem_voronoiFlower`, {forward}`TauCeti.zero_notMem_voronoiFlower`: no
  point of norm $`0`, and in particular not the origin, lies in a flower.
* {forward}`TauCeti.isBounded_voronoiFlower`: the flower of a bounded set is bounded.
* {forward}`TauCeti.subset_voronoiCellSet_zero_iff_disjoint`,
  {forward}`TauCeti.subset_voronoiCellSet_insert_zero_iff_disjoint`: $`K` lies in the Voronoi cell
  of the origin with respect to $`A`, or to $`A \cup \{0\}`, exactly when no point of $`A` lies in
  the flower of $`K`.
* {forward}`TauCeti.mem_voronoiFlower_closedBall`, {forward}`TauCeti.voronoiFlower_closedBall`: in a
  real normed space the flower of the closed ball $`\operatorname{closedBall}(0, r)` is the
  punctured open ball $`\operatorname{ball}(0, 2 \cdot r) \setminus \{0\}`, for every real $`r`.
* {forward}`TauCeti.measure_voronoiFlower_closedBall`: for a measure that does not charge the origin
  the flower of $`\operatorname{closedBall}(0, r)` has the measure of
  $`\operatorname{ball}(0, 2 \cdot r)`.

## References

* D. Coupier (ed.), _Stochastic Geometry: Modern Research Frontiers_, Lecture Notes in
  Mathematics 2237, Springer, 2019, Chapter 1 (P. Calka, *Some classical problems in random
  geometry*), §1.3.4.3, pp. 18–19.
* W. S. Kendall, I. Molchanov (eds.), _New Perspectives in Stochastic Geometry_, Oxford
  University Press, 2010, Chapter 5 (P. Calka, _Tessellations_), §5.1.2.4, p. 149.
-/

public section

open Metric Set MeasureTheory

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] {K L : Set E} {x y : E}

/-- The *Voronoi flower* of {lean}`K`: the union of the open balls $`\operatorname{ball}(x, \|x\|)`
over $`x \in K`. -/
def voronoiFlower (K : Set E) : Set E :=
  ⋃ x ∈ K, ball x ‖x‖

/-- The defining formula of the Voronoi flower. -/
theorem voronoiFlower_def (K : Set E) : voronoiFlower K = ⋃ x ∈ K, ball x ‖x‖ := (rfl)

/-- A point lies in the Voronoi flower of {lean}`K` exactly when it is closer to some $`x \in K`
than $`\|x\|`. -/
@[simp]
theorem mem_voronoiFlower : y ∈ voronoiFlower K ↔ ∃ x ∈ K, dist y x < ‖x‖ := by
  simp only [voronoiFlower_def, mem_iUnion₂, mem_ball, exists_prop]

/-- A point {lean}`y` lies in the Voronoi flower of {lean}`K` exactly when some $`x \in K` is
strictly closer to {lean}`y` than to the origin. -/
theorem mem_voronoiFlower_iff_dist : y ∈ voronoiFlower K ↔ ∃ x ∈ K, dist x y < dist x 0 := by
  simp only [mem_voronoiFlower, dist_comm y, dist_zero_right]

/-- The Voronoi flower is open, as a union of open balls. -/
theorem isOpen_voronoiFlower (K : Set E) : IsOpen (voronoiFlower K) := by
  rw [voronoiFlower_def]
  exact isOpen_biUnion fun _ _ ↦ isOpen_ball

/-- The Voronoi flower is monotone in the set. -/
@[gcongr]
theorem voronoiFlower_mono (h : K ⊆ L) : voronoiFlower K ⊆ voronoiFlower L := by
  simp only [voronoiFlower_def]
  exact biUnion_subset_biUnion_left h

/-- The Voronoi flower of the empty set is empty. -/
@[simp]
theorem voronoiFlower_empty : voronoiFlower (∅ : Set E) = ∅ := by
  simp [voronoiFlower_def]

/-- The Voronoi flower of a point {lean}`x` is the open ball about {lean}`x` through the origin. -/
@[simp]
theorem voronoiFlower_singleton (x : E) : voronoiFlower {x} = ball x ‖x‖ := by
  simp [voronoiFlower_def]

/-- The Voronoi flower of a union is the union of the Voronoi flowers. -/
theorem voronoiFlower_iUnion {ι : Sort*} (K : ι → Set E) :
    voronoiFlower (⋃ i, K i) = ⋃ i, voronoiFlower (K i) := by
  simp only [voronoiFlower_def]
  exact biUnion_iUnion K _

/-- The Voronoi flower of a union of two sets is the union of their Voronoi flowers. -/
theorem voronoiFlower_union (K L : Set E) :
    voronoiFlower (K ∪ L) = voronoiFlower K ∪ voronoiFlower L := by
  simp only [voronoiFlower_def]
  exact biUnion_union K L _

/-- A point of a Voronoi flower has positive norm: if $`\operatorname{dist} y x < \|x\|` then
{lean}`y` is not at distance $`0` from the origin. -/
theorem norm_pos_of_mem_voronoiFlower (hy : y ∈ voronoiFlower K) : 0 < ‖y‖ := by
  obtain ⟨x, -, hx⟩ := mem_voronoiFlower.1 hy
  have h := norm_sub_norm_le x y
  rw [dist_eq_norm_sub'] at hx
  linarith

/-- The origin lies in no Voronoi flower. -/
theorem zero_notMem_voronoiFlower (K : Set E) : (0 : E) ∉ voronoiFlower K := fun h ↦ by
  simpa using norm_pos_of_mem_voronoiFlower h

/-- A point of the Voronoi flower of {lean}`K` has norm less than twice the norm of some point of
{lean}`K`. -/
theorem exists_norm_lt_two_mul_of_mem_voronoiFlower (hy : y ∈ voronoiFlower K) :
    ∃ x ∈ K, ‖y‖ < 2 * ‖x‖ := by
  obtain ⟨x, hxK, hx⟩ := mem_voronoiFlower.1 hy
  refine ⟨x, hxK, ?_⟩
  have h := norm_le_norm_add_norm_sub' y x
  rw [dist_eq_norm_sub] at hx
  linarith

/-- The Voronoi flower of a bounded set is bounded: its points have norm less than twice the norm
of some point of {lean}`K`. -/
theorem isBounded_voronoiFlower (hK : Bornology.IsBounded K) :
    Bornology.IsBounded (voronoiFlower K) := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  refine (isBounded_closedBall (x := (0 : E)) (r := 2 * R)).subset fun y hy ↦ ?_
  obtain ⟨x, hx, hyx⟩ := exists_norm_lt_two_mul_of_mem_voronoiFlower hy
  have hxR := mem_closedBall_zero_iff.1 (hR hx)
  rw [mem_closedBall_zero_iff]
  linarith

/-- *Containment in the cell of the origin.* A set {lean}`K` lies in the Voronoi cell of the origin
with respect to {lean}`A` exactly when no point of {lean}`A` lies in the Voronoi flower of
{lean}`K`. -/
theorem subset_voronoiCellSet_zero_iff_disjoint {A : Set E} :
    K ⊆ voronoiCellSet A 0 ↔ Disjoint (voronoiFlower K) A := by
  simp only [subset_def, mem_voronoiCellSet, dist_zero_right, disjoint_left, mem_voronoiFlower]
  refine ⟨fun h z ⟨x, hx, hzx⟩ hz ↦ (h x hx z hz).not_gt (by rwa [dist_comm]),
    fun h x hx z hz ↦ not_lt.1 fun hlt ↦ h ⟨x, hx, by rwa [dist_comm]⟩ hz⟩

/-- Adding the origin to the nuclei does not change the cell of the origin: {lean}`K` lies in the
Voronoi cell of the origin with respect to {lean}`A ∪ {0}` exactly when no point of {lean}`A` lies
in the Voronoi flower of {lean}`K`. -/
theorem subset_voronoiCellSet_insert_zero_iff_disjoint {A : Set E} :
    K ⊆ voronoiCellSet (insert 0 A) 0 ↔ Disjoint (voronoiFlower K) A := by
  rw [← subset_voronoiCellSet_zero_iff_disjoint]
  simp only [subset_def, mem_voronoiCellSet, forall_mem_insert, le_refl, true_and]

variable [NormedSpace ℝ E]

/-- In a real seminormed space, a point lies in the Voronoi flower of the closed ball
{lean}`closedBall 0 r` exactly when its norm is positive and less than $`2 \cdot r`. For $`r \le 0`
there is no such point. -/
theorem mem_voronoiFlower_closedBall {r : ℝ} :
    y ∈ voronoiFlower (closedBall (0 : E) r) ↔ 0 < ‖y‖ ∧ ‖y‖ < 2 * r := by
  refine ⟨fun hy ↦ ⟨norm_pos_of_mem_voronoiFlower hy, ?_⟩, fun ⟨hy0, hyr⟩ ↦ ?_⟩
  · obtain ⟨x, hx, hyx⟩ := exists_norm_lt_two_mul_of_mem_voronoiFlower hy
    rw [mem_closedBall_zero_iff] at hx
    linarith
  · -- the centre is the point of norm `r` on the ray through `y`
    have hr : 0 < r := by linarith [hy0, hyr]
    have hnorm : ‖(r / ‖y‖) • y‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy0.ne']
    refine mem_voronoiFlower.2 ⟨(r / ‖y‖) • y, by simp [hnorm], ?_⟩
    have hsub : y - (r / ‖y‖) • y = (1 - r / ‖y‖) • y := by rw [sub_smul, one_smul]
    have hdist : dist y ((r / ‖y‖) • y) = |‖y‖ - r| := by
      rw [dist_eq_norm_sub, hsub, norm_smul, Real.norm_eq_abs, ← abs_norm y, ← abs_mul, abs_norm,
        sub_mul, one_mul, div_mul_cancel₀ _ hy0.ne']
    rw [hdist, hnorm, abs_lt]
    constructor <;> linarith [hy0, hyr]

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space the Voronoi flower of the closed ball about the origin of radius
{lean}`r` is the open ball of radius $`2 \cdot r` without the origin, for every real {lean}`r`; both
sides are empty for $`r \le 0`, and in the zero space. -/
theorem voronoiFlower_closedBall (r : ℝ) :
    voronoiFlower (closedBall (0 : E) r) = ball 0 (2 * r) \ {0} := by
  ext y
  simp only [mem_voronoiFlower_closedBall, norm_pos_iff, mem_sdiff, mem_ball_zero_iff,
    mem_singleton_iff, and_comm]

/-- For a measure on a real normed space that gives the origin measure $`0` (for instance a measure
in which all singletons are null), the Voronoi flower of {lean}`closedBall 0 r` has the measure of
the open ball {lean}`ball 0 (2 * r)`. -/
theorem measure_voronoiFlower_closedBall [MeasurableSpace E] {μ : Measure E} (hμ : μ {0} = 0)
    (r : ℝ) : μ (voronoiFlower (closedBall (0 : E) r)) = μ (ball 0 (2 * r)) := by
  rw [voronoiFlower_closedBall]
  exact measure_sdiff_null hμ

end Normed

end TauCeti
