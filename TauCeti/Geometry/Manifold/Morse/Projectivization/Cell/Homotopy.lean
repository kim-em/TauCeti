/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Geometry.Manifold.Morse.Cell.Homology
public import TauCeti.Geometry.Manifold.Morse.Projectivization.Cell.Chart
import scripts.DocRoles

set_option doc.verso true

/-!
# The Morse cell at $`[e_m]` on $`\mathbb{CP}^n` is homotopic to the standard $`2m`-cell

Let $`f([z]) = \left(\sum_j j \|z_j\|^2\right) / \sum_j \|z_j\|^2` be the moment function with the
standard weights on $`\mathbb{CP}^n = \mathbb{P}(\mathbb{C}^{n+1})`. The Morse chart
{forward_lean}`TauCeti.projectiveMomentCellChart m` at its critical point $`[e_m]`, of value $`m`
and index $`2m`, attaches a cell when the level $`m` is crossed; on the unit disc $`D^{2m}` its
characteristic map is the characteristic map
{forward_lean}`TauCeti.ComplexProjectiveSpace.cellMap m` of the standard $`2m`-cell of
$`\mathbb{CP}^n`, restricted to a small ellipsoid
({name}`TauCeti.morseCellMap_projectiveMomentCellChart`). This file compares it with the whole
standard cell, as maps of pairs
$`(D^{2m}, S^{2m-1}) \to (\{f \le m + \varepsilon\}, \{f \le m - \varepsilon\})`.

*The standard cell as a map of pairs.* On the standard cell, read through the Euclidean disc of
$`\mathbb{C}^m`, the moment function is $`f = m - \sum_j (m - j) \|v_j\|^2`
({forward}`TauCeti.projectiveMomentFunction_homeomorphProjectivization_cellMap`): its point over
$`v` is $`[v_0 : \cdots : v_{m-1} : \sqrt{1 - \|v\|^2} : 0 : \cdots : 0]`. So the cell lies in
$`\{f \le m\}`, and its boundary sphere $`\|v\| = 1`, where
$`\sum_j (m - j) \|v_j\|^2 \ge \|v\|^2 = 1`, in $`\{f \le m - 1\}`. Reading $`D^{2m}` as the
Euclidean disc of $`\mathbb{C}^m` through the interleaved real coordinates
$`(\operatorname{Re} v_0, \operatorname{Im} v_0, \operatorname{Re} v_1, \ldots)`, the standard
characteristic map is therefore, for $`0 \le \varepsilon \le 1`, a map of pairs into the sublevel
pair of $`f` across the level $`m` ({forward}`TauCeti.projectiveMomentCellPairMap`).

*The homotopy.* Both characteristic maps send $`w \in D^{2m}` to the point of the standard cell over
a vector $`v_j = c_j (w_{2j} + w_{2j+1} i)` with real coefficients:
{forward_lean}`cⱼ = √(ε / (m - j))` for the Morse cell and $`c_j = 1` for the standard cell.
Interpolating linearly, the coefficient $`c_j(t) = (1 - t) \sqrt{\varepsilon / (m - j)} + t` stays
between {forward_lean}`√(ε / (m - j))` and $`1` for $`\varepsilon \le 1`. So $`\|v\| \le \|w\|`
throughout, and on the boundary sphere
$`\sum_j (m - j) \|v_j\|^2 \ge \sum_j \varepsilon (w_{2j}^2 + w_{2j+1}^2) = \varepsilon`, that is,
$`f \le m - \varepsilon`. This is a homotopy of maps of pairs from the Morse characteristic map
{forward}`TauCeti.projectiveMomentMorseCellPairMap` of the chart to the standard one
({forward}`TauCeti.projectiveMomentCellPairHomotopy`). On the boundary spheres it is a homotopy, in
$`\{f \le m - \varepsilon\}`, from the Morse attaching map to the attaching map of the standard
cell.

*Relative homology.* Homotopic maps of pairs induce the same map on relative singular homology, and
the Morse characteristic map carries the relative homology across the level
({name}`TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap`). So for
$`0 < \varepsilon < 1/2` the standard $`2m`-cell induces an isomorphism
$`H_{2m}(D^{2m}, S^{2m-1}; R) \cong H_{2m}(\{f \le m + \varepsilon\}, \{f \le m - \varepsilon\}; R)`
({forward}`TauCeti.isIso_singularHomologyMap_projectiveMomentCellPairMap`). So the characteristic
map of the standard $`2m`-cell, with $`D^{2m}` read in the interleaved real coordinates, gives the
relative homology across the critical level $`m`. The cellular chains of $`\mathbb{CP}^n` read the
disc through {name}`TauCeti.diskHomeomorphClosedBall` instead; comparing the two still needs the
permutation of coordinates between these readings, which changes the generator by its sign.

## Main results

* {forward}`TauCeti.projectiveMomentFunction_homeomorphProjectivization_cellMap`: the moment
  function on the standard $`2m`-cell.
* {forward}`TauCeti.projectiveMomentCellPairMap`: the characteristic map of the standard $`2m`-cell
  as a map of pairs
  $`(D^{2m}, S^{2m-1}) \to (\{f \le m + \varepsilon\}, \{f \le m - \varepsilon\})`.
* {forward}`TauCeti.projectiveMomentMorseCellPairMap`: the Morse characteristic map of
  {forward_lean}`TauCeti.projectiveMomentCellChart m` as a map of pairs.
* {forward}`TauCeti.projectiveMomentCellPairHomotopy`: a homotopy of maps of pairs from the Morse
  characteristic map to it.
* {forward}`TauCeti.singularHomologyMap_morseCharacteristicPairMap_projectiveMomentCellChart`: so
  both induce the same map on relative singular homology.
* {forward}`TauCeti.isIso_singularHomologyMap_projectiveMomentCellPairMap`: the standard $`2m`-cell
  carries the relative homology of the sublevel pair across the level $`m`.
* {forward}`TauCeti.isZero_singularHomology_sublevelPair_projectiveMomentFunction_of_ne`: in the
  degrees other than $`2m` that relative homology vanishes.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2, Remark 3.3 and the example of $`\mathbb{CP}^n` in §4.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, Example 0.6 (the cell structure of $`\mathbb{CP}^n`).
-/

public section

noncomputable section

open Set Metric Function Projectivization CategoryTheory Limits
open scoped Manifold ContDiff LinearAlgebra.Projectivization unitInterval

universe v w

namespace TauCeti

variable {n : ℕ}

/-! ### The moment function on the standard cell -/

/-- *The moment function on the standard $`2m`-cell.* At the point over {lean}`v` in the closed unit
disc of $`\mathbb{C}^m` of the standard $`2m`-cell of $`\mathbb{CP}^n`, the image of
{lean}`TauCeti.ComplexProjectiveSpace.cellMap m` read in {lean}`ℙ ℂ (Fin (n + 1) → ℂ)` through the
radial homeomorphism {lean}`(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph`, the moment
function with the standard weights takes the value $`m - \sum_j (m - j) \|v_j\|^2`. -/
theorem projectiveMomentFunction_homeomorphProjectivization_cellMap (m : Fin (n + 1))
    {v : EuclideanSpace ℂ (Fin m)} (hv : ‖v‖ ≤ 1) :
    projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ))
        (ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
          ((complexEuclideanRealCoords rfl).unitBallHomeomorph v))) =
      (m : ℕ) - ∑ j : Fin m, (((m : ℕ) : ℝ) - (j : ℕ)) * ‖v j‖ ^ 2 := by
  have hx : (complexEuclideanRealCoords (rfl : 2 * (m : ℕ) = 2 * m)).unitBallHomeomorph v ∈
      closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, ContinuousLinearEquiv.norm_unitBallHomeomorph_le_one_iff]
    exact hv
  set u := ComplexProjectiveSpace.hemispherePoint n v
  have hu : ‖u‖ = 1 := ComplexProjectiveSpace.norm_hemispherePoint m.is_le hv
  have hsq : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  rw [ComplexProjectiveSpace.cellMap_apply _ _ hx,
    ComplexProjectiveSpace.homeomorphProjectivization_mk, projectiveMomentFunction_mk]
  simp only [Homeomorph.symm_apply_apply]
  -- The representative `u` is a unit vector, so the denominator is `1`.
  have hden : ∑ i, ‖u i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
  -- In the numerator, only the coordinates `j ≤ m` of `u` contribute.
  have hnum : ∑ i : Fin (n + 1), ((i : ℕ) : ℝ) * ‖u i‖ ^ 2 =
      ∑ j : Fin m, ((j : ℕ) : ℝ) * ‖v j‖ ^ 2 + (m : ℕ) * (1 - ‖v‖ ^ 2) := by
    rw [Fin.sum_univ_eq_sum_castLE_add m _ fun j hj ↦ by
      rw [ComplexProjectiveSpace.hemispherePoint_apply_of_gt v hj, norm_zero, sq, mul_zero,
        mul_zero]]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ComplexProjectiveSpace.hemispherePoint_apply_of_lt v (by simp)]
      rfl
    · rw [ComplexProjectiveSpace.hemispherePoint_apply_of_eq v rfl, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt hsq]
  rw [hden, div_one, hnum, EuclideanSpace.norm_sq_eq, mul_sub, Finset.mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-! ### The interpolation between the Morse cell and the standard cell -/

/-- The interpolating coefficient {lean}`(1 - t) * √(ε / (m - j)) + t` of the coordinate {lean}`j`.
-/
private def momentCellCoeff (ε : ℝ) (m : ℕ) (t : ℝ) (j : Fin m) : ℝ :=
  (1 - t) * √(ε / (m - j)) + t

/-- The vector $`(c_j(t) v_j)_j` of $`\mathbb{C}^m`, where $`v` is {lean}`w` read in the interleaved
real coordinates and $`c_j(t) = (1 - t) \sqrt{\varepsilon / (m - j)} + t`: the scaling
{lean}`TauCeti.projectiveMomentCellScaling ε m` at $`t = 0` and the interleaved coordinates at
$`t = 1`. -/
private def momentCellPath (ε : ℝ) (m : ℕ) (t : ℝ) (w : EuclideanSpace ℝ (Fin (2 * m))) :
    EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun j ↦
    (momentCellCoeff ε m t j : ℂ) * (complexEuclideanRealLinearIsometryEquiv m).symm w j

private theorem continuous_momentCellPath (ε : ℝ) (m : ℕ) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (2 * m)) ↦ momentCellPath ε m p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  refine (Complex.continuous_ofReal.comp ?_).mul
    ((PiLp.continuous_apply 2 _ j).comp
      ((complexEuclideanRealLinearIsometryEquiv m).symm.continuous.comp continuous_snd))
  unfold momentCellCoeff
  fun_prop

private theorem momentCellPath_zero (ε : ℝ) (m : ℕ) (w : EuclideanSpace ℝ (Fin (2 * m))) :
    momentCellPath ε m 0 w = projectiveMomentCellScaling ε m w := by
  ext j
  simp [momentCellPath, momentCellCoeff, projectiveMomentCellScaling_apply,
    complexRealIndexEquiv_apply_zero, complexRealIndexEquiv_apply_one]

private theorem momentCellPath_one (ε : ℝ) (m : ℕ) (w : EuclideanSpace ℝ (Fin (2 * m))) :
    momentCellPath ε m 1 w = (complexEuclideanRealLinearIsometryEquiv m).symm w := by
  ext j
  simp [momentCellPath, momentCellCoeff]

/-- For $`0 \le \varepsilon \le 1` and $`t \in [0, 1]`, the coefficient $`c_j(t)` lies between
{lean}`√(ε / (m - j))` and $`1`. -/
private theorem sqrt_le_momentCellCoeff_and_momentCellCoeff_le_one {ε : ℝ} (hε₁ : ε ≤ 1)
    {m : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin m) :
    √(ε / (m - j)) ≤ momentCellCoeff ε m t j ∧ momentCellCoeff ε m t j ≤ 1 := by
  have hj : (1 : ℝ) ≤ m - j := le_sub_iff_add_le'.2 (by exact_mod_cast j.isLt)
  have hs : √(ε / (m - j)) ≤ 1 :=
    Real.sqrt_le_one.2 ((div_le_one (by linarith)).2 (hε₁.trans hj))
  obtain ⟨ht₀, ht₁⟩ := ht
  unfold momentCellCoeff
  constructor <;> nlinarith

private theorem norm_momentCellPath_apply_sq (ε : ℝ) (m : ℕ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin (2 * m))) (j : Fin m) :
    ‖momentCellPath ε m t w j‖ ^ 2 =
      momentCellCoeff ε m t j ^ 2 *
        ‖(complexEuclideanRealLinearIsometryEquiv m).symm w j‖ ^ 2 := by
  rw [momentCellPath, PiLp.toLp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]

/-- Along the interpolation the vector stays in the disc of radius $`\|w\|`. -/
private theorem norm_momentCellPath_le {ε : ℝ} (hε₁ : ε ≤ 1) {m : ℕ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin (2 * m))) :
    ‖momentCellPath ε m t w‖ ≤ ‖w‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, ← (complexEuclideanRealLinearIsometryEquiv m).symm.norm_map w,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨h₀, h₁⟩ := sqrt_le_momentCellCoeff_and_momentCellCoeff_le_one hε₁ ht j
  rw [norm_momentCellPath_apply_sq]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ ((Real.sqrt_nonneg _).trans h₀) h₁)

/-- Along the interpolation the weighted square norm $`\sum_j (m - j) \|v_j\|^2` stays at least
$`\varepsilon \|w\|^2`. -/
private theorem mul_norm_sq_le_sum_mul_norm_momentCellPath_sq {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {m : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin (2 * m))) :
    ε * ‖w‖ ^ 2 ≤ ∑ j : Fin m, ((m : ℝ) - j) * ‖momentCellPath ε m t w j‖ ^ 2 := by
  rw [← (complexEuclideanRealLinearIsometryEquiv m).symm.norm_map w, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj : (0 : ℝ) < m - j := sub_pos.2 (by exact_mod_cast j.isLt)
  obtain ⟨h₀, -⟩ := sqrt_le_momentCellCoeff_and_momentCellCoeff_le_one hε₁ ht j
  have hc : ε / (m - j) ≤ momentCellCoeff ε m t j ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg hε hj.le)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h₀ 2
  rw [norm_momentCellPath_apply_sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc ε = ((m : ℝ) - j) * (ε / (m - j)) := by field_simp
    _ ≤ ((m : ℝ) - j) * momentCellCoeff ε m t j ^ 2 := mul_le_mul_of_nonneg_left hc hj.le

/-- The point of the standard $`2m`-cell over $`v \in \mathbb{C}^m`, read in
{lean}`ℙ ℂ (Fin (n + 1) → ℂ)`. -/
private abbrev standardCellPoint (m : Fin (n + 1)) (v : EuclideanSpace ℂ (Fin m)) :
    ℙ ℂ (Fin (n + 1) → ℂ) :=
  ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
    ((complexEuclideanRealCoords rfl).unitBallHomeomorph v))

private theorem continuousOn_standardCellPoint (m : Fin (n + 1)) :
    ContinuousOn (standardCellPoint m) (closedBall 0 1) := by
  refine (ComplexProjectiveSpace.homeomorphProjectivization n).continuous.comp_continuousOn
    ((ComplexProjectiveSpace.continuousOn_cellMap m rfl).comp
      (complexEuclideanRealCoords rfl).unitBallHomeomorph.continuous.continuousOn fun v hv ↦ ?_)
  rw [mem_closedBall_zero_iff, ContinuousLinearEquiv.norm_unitBallHomeomorph_le_one_iff]
  exact mem_closedBall_zero_iff.1 hv

/-- The homotopy between the two characteristic maps, on $`[0, 1] \times \mathbb{R}^{2m}`. -/
private abbrev cellHomotopyMap (ε : ℝ) (m : Fin (n + 1)) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin (2 * m))) : ℙ ℂ (Fin (n + 1) → ℂ) :=
  standardCellPoint m (momentCellPath ε m t w)

/-- The homotopy is continuous along continuous times in $`[0, 1]` and points of the disc. -/
private theorem continuous_cellHomotopyMap_comp {ε : ℝ} (hε₁ : ε ≤ 1) (m : Fin (n + 1))
    {X : Type*} [TopologicalSpace X] {t : X → ℝ} {w : X → EuclideanSpace ℝ (Fin (2 * m))}
    (ht : Continuous t) (hw : Continuous w) (ht₁ : ∀ x, t x ∈ Icc (0 : ℝ) 1)
    (hw₁ : ∀ x, ‖w x‖ ≤ 1) :
    Continuous fun x ↦ cellHomotopyMap ε m (t x) (w x) :=
  (continuousOn_standardCellPoint m).comp_continuous
    ((continuous_momentCellPath ε m).comp (ht.prodMk hw))
    fun x ↦ mem_closedBall_zero_iff.2 ((norm_momentCellPath_le hε₁ (ht₁ x) (w x)).trans (hw₁ x))

/-- At time $`0`, the homotopy is the Morse cell map of {lean}`TauCeti.projectiveMomentCellChart m`
on the disc. -/
private theorem cellHomotopyMap_zero {ε : ℝ} (hε₁ : ε < 1) (m : Fin (n + 1))
    {w : EuclideanSpace ℝ (Fin (2 * m))} (hw : ‖w‖ ≤ 1) :
    cellHomotopyMap ε m 0 w = (projectiveMomentCellChart m).toOpenPartialHomeomorph.morseCellMap
      (Nat.mul_le_mul_left 2 m.is_le) ε w :=
  (congrArg (standardCellPoint m) (momentCellPath_zero ε m w)).trans
    (morseCellMap_projectiveMomentCellChart m hε₁ hw).symm

/-- The homotopy is continuous on $`[0, 1] \times D^{2m}`. -/
private theorem continuous_cellHomotopyMap_disk {ε : ℝ} (hε₁ : ε ≤ 1) (m : Fin (n + 1)) :
    Continuous fun p : I × TopCat.disk.{0} (2 * m) ↦ cellHomotopyMap ε m p.1 p.2.down :=
  continuous_cellHomotopyMap_comp hε₁ m (continuous_subtypeVal.comp continuous_fst)
    (continuous_subtypeVal.comp (continuous_uliftDown.comp continuous_snd)) (fun p ↦ p.1.property)
    fun p ↦ mem_closedBall_zero_iff.1 p.2.down.property

/-- The homotopy is continuous on $`[0, 1] \times S^{2m-1}`. -/
private theorem continuous_cellHomotopyMap_diskBoundary {ε : ℝ} (hε₁ : ε ≤ 1) (m : Fin (n + 1)) :
    Continuous fun p : I × TopCat.diskBoundary.{0} (2 * m) ↦ cellHomotopyMap ε m p.1 p.2.down :=
  continuous_cellHomotopyMap_comp hε₁ m (continuous_subtypeVal.comp continuous_fst)
    (continuous_subtypeVal.comp (continuous_uliftDown.comp continuous_snd)) (fun p ↦ p.1.property)
    fun p ↦ (mem_sphere_zero_iff_norm.1 p.2.down.property).le

/-- Along the homotopy, the disc stays in the sublevel $`\{f \le m\}`, so in
$`\{f \le m + \varepsilon\}`. -/
private theorem projectiveMomentFunction_cellHomotopyMap_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (m : Fin (n + 1)) (t : I) (w : TopCat.disk.{0} (2 * m)) :
    projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) (cellHomotopyMap ε m t w.down) ≤
      (m : ℕ) + ε := by
  rw [cellHomotopyMap, projectiveMomentFunction_homeomorphProjectivization_cellMap m
    ((norm_momentCellPath_le hε₁ t.property _).trans (mem_closedBall_zero_iff.1 w.down.property))]
  refine (sub_le_self _ (Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _))).trans
    (le_add_of_nonneg_right hε)
  exact sub_nonneg.2 (by exact_mod_cast j.isLt.le)

/-- Along the homotopy, the boundary sphere stays in the sublevel $`\{f \le m - \varepsilon\}`. -/
private theorem projectiveMomentFunction_cellHomotopyMap_le_sub {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (m : Fin (n + 1)) (t : I) (s : TopCat.diskBoundary.{0} (2 * m)) :
    projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) (cellHomotopyMap ε m t s.down) ≤
      (m : ℕ) - ε := by
  have hs : ‖(s.down : EuclideanSpace ℝ (Fin (2 * m)))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 s.down.property
  rw [cellHomotopyMap, projectiveMomentFunction_homeomorphProjectivization_cellMap m
    ((norm_momentCellPath_le hε₁ t.property _).trans hs.le)]
  have h := mul_norm_sq_le_sum_mul_norm_momentCellPath_sq hε hε₁ (m := m) t.property s.down
  rw [hs, one_pow, mul_one] at h
  push_cast
  linarith

/-! ### The standard cell as a map of pairs -/

/-- *The characteristic map of the standard $`2m`-cell as a map of pairs.* For
$`0 \le \varepsilon \le 1`, the characteristic map {lean}`TauCeti.ComplexProjectiveSpace.cellMap m`
of the standard $`2m`-cell of $`\mathbb{CP}^n`, read in {lean}`ℙ ℂ (Fin (n + 1) → ℂ)` and on the
Euclidean disc $`D^{2m}`, as a map of pairs
$`(D^{2m}, S^{2m-1}) \to (\{f \le m + \varepsilon\}, \{f \le m - \varepsilon\})` into the sublevel
pair of the moment function $`f` with the standard weights. The disc $`D^{2m}` is read as the
Euclidean disc of $`\mathbb{C}^m` in the interleaved real coordinates
$`w \mapsto (w_{2j} + w_{2j+1} i)_j`, and then as the sup-norm ball on which
$`\operatorname{cellMap}(m)` is defined through the radial homeomorphism
{lean}`(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph`
({forward}`TauCeti.coe_projectiveMomentCellPairMap_fst_apply`). The cell lies in $`\{f \le m\}` and
its boundary sphere in $`\{f \le m - 1\}`. -/
def projectiveMomentCellPairMap (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    diskBoundaryPair.{0} (2 * m) ⟶ sublevelPair (projectiveMomentFunction ℂ
      fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) (a := (m : ℕ) - ε) (b := (m : ℕ) + ε) (by linarith) :=
  TopPair.ofHom
    (TopCat.ofHom
      { toFun w := ⟨cellHomotopyMap ε m 1 w.down,
          projectiveMomentFunction_cellHomotopyMap_le hε hε₁ m 1 w⟩
        continuous_toFun := ((continuous_cellHomotopyMap_disk hε₁ m).comp
          (Continuous.prodMk_right 1)).subtype_mk _ })
    (TopCat.ofHom
      { toFun s := ⟨cellHomotopyMap ε m 1 s.down,
          projectiveMomentFunction_cellHomotopyMap_le_sub hε hε₁ m 1 s⟩
        continuous_toFun := ((continuous_cellHomotopyMap_diskBoundary hε₁ m).comp
          (Continuous.prodMk_right 1)).subtype_mk _ })
    (by
      ext s
      exact Subtype.ext (congrArg (cellHomotopyMap ε m 1)
        (TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down _ s).symm))

/-- On the disc, {name}`TauCeti.projectiveMomentCellPairMap` is the characteristic map
{lean}`TauCeti.ComplexProjectiveSpace.cellMap m` of the standard $`2m`-cell, read in
{lean}`ℙ ℂ (Fin (n + 1) → ℂ)`, precomposed with the interleaved real coordinates
$`w \mapsto (w_{2j} + w_{2j+1} i)_j` of $`\mathbb{C}^m` and the radial homeomorphism
{lean}`(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph`. -/
theorem coe_projectiveMomentCellPairMap_fst_apply (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (w : TopCat.disk.{0} (2 * m)) :
    (TopPair.Hom.fst (projectiveMomentCellPairMap m hε hε₁) w).val =
      ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
        ((complexEuclideanRealCoords rfl).unitBallHomeomorph
          ((complexEuclideanRealLinearIsometryEquiv m).symm w.down))) :=
  congrArg (standardCellPoint m) (momentCellPath_one ε m w.down)

/-- On the boundary sphere, {name}`TauCeti.projectiveMomentCellPairMap` is the attaching map of the
standard $`2m`-cell: the same formula as on the disc
({name}`TauCeti.coe_projectiveMomentCellPairMap_fst_apply`), with values in
$`\{f \le m - \varepsilon\}`. -/
theorem coe_projectiveMomentCellPairMap_snd_apply (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (s : TopCat.diskBoundary.{0} (2 * m)) :
    (TopPair.Hom.snd (projectiveMomentCellPairMap m hε hε₁) s).val =
      ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
        ((complexEuclideanRealCoords rfl).unitBallHomeomorph
          ((complexEuclideanRealLinearIsometryEquiv m).symm s.down))) :=
  congrArg (standardCellPoint m) (momentCellPath_one ε m s.down)

/-! ### The homotopy and relative homology -/

/-- *The Morse cell at $`[e_m]` as a map of pairs.* For $`0 \le \varepsilon < 1`, the characteristic
map $`(D^{2m}, S^{2m-1}) \to (\{f \le m + \varepsilon\}, \{f \le m - \varepsilon\})` of the cell of
index $`2m` of the Morse chart {lean}`TauCeti.projectiveMomentCellChart m` at $`[e_m]`, of value
{lean}`m`: the map {name}`OpenPartialHomeomorph.morseCharacteristicPairMap` of this chart. -/
abbrev projectiveMomentMorseCellPairMap (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < 1) :
    diskBoundaryPair.{0} (2 * m) ⟶ sublevelPair (projectiveMomentFunction ℂ
      fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) (a := (m : ℕ) - ε) (b := (m : ℕ) + ε) (by linarith) :=
  (projectiveMomentCellChart m).toOpenPartialHomeomorph.morseCharacteristicPairMap
    (closedBall_sqrt_inter_subset_projectiveMomentCellChart_target m hε₁)
    (fun _ hy ↦ projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source m hy)
    (Nat.mul_le_mul_left 2 m.is_le) hε

/-- *The Morse cell at $`[e_m]` is homotopic to the standard $`2m`-cell.* For
$`0 \le \varepsilon < 1`, the characteristic map
$`(D^{2m}, S^{2m-1}) \to (\{f \le m + \varepsilon\}, \{f \le m - \varepsilon\})` of the cell of the
Morse chart {lean}`TauCeti.projectiveMomentCellChart m` at $`[e_m]`
({name}`TauCeti.projectiveMomentMorseCellPairMap`) is homotopic, as a map of pairs, to the
characteristic map {name}`TauCeti.projectiveMomentCellPairMap` of the standard $`2m`-cell. At time
$`t` it sends $`w` to the point of the standard cell over $`(c_j(t) (w_{2j} + w_{2j+1} i))_j`, where
$`c_j(t) = (1 - t) \sqrt{\varepsilon / (m - j)} + t`. In particular, its restriction to the boundary
spheres is a homotopy in $`\{f \le m - \varepsilon\}` from the Morse attaching map to the attaching
map of the standard cell. -/
def projectiveMomentCellPairHomotopy (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < 1) :
    TopPair.Homotopy (projectiveMomentMorseCellPairMap m hε hε₁)
      (projectiveMomentCellPairMap m hε hε₁.le) where
  fst :=
    { toFun p := ⟨cellHomotopyMap ε m p.1 p.2.down,
        projectiveMomentFunction_cellHomotopyMap_le hε hε₁.le m p.1 p.2⟩
      continuous_toFun := (continuous_cellHomotopyMap_disk hε₁.le m).subtype_mk _
      map_zero_left w := Subtype.ext <|
        (cellHomotopyMap_zero hε₁ m (mem_closedBall_zero_iff.1 w.down.property)).trans
          ((congrArg Subtype.val (ConcreteCategory.congr_hom
            (OpenPartialHomeomorph.morseCharacteristicPairMap_fst _ _ _ hε) w)).trans
            (OpenPartialHomeomorph.coe_morseCharacteristicMap_apply _ _ _ hε w)).symm
      map_one_left w := rfl }
  snd :=
    { toFun p := ⟨cellHomotopyMap ε m p.1 p.2.down,
        projectiveMomentFunction_cellHomotopyMap_le_sub hε hε₁.le m p.1 p.2⟩
      continuous_toFun := (continuous_cellHomotopyMap_diskBoundary hε₁.le m).subtype_mk _
      map_zero_left s := Subtype.ext <|
        (cellHomotopyMap_zero hε₁ m (mem_sphere_zero_iff_norm.1 s.down.property).le).trans
          ((congrArg Subtype.val (ConcreteCategory.congr_hom
            (OpenPartialHomeomorph.morseCharacteristicPairMap_snd _ _ _ hε) s)).trans
            (OpenPartialHomeomorph.coe_morseAttachingMap_apply _ _ _ hε s)).symm
      map_one_left s := rfl }
  w := by
    ext x
    exact Subtype.ext (congrArg (cellHomotopyMap ε m _)
      (TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down _ x.1))

/-- At time {lean}`t`, the homotopy {name}`TauCeti.projectiveMomentCellPairHomotopy` sends
$`w \in D^{2m}` to the point of the standard $`2m`-cell over $`(c_j(t) v_j)_j`, where $`v` is
{lean}`w` in the interleaved real coordinates of $`\mathbb{C}^m` and
$`c_j(t) = (1 - t) \sqrt{\varepsilon / (m - j)} + t`. -/
theorem coe_projectiveMomentCellPairHomotopy_fst_apply (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε < 1)
    (t : I) (w : TopCat.disk.{0} (2 * m)) :
    ((projectiveMomentCellPairHomotopy m hε hε₁).fst (t, w)).val =
      ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
        ((complexEuclideanRealCoords rfl).unitBallHomeomorph (WithLp.toLp 2 fun j : Fin m ↦
          (((1 - t) * √(ε / (m - j)) + t : ℝ) : ℂ) *
            (complexEuclideanRealLinearIsometryEquiv m).symm w.down j))) :=
  (rfl)

/-- On the boundary sphere, the homotopy {name}`TauCeti.projectiveMomentCellPairHomotopy` is given
by the same formula as on the disc ({name}`TauCeti.coe_projectiveMomentCellPairHomotopy_fst_apply`),
with values in $`\{f \le m - \varepsilon\}`. -/
theorem coe_projectiveMomentCellPairHomotopy_snd_apply (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε < 1)
    (t : I) (s : TopCat.diskBoundary.{0} (2 * m)) :
    ((projectiveMomentCellPairHomotopy m hε hε₁).snd (t, s)).val =
      ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
        ((complexEuclideanRealCoords rfl).unitBallHomeomorph (WithLp.toLp 2 fun j : Fin m ↦
          (((1 - t) * √(ε / (m - j)) + t : ℝ) : ℂ) *
            (complexEuclideanRealLinearIsometryEquiv m).symm s.down j))) :=
  (rfl)

/-- The Morse characteristic map of {lean}`TauCeti.projectiveMomentCellChart m` and the
characteristic map {name}`TauCeti.projectiveMomentCellPairMap` of the standard $`2m`-cell induce the
same map on relative singular homology, as they are homotopic maps of pairs
({name}`TauCeti.projectiveMomentCellPairHomotopy`). -/
theorem singularHomologyMap_morseCharacteristicPairMap_projectiveMomentCellChart
    (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < 1)
    {A : Type v} [Category.{w} A] [Preadditive A] [HasCoproducts.{0} A] [CategoryWithHomology A]
    (R : A) (d : ℕ) :
    (diskBoundaryPair.{0} (2 * m)).singularHomologyMap
        (projectiveMomentMorseCellPairMap m hε hε₁) R d =
      (diskBoundaryPair.{0} (2 * m)).singularHomologyMap
        (projectiveMomentCellPairMap m hε hε₁.le) R d :=
  (projectiveMomentCellPairHomotopy m hε hε₁).congr_singularHomologyMap R d

/-- For $`0 < \varepsilon < 1/2`, the Morse characteristic map of the chart
{lean}`TauCeti.projectiveMomentCellChart m` at $`[e_m]`, taken in degree {lean}`k` when $`2m = k`
and over no chart otherwise, induces an isomorphism onto
$`H_k(\{f \le m + \varepsilon\}, \{f \le m - \varepsilon\}; R)` for the moment function $`f` with
the standard weights: $`[e_m]` is the only critical point in the band. -/
private theorem isIso_sigmaDesc_singularHomologyMap_projectiveMomentCellChart (m : Fin (n + 1))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : 2 * ε < 1) {A : Type v} [Category.{w} A] [Abelian A]
    [HasCoproducts.{0} A] (R : A) (k : ℕ) :
    IsIso (Sigma.desc fun i : {_i : Unit // 2 * (m : ℕ) = k} ↦
      (diskBoundaryPair.{0} k).singularHomologyMap
        ((projectiveMomentCellChart m).toOpenPartialHomeomorph.morseCharacteristicPairMap (k := k)
          (closedBall_sqrt_inter_subset_projectiveMomentCellChart_target m (by linarith))
          (i.property ▸ fun _ hy ↦
            projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source m hy)
          (i.property ▸ Nat.mul_le_mul_left 2 m.is_le) hε.le) R k) := by
  have hball : closedBall 0 √(2 * ε) ⊆ (projectiveMomentCellChart m).target :=
    closedBall_subset_projectiveMomentCellChart_target m
      ((Real.sqrt_lt' one_pos).2 (by simpa using hε₁))
  exact isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap (ι := Unit)
    (contMDiff_projectiveMomentFunction _) (fun _ ↦ projectiveMomentCellChart m)
    Subsingleton.pairwise (k := fun _ ↦ 2 * m) (fun _ ↦ Nat.mul_le_mul_left 2 m.is_le) hε
    (fun _ ↦ hball)
    (fun _ _ hy ↦ projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source m hy)
    (isClosed_Icc.preimage (continuous_projectiveMomentFunction _)).isCompact
    (fun x hx ↦ mem_iUnion.2
      ⟨(), criticalPoints_inter_preimage_Icc_subset_projectiveMomentCellChart_source m hε₁ hx⟩)
    R k

/-- For the moment function $`f` with the standard weights on $`\mathbb{CP}^n` and
$`0 < \varepsilon < 1/2`, the relative homology
$`H_k(\{f \le m + \varepsilon\}, \{f \le m - \varepsilon\}; R)` vanishes in every degree
$`k \ne 2m`: the only critical point in the band is $`[e_m]`, of index $`2m`. -/
theorem isZero_singularHomology_sublevelPair_projectiveMomentFunction_of_ne (m : Fin (n + 1))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : 2 * ε < 1) {A : Type v} [Category.{w} A] [Abelian A]
    [HasCoproducts.{0} A] (R : A) {k : ℕ} (hk : k ≠ 2 * m) :
    IsZero ((sublevelPair (projectiveMomentFunction ℂ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
      (a := (m : ℕ) - ε) (b := (m : ℕ) + ε) (by linarith)).singularHomology R k) := by
  -- No chart has index `k`, so the coproduct over the charts of index `k` is zero.
  have : IsEmpty {_i : Unit // 2 * (m : ℕ) = k} := ⟨fun i ↦ hk i.property.symm⟩
  exact ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ isEmptyElim)).of_iso (@asIso _ _ _ _ _
    (isIso_sigmaDesc_singularHomologyMap_projectiveMomentCellChart m hε hε₁ R k)).symm

/-- *The standard $`2m`-cell carries the relative homology across the level {lean}`m`.* For the
moment function $`f` with the standard weights on $`\mathbb{CP}^n` and $`0 < \varepsilon < 1/2`, the
characteristic map $`(D^{2m}, S^{2m-1}) \to (\{f \le m + \varepsilon\}, \{f \le m - \varepsilon\})`
of the standard $`2m`-cell ({name}`TauCeti.projectiveMomentCellPairMap`) induces an isomorphism
$`H_{2m}(D^{2m}, S^{2m-1}; R) \cong H_{2m}(\{f \le m + \varepsilon\}, \{f \le m - \varepsilon\}; R)`,
with coefficients in any abelian category with coproducts. It induces the same map as the Morse
characteristic map of the chart at $`[e_m]`, the only critical point in the band, which gives the
relative homology ({name}`TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap`).
-/
theorem isIso_singularHomologyMap_projectiveMomentCellPairMap (m : Fin (n + 1)) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : 2 * ε < 1) {A : Type v} [Category.{w} A] [Abelian A]
    [HasCoproducts.{0} A] (R : A) :
    IsIso ((diskBoundaryPair.{0} (2 * m)).singularHomologyMap
      (projectiveMomentCellPairMap m hε.le (by linarith)) R (2 * m)) := by
  have h := isIso_sigmaDesc_singularHomologyMap_projectiveMomentCellChart m hε hε₁ R (2 * m)
  -- The coproduct is over the single chart, so its inclusion is an isomorphism.
  let : Unique {_i : Unit // 2 * (m : ℕ) = 2 * m} := ⟨⟨⟨(), rfl⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
  have hι := Sigma.ι_comp_desc (fun _ : {_i : Unit // 2 * (m : ℕ) = 2 * m} ↦
    (diskBoundaryPair.{0} (2 * m)).singularHomologyMap
      (projectiveMomentMorseCellPairMap m hε.le (by linarith)) R (2 * m)) default
  have : IsIso (Sigma.ι (fun _ : {_i : Unit // 2 * (m : ℕ) = 2 * m} ↦
      ((diskBoundaryPair.{0} (2 * m)).singularHomology R (2 * m))) default) := by
    rw [← coproductUniqueIso_inv]
    infer_instance
  rw [← singularHomologyMap_morseCharacteristicPairMap_projectiveMomentCellChart m hε.le
    (by linarith), ← hι]
  exact IsIso.comp_isIso' this h

end TauCeti
