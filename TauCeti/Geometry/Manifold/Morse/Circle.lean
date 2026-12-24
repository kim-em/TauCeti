/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Algebra.AddCircle
import TauCeti.Analysis.Calculus.Morse.OneDimensional
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Circle.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# The Morse function $`\delta \cos (2 (\theta - r))` on the circle

On the circle $`\mathbb{R} / 2\pi\mathbb{Z}` with angle $`\theta`, the function
$`f_r(\theta) = \delta \cos (2 (\theta - r))` ({forward_lean}`TauCeti.circleCosTwo δ r`) is, for
$`\delta \ne 0`, a Morse function with two maxima and two minima. Its rotations $`f_{r(t)}` along a
path $`t \mapsto r(t)` are the end functions of the circle continuation examples of Morse homology,
whose parameter field
{name (scope := "TauCeti.Analysis.Calculus.Morse.CircleContinuation.Basic")}`TauCeti.circleContinuationField`
is studied on the universal cover in
{module -checked}`TauCeti.Analysis.Calculus.Morse.CircleContinuation.Basic`.

For $`\delta > 0` the critical points are labelled as in those examples: the maxima
$`p_j = r + j \pi` ({forward_lean}`TauCeti.circleCosTwoMax r j`) and the minima
$`q_j = r + \pi / 2 + j \pi` ({forward_lean}`TauCeti.circleCosTwoMin r j`), for $`j \in \{0, 1\}`.
In the preferred chart at any point, whose coordinate is a local real lift of the angle, the
function reads $`y \mapsto \delta \cos (2 (y - r))`, with second derivative
$`-4 \delta \cos (2 (y - r))`. So the critical points are the angles with
$`\sin (2 (\theta - r)) = 0`, each of them nondegenerate, of Morse index $`1` at the maxima, where
$`\cos (2 (\theta - r)) = 1`, and $`0` at the minima, where $`\cos (2 (\theta - r)) = -1`.

## Main declarations

* {forward}`TauCeti.circleCosTwo`: the function $`\theta \mapsto \delta \cos (2 (\theta - r))` on
  $`\operatorname{AddCircle}(2 \pi)`.
* {forward}`TauCeti.circleCosTwoSmooth`: the same function, bundled as a smooth function.
* {forward}`TauCeti.circleCosTwoMax`, {forward}`TauCeti.circleCosTwoMin`: the angles $`r + j \pi`
  and $`r + \pi / 2 + j \pi`.
* {forward}`TauCeti.circleCosTwoMax_inj`, {forward}`TauCeti.circleCosTwoMin_inj`,
  {forward}`TauCeti.circleCosTwoMax_ne_circleCosTwoMin`: the four labelled angles are distinct.
* {forward}`TauCeti.exists_circleCosTwoMax_eq`, {forward}`TauCeti.exists_circleCosTwoMin_eq`: every
  lifted maximum $`r + j \pi` and minimum $`r + \pi / 2 + j \pi`, $`j \in \mathbb{Z}`, is one of
  them; {forward}`TauCeti.exists_circleCosTwoMax_eq_add`,
  {forward}`TauCeti.exists_circleCosTwoMin_eq_add`: rotating a critical point of $`f_{r_0}` by
  $`r_1 - r_0 - n \pi`, $`n \in \mathbb{Z}`, gives one of $`f_{r_1}`.
* {forward}`TauCeti.circleCosTwoMax_add_coe`, {forward}`TauCeti.circleCosTwoMin_add_coe`,
  {forward}`TauCeti.circleCosTwoMax_sub_coe`: rotating the function moves the labelled points with
  it.
* {forward}`TauCeti.circleCosTwo_add_pi`: rotating the function by $`\pi` does not change it;
  {forward}`TauCeti.circleCosTwoMax_add_pi`, {forward}`TauCeti.circleCosTwoMin_add_pi`: it exchanges
  the labels.
* {forward}`TauCeti.coe_sub_pi_div_two_eq_circleCosTwoMin`,
  {forward}`TauCeti.coe_add_pi_div_two_eq_circleCosTwoMin`: the ends of the arc
  $`[r + j \pi - \pi / 2, r + j \pi + \pi / 2]` around a maximum are the minima $`q_{j + 1}` and
  $`q_j`.
* {forward}`TauCeti.circleCosTwoMaxCrit`, {forward}`TauCeti.circleCosTwoMinCrit`: the same points as
  elements of the set of critical points, the basis elements of the Morse complex;
  {forward}`TauCeti.circleCosTwoMaxCrit_ne_circleCosTwoMinCrit`: a maximum is never a minimum among
  them.
* {forward}`TauCeti.mvfderiv_circleCosTwo_coe`: its differential at the class of $`t` is
  multiplication by $`-2 \delta \sin (2 (t - r))`.
* {forward}`TauCeti.isMorse_circleCosTwo`: for $`\delta \ne 0` it is a Morse function.
* {forward}`TauCeti.mem_criticalPoints_circleCosTwo_iff_exists`: for $`\delta \ne 0` its critical
  points are the two maxima and the two minima;
  {forward}`TauCeti.exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit` states this for the
  critical points.
* {forward}`TauCeti.notMem_criticalPoints_circleCosTwo_of_eq_add_pi_div_four`: rotating the function
  by $`\pi / 4` gives a function with no critical point in common with it.
* {forward}`TauCeti.manifoldMorseIndex_circleCosTwoMax`,
  {forward}`TauCeti.manifoldMorseIndex_circleCosTwoMin`: for $`\delta > 0` the maxima have index
  $`1` and the minima index $`0`; likewise {forward}`TauCeti.manifoldMorseIndex_circleCosTwoMaxCrit`
  and {forward}`TauCeti.manifoldMorseIndex_circleCosTwoMinCrit` for the critical points.
* {forward}`TauCeti.exists_eq_circleCosTwoMax_of_manifoldMorseIndex_eq_one`,
  {forward}`TauCeti.exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero`: for $`\delta > 0`
  every critical point of index $`1` is one of the two maxima, and every critical point of index
  $`0` is one of the two minima.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1–4.2 (continuation maps).
-/

public section

open Set Filter Function Topology AddCircle
open scoped Manifold ContDiff Real

namespace TauCeti

local instance morseCircleTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The function $`\theta \mapsto \delta \cos (2 (\theta - r))` on the circle
$`\mathbb{R} / 2\pi\mathbb{Z}`, written with the real part of {name}`AddCircle.toCircle`. -/
noncomputable def circleCosTwo (δ r : ℝ) (θ : AddCircle (2 * π)) : ℝ :=
  δ * (toCircle (2 • (θ - (r : AddCircle (2 * π)))) : ℂ).re

/-- At the class of a real number {lean}`t`, the point $`2 (\theta - r)` of the circle is
$`\exp(2 (t - r) i)`. -/
private theorem toCircle_two_nsmul_coe_sub (t r : ℝ) :
    toCircle (2 • ((t : AddCircle (2 * π)) - (r : AddCircle (2 * π)))) =
      Circle.exp (2 * (t - r)) := by
  rw [← coe_sub, ← coe_nsmul, toCircle_apply_mk, nsmul_eq_mul, div_self Real.two_pi_pos.ne',
    one_mul, Nat.cast_ofNat]

/-- At the class of a real number {lean}`t`, the function is $`\delta \cos (2 (t - r))`. -/
@[simp]
theorem circleCosTwo_coe (δ r t : ℝ) :
    circleCosTwo δ r (t : AddCircle (2 * π)) = δ * Real.cos (2 * (t - r)) := by
  rw [circleCosTwo, toCircle_two_nsmul_coe_sub, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The maximum $`r + j \pi` of $`\theta \mapsto \delta \cos (2 (\theta - r))`, for $`\delta > 0`
and $`j \in \{0, 1\}`. -/
noncomputable def circleCosTwoMax (r : ℝ) (j : Fin 2) : AddCircle (2 * π) :=
  ((r + j * π : ℝ) : AddCircle (2 * π))

/-- The minimum $`r + \pi / 2 + j \pi` of $`\theta \mapsto \delta \cos (2 (\theta - r))`, for
$`\delta > 0` and $`j \in \{0, 1\}`. -/
noncomputable def circleCosTwoMin (r : ℝ) (j : Fin 2) : AddCircle (2 * π) :=
  ((r + π / 2 + j * π : ℝ) : AddCircle (2 * π))

/-- The maximum {lean}`circleCosTwoMax r j` is the class of $`r + j \pi`. -/
theorem circleCosTwoMax_def (r : ℝ) (j : Fin 2) :
    circleCosTwoMax r j = ((r + j * π : ℝ) : AddCircle (2 * π)) := by
  rw [circleCosTwoMax]

/-- The minimum {lean}`circleCosTwoMin r j` is the class of $`r + \pi / 2 + j \pi`. -/
theorem circleCosTwoMin_def (r : ℝ) (j : Fin 2) :
    circleCosTwoMin r j = ((r + π / 2 + j * π : ℝ) : AddCircle (2 * π)) := by
  rw [circleCosTwoMin]

/-- At the maxima, the point $`2 (\theta - r)` of the circle is $`1`. -/
private theorem toCircle_two_nsmul_circleCosTwoMax_sub (r : ℝ) (j : Fin 2) :
    (toCircle (2 • (circleCosTwoMax r j - (r : AddCircle (2 * π)))) : ℂ) = 1 := by
  rw [circleCosTwoMax_def, toCircle_two_nsmul_coe_sub,
    show 2 * (r + (j : ℝ) * π - r) = ((j : ℕ) : ℤ) * (2 * π) by push_cast; ring,
    Circle.exp_int_mul_two_pi, Circle.coe_one]

/-- At the minima, the point $`2 (\theta - r)` of the circle is $`-1`. -/
private theorem toCircle_two_nsmul_circleCosTwoMin_sub (r : ℝ) (j : Fin 2) :
    (toCircle (2 • (circleCosTwoMin r j - (r : AddCircle (2 * π)))) : ℂ) = -1 := by
  rw [circleCosTwoMin_def, toCircle_two_nsmul_coe_sub,
    show 2 * (r + π / 2 + (j : ℝ) * π - r) = π + ((j : ℕ) : ℤ) * (2 * π) by push_cast; ring,
    Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The value of $`\theta \mapsto \delta \cos (2 (\theta - r))` at the maxima is {lean}`δ`. -/
@[simp]
theorem circleCosTwo_circleCosTwoMax (δ r : ℝ) (j : Fin 2) :
    circleCosTwo δ r (circleCosTwoMax r j) = δ := by
  rw [circleCosTwo, toCircle_two_nsmul_circleCosTwoMax_sub, Complex.one_re, mul_one]

/-- The value of $`\theta \mapsto \delta \cos (2 (\theta - r))` at the minima is $`-\delta`. -/
@[simp]
theorem circleCosTwo_circleCosTwoMin (δ r : ℝ) (j : Fin 2) :
    circleCosTwo δ r (circleCosTwoMin r j) = -δ := by
  rw [circleCosTwo, toCircle_two_nsmul_circleCosTwoMin_sub, Complex.neg_re, Complex.one_re,
    mul_neg_one]

/-- A maximum is never a minimum: the function takes the values $`1` and $`-1` there for
$`\delta = 1`. -/
@[simp]
theorem circleCosTwoMax_ne_circleCosTwoMin (r : ℝ) (i j : Fin 2) :
    circleCosTwoMax r i ≠ circleCosTwoMin r j := fun h ↦ by
  have := circleCosTwo_circleCosTwoMin 1 r j
  rw [← h, circleCosTwo_circleCosTwoMax] at this
  norm_num at this

/-- A minimum is never a maximum. -/
@[simp]
theorem circleCosTwoMin_ne_circleCosTwoMax (r : ℝ) (i j : Fin 2) :
    circleCosTwoMin r i ≠ circleCosTwoMax r j :=
  (circleCosTwoMax_ne_circleCosTwoMin r j i).symm

/-- The angles {lean}`a` and $`a + \pi` are different points of the circle. -/
private theorem coe_add_pi_ne (a : ℝ) :
    ((a + π : ℝ) : AddCircle (2 * π)) ≠ (a : AddCircle (2 * π)) := by
  simpa using coe_add_half_period_ne Real.two_pi_pos.ne' a

/-- The two maxima are different. -/
theorem circleCosTwoMax_injective (r : ℝ) : Injective (circleCosTwoMax r) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact ((coe_add_pi_ne r) (by simpa [circleCosTwoMax_def] using hij.symm)).elim
  · exact ((coe_add_pi_ne r) (by simpa [circleCosTwoMax_def] using hij)).elim
  · rfl

/-- The two minima are different. -/
theorem circleCosTwoMin_injective (r : ℝ) : Injective (circleCosTwoMin r) := by
  -- The minima for `r` are the maxima for `r + π / 2`.
  have : circleCosTwoMin r = circleCosTwoMax (r + π / 2) :=
    funext fun j ↦ by rw [circleCosTwoMin_def, circleCosTwoMax_def]
  rw [this]
  exact circleCosTwoMax_injective (r + π / 2)

/-- The two maxima are equal only if their labels are. -/
@[simp]
theorem circleCosTwoMax_inj (r : ℝ) {i j : Fin 2} :
    circleCosTwoMax r i = circleCosTwoMax r j ↔ i = j :=
  (circleCosTwoMax_injective r).eq_iff

/-- The two minima are equal only if their labels are. -/
@[simp]
theorem circleCosTwoMin_inj (r : ℝ) {i j : Fin 2} :
    circleCosTwoMin r i = circleCosTwoMin r j ↔ i = j :=
  (circleCosTwoMin_injective r).eq_iff

/-- Every class $`r + j \pi` with $`j \in \mathbb{Z}` is one of the two maxima. -/
theorem exists_circleCosTwoMax_eq (r : ℝ) (m : ℤ) :
    ∃ j : Fin 2, circleCosTwoMax r j = ((r + m * π : ℝ) : AddCircle (2 * π)) := by
  have hm : (m : ℝ) = 2 * ((m / 2 : ℤ) : ℝ) + ((m % 2 : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod m 2).symm
  rcases Int.emod_two_eq_zero_or_one m with h | h <;> rw [h] at hm <;>
    [refine ⟨0, coe_eq_coe_iff_exists_zsmul.2 ⟨-(m / 2), ?_⟩⟩;
      refine ⟨1, coe_eq_coe_iff_exists_zsmul.2 ⟨-(m / 2), ?_⟩⟩] <;>
    · rw [zsmul_eq_mul, hm]
      push_cast [Fin.val_zero, Fin.val_one]
      ring

/-- Every class $`r + \pi / 2 + j \pi` with $`j \in \mathbb{Z}` is one of the two minima. -/
theorem exists_circleCosTwoMin_eq (r : ℝ) (m : ℤ) :
    ∃ j : Fin 2, circleCosTwoMin r j = ((r + π / 2 + m * π : ℝ) : AddCircle (2 * π)) := by
  obtain ⟨j, hj⟩ := exists_circleCosTwoMax_eq (r + π / 2) m
  exact ⟨j, by rw [circleCosTwoMin_def, ← hj, circleCosTwoMax_def]⟩

/-- The rotation of the maximum $`p_i(r_0)` by $`r_1 - r_0 - n \pi` is a maximum of $`f_{r_1}`. -/
theorem exists_circleCosTwoMax_eq_add (r₀ r₁ : ℝ) (n : ℤ) (i : Fin 2) :
    ∃ k, circleCosTwoMax r₁ k =
      circleCosTwoMax r₀ i + ((r₁ - r₀ - n * π : ℝ) : AddCircle (2 * π)) := by
  obtain ⟨k, hk⟩ := exists_circleCosTwoMax_eq r₁ ((i : ℕ) - n)
  refine ⟨k, ?_⟩
  rw [hk, circleCosTwoMax_def, ← coe_add]
  congr 1
  push_cast
  ring

/-- The rotation of the minimum $`q_i(r_0)` by $`r_1 - r_0 - n \pi` is a minimum of $`f_{r_1}`. -/
theorem exists_circleCosTwoMin_eq_add (r₀ r₁ : ℝ) (n : ℤ) (i : Fin 2) :
    ∃ k, circleCosTwoMin r₁ k =
      circleCosTwoMin r₀ i + ((r₁ - r₀ - n * π : ℝ) : AddCircle (2 * π)) := by
  obtain ⟨k, hk⟩ := exists_circleCosTwoMin_eq r₁ ((i : ℕ) - n)
  refine ⟨k, ?_⟩
  rw [hk, circleCosTwoMin_def, ← coe_add]
  congr 1
  push_cast
  ring

/-- Rotating the function by $`\pi` does not change it, since $`\cos` has period $`2 \pi`. -/
theorem circleCosTwo_add_pi (δ r : ℝ) : circleCosTwo δ (r + π) = circleCosTwo δ r := by
  funext θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [circleCosTwo_coe, circleCosTwo_coe,
    show 2 * (t - (r + π)) = 2 * (t - r) - 2 * π by ring, Real.cos_sub_two_pi]

/-- Rotating $`\delta \cos (2 \theta)` by {lean}`r` gives $`\delta \cos (2 (\theta - r))`. -/
theorem circleCosTwo_zero_apply_sub (δ r : ℝ) (θ : AddCircle (2 * π)) :
    circleCosTwo δ 0 (θ - r) = circleCosTwo δ r θ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [← AddCircle.coe_sub, circleCosTwo_coe, circleCosTwo_coe, sub_zero]

/-- Rotating the function by {lean}`c` moves its maxima by {lean}`c`, keeping their labels. -/
theorem circleCosTwoMax_add_coe (r c : ℝ) (j : Fin 2) :
    circleCosTwoMax r j + (c : AddCircle (2 * π)) = circleCosTwoMax (r + c) j := by
  rw [circleCosTwoMax_def, circleCosTwoMax_def, ← coe_add, add_right_comm]

/-- Rotating the function by $`-c` moves its maxima by $`-c`, keeping their labels. -/
theorem circleCosTwoMax_sub_coe (r c : ℝ) (j : Fin 2) :
    circleCosTwoMax r j - (c : AddCircle (2 * π)) = circleCosTwoMax (r - c) j := by
  rw [sub_eq_add_neg, ← coe_neg, circleCosTwoMax_add_coe, sub_eq_add_neg]

/-- Rotating the function by {lean}`c` moves its minima by {lean}`c`, keeping their labels. -/
theorem circleCosTwoMin_add_coe (r c : ℝ) (j : Fin 2) :
    circleCosTwoMin r j + (c : AddCircle (2 * π)) = circleCosTwoMin (r + c) j := by
  rw [circleCosTwoMin_def, circleCosTwoMin_def, ← coe_add]
  congr 1
  ring

/-- Rotating the function by $`\pi` exchanges the labels of its maxima: the maximum
$`r + \pi + j \pi` is $`r + (j + 1) \pi`. -/
@[simp]
theorem circleCosTwoMax_add_pi (r : ℝ) (j : Fin 2) :
    circleCosTwoMax (r + π) j = circleCosTwoMax r (j + 1) := by
  rw [circleCosTwoMax_def, circleCosTwoMax_def]
  fin_cases j
  · norm_num
  · exact coe_eq_coe_iff_exists_zsmul.2 ⟨1, by push_cast [Fin.val_zero, Fin.val_one]; ring⟩

/-- Rotating the function by $`\pi` exchanges the labels of its minima: the minimum
$`r + \pi + \pi / 2 + j \pi` is $`r + \pi / 2 + (j + 1) \pi`. -/
@[simp]
theorem circleCosTwoMin_add_pi (r : ℝ) (j : Fin 2) :
    circleCosTwoMin (r + π) j = circleCosTwoMin r (j + 1) := by
  rw [circleCosTwoMin_def, circleCosTwoMin_def, add_right_comm r π,
    ← circleCosTwoMax_def, ← circleCosTwoMax_def, circleCosTwoMax_add_pi]

/-- The left end $`r + j \pi - \pi / 2` of the arc of length $`\pi` around the maximum
$`p_j = r + j \pi` is the minimum $`q_{j + 1}`. -/
theorem coe_sub_pi_div_two_eq_circleCosTwoMin (r : ℝ) (j : Fin 2) :
    ((r + j * π - π / 2 : ℝ) : AddCircle (2 * π)) = circleCosTwoMin r (j + 1) := by
  rw [circleCosTwoMin_def, eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff]
  fin_cases j
  · exact ⟨1, by simp; ring⟩
  · exact ⟨0, by simp; ring⟩

/-- The right end $`r + j \pi + \pi / 2` of the arc of length $`\pi` around the maximum
$`p_j = r + j \pi` is the minimum $`q_j`. -/
theorem coe_add_pi_div_two_eq_circleCosTwoMin (r : ℝ) (j : Fin 2) :
    ((r + j * π + π / 2 : ℝ) : AddCircle (2 * π)) = circleCosTwoMin r j := by
  rw [circleCosTwoMin_def]
  congr 1
  ring

/-! ### The function in charts -/

/-- *The function in the preferred charts.* Near the image of {lean}`x` in its preferred chart, the
coordinate expression of $`\theta \mapsto \delta \cos (2 (\theta - r))` is
$`y \mapsto \delta \cos (2 (y - r))`. -/
theorem circleCosTwo_comp_extChartAt_symm_eventuallyEq (δ r : ℝ) (x : AddCircle (2 * π)) :
    circleCosTwo δ r ∘ (extChartAt 𝓘(ℝ) x).symm
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ) x x)] fun y ↦ δ * Real.cos (2 * (y - r)) := by
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ)) x] with y hy
  rw [comp_apply, AddCircle.extChartAt_symm_apply x hy, circleCosTwo_coe]

/-- The derivative of $`y \mapsto \delta \cos (2 (y - r))` is
$`y \mapsto -2 \delta \sin (2 (y - r))`. -/
private theorem hasDerivAt_cos_two (δ r y : ℝ) :
    HasDerivAt (fun y ↦ δ * Real.cos (2 * (y - r))) (-(2 * δ) * Real.sin (2 * (y - r))) y := by
  exact ((((hasDerivAt_id y).sub_const r).const_mul 2).cos.const_mul δ).congr_deriv
    (by simp only [id]; ring)

/-- The derivative of $`y \mapsto -2 \delta \sin (2 (y - r))` is
$`y \mapsto -4 \delta \cos (2 (y - r))`. -/
private theorem hasDerivAt_sin_two (δ r y : ℝ) :
    HasDerivAt (fun y ↦ -(2 * δ) * Real.sin (2 * (y - r))) (-(4 * δ) * Real.cos (2 * (y - r)))
      y := by
  exact ((((hasDerivAt_id y).sub_const r).const_mul 2).sin.const_mul (-(2 * δ))).congr_deriv
    (by simp only [id]; ring)

private theorem deriv_cos_two (δ r : ℝ) :
    deriv (fun y ↦ δ * Real.cos (2 * (y - r))) = fun y ↦ -(2 * δ) * Real.sin (2 * (y - r)) :=
  funext fun y ↦ (hasDerivAt_cos_two δ r y).deriv

private theorem iteratedDeriv_two_cos_two (δ r y : ℝ) :
    iteratedDeriv 2 (fun y ↦ δ * Real.cos (2 * (y - r))) y = -(4 * δ) * Real.cos (2 * (y - r)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_cos_two]
  exact (hasDerivAt_sin_two δ r y).deriv

/-- The function $`\theta \mapsto \delta \cos (2 (\theta - r))` is smooth. -/
theorem contMDiff_circleCosTwo (δ r : ℝ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (circleCosTwo δ r) := fun x ↦
  contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.2 <|
    ContDiffAt.congr_of_eventuallyEq (by fun_prop)
      (circleCosTwo_comp_extChartAt_symm_eventuallyEq δ r x)

/-- The function $`\theta \mapsto \delta \cos (2 (\theta - r))` on the circle
$`\mathbb{R} / 2\pi\mathbb{Z}`, bundled as a smooth function. -/
noncomputable def circleCosTwoSmooth (δ r : ℝ) : C^∞⟮𝓘(ℝ), AddCircle (2 * π); ℝ⟯ :=
  ⟨circleCosTwo δ r, contMDiff_circleCosTwo δ r⟩

/-- The bundled smooth function {lean}`TauCeti.circleCosTwoSmooth δ r` is
$`\theta \mapsto \delta \cos (2 (\theta - r))`. -/
@[simp]
theorem coe_circleCosTwoSmooth (δ r : ℝ) : ⇑(circleCosTwoSmooth δ r) = circleCosTwo δ r :=
  (rfl)

/-- *The differential of $`\theta \mapsto \delta \cos (2 (\theta - r))`.* At the class of {lean}`t`,
the tangent line of the circle being read as $`\mathbb{R}` through the local real lifts, it is
multiplication by $`-2 \delta \sin (2 (t - r))`. -/
theorem mvfderiv_circleCosTwo_coe (δ r t : ℝ) :
    mvfderiv 𝓘(ℝ) (circleCosTwo δ r) (t : AddCircle (2 * π)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (-(2 * δ) * Real.sin (2 * (t - r))) :=
  AddCircle.mvfderiv_eq_smulRight_of_hasDerivAt <| by
    simpa only [Function.comp_def, circleCosTwo_coe] using hasDerivAt_cos_two δ r t

/-- At a point {lean}`x` of the circle with lift {lean}`y`, the angle $`2 (y - r)` has the sine and
cosine of the class of $`2 (\theta - r)`; these do not depend on the lift. -/
private theorem sin_two_eq_of_coe_eq {x : AddCircle (2 * π)} {y : ℝ}
    (hy : (y : AddCircle (2 * π)) = x) (r : ℝ) :
    Real.sin (2 * (y - r)) = (toCircle (2 • (x - (r : AddCircle (2 * π)))) : ℂ).im := by
  rw [← hy, toCircle_two_nsmul_coe_sub, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

private theorem cos_two_eq_of_coe_eq {x : AddCircle (2 * π)} {y : ℝ}
    (hy : (y : AddCircle (2 * π)) = x) (r : ℝ) :
    Real.cos (2 * (y - r)) = (toCircle (2 • (x - (r : AddCircle (2 * π)))) : ℂ).re := by
  rw [← hy, toCircle_two_nsmul_coe_sub, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- A point is critical for $`\theta \mapsto \delta \cos (2 (\theta - r))` exactly when
$`\delta \sin (2 (\theta - r))` vanishes there. -/
private theorem mem_criticalPoints_circleCosTwo_iff_mul (δ r : ℝ) {x : AddCircle (2 * π)} :
    x ∈ criticalPoints 𝓘(ℝ) (circleCosTwo δ r) ↔
      δ * (toCircle (2 • (x - (r : AddCircle (2 * π)))) : ℂ).im = 0 := by
  rw [mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero,
    (circleCosTwo_comp_extChartAt_symm_eventuallyEq δ r x).fderiv_eq,
    (hasDerivAt_cos_two δ r _).hasFDerivAt.fderiv,
    ← sin_two_eq_of_coe_eq (coe_extChartAt_self x) r]
  have h0 (v : ℝ) : ContinuousLinearMap.toSpanSingleton ℝ v = 0 ↔ v = 0 :=
    ⟨fun h ↦ by simpa using congrArg (· 1) h, fun h ↦ by simp [h]⟩
  rw [h0]
  exact ⟨fun h ↦ by linear_combination (-1 / 2 : ℝ) * h, fun h ↦ by linear_combination -2 * h⟩

/-- *The critical points* of $`\theta \mapsto \delta \cos (2 (\theta - r))`, for $`\delta \ne 0`,
are the angles with $`\sin (2 (\theta - r)) = 0`. -/
theorem mem_criticalPoints_circleCosTwo_iff {δ : ℝ} (hδ : δ ≠ 0) (r : ℝ) {x : AddCircle (2 * π)} :
    x ∈ criticalPoints 𝓘(ℝ) (circleCosTwo δ r) ↔
      (toCircle (2 • (x - (r : AddCircle (2 * π)))) : ℂ).im = 0 := by
  rw [mem_criticalPoints_circleCosTwo_iff_mul, mul_eq_zero, or_iff_right hδ]

/-- *The function $`\theta \mapsto \delta \cos (2 (\theta - r))` is a Morse function* for
$`\delta \ne 0`: at its critical points the cosine of $`2 (\theta - r)` is $`\pm1`, so the second
derivative $`-4 \delta \cos (2 (\theta - r))` does not vanish. -/
theorem isMorse_circleCosTwo {δ : ℝ} (hδ : δ ≠ 0) (r : ℝ) : IsMorse 𝓘(ℝ) (circleCosTwo δ r) := by
  refine isMorse_iff.2 ⟨contMDiff_circleCosTwo δ r, fun x hx ↦ ?_⟩
  have hcrit := (mem_criticalPoints_circleCosTwo_iff hδ r).1
    (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.2 hx)
  rw [isManifoldNondegenerateCriticalPoint_iff]
  refine IsNondegenerateCriticalPoint.congr_of_eventuallyEq ?_
    (circleCosTwo_comp_extChartAt_symm_eventuallyEq δ r x).symm
  rw [isNondegenerateCriticalPoint_real_iff (by fun_prop), (hasDerivAt_cos_two δ r _).deriv,
    iteratedDeriv_two_cos_two, sin_two_eq_of_coe_eq (coe_extChartAt_self x) r, hcrit, mul_zero]
  refine ⟨rfl, mul_ne_zero (by simpa using hδ) fun hcos ↦ ?_⟩
  -- The sine and the cosine of `2 (θ - r)` cannot vanish together.
  have := Real.sin_sq_add_cos_sq (2 * (extChartAt 𝓘(ℝ) x x - r))
  rw [sin_two_eq_of_coe_eq (coe_extChartAt_self x) r, hcrit, hcos] at this
  norm_num at this

/-- The Morse index of $`\theta \mapsto \delta \cos (2 (\theta - r))` at {lean}`x` is the Morse
index of $`y \mapsto \delta \cos (2 (y - r))` at the chart coordinate of {lean}`x`. -/
private theorem manifoldMorseIndex_circleCosTwo_of_lift (δ r : ℝ) (x : AddCircle (2 * π)) :
    manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x =
      morseIndex (fun y ↦ δ * Real.cos (2 * (y - r))) (extChartAt 𝓘(ℝ) x x) := by
  rw [manifoldMorseIndex_def,
    morseIndex_congr_of_eventuallyEq (circleCosTwo_comp_extChartAt_symm_eventuallyEq δ r x)]

/-- The maxima $`r + j \pi` are critical points. -/
theorem circleCosTwoMax_mem_criticalPoints (δ r : ℝ) (j : Fin 2) :
    circleCosTwoMax r j ∈ criticalPoints 𝓘(ℝ) (circleCosTwo δ r) := by
  rw [mem_criticalPoints_circleCosTwo_iff_mul, toCircle_two_nsmul_circleCosTwoMax_sub,
    Complex.one_im, mul_zero]

/-- The minima $`r + \pi / 2 + j \pi` are critical points. -/
theorem circleCosTwoMin_mem_criticalPoints (δ r : ℝ) (j : Fin 2) :
    circleCosTwoMin r j ∈ criticalPoints 𝓘(ℝ) (circleCosTwo δ r) := by
  rw [mem_criticalPoints_circleCosTwo_iff_mul, toCircle_two_nsmul_circleCosTwoMin_sub,
    Complex.neg_im, Complex.one_im, neg_zero, mul_zero]

/-- The maximum $`r + j \pi` as a critical point of $`\theta \mapsto \delta \cos (2 (\theta - r))`.
-/
noncomputable def circleCosTwoMaxCrit (δ r : ℝ) (j : Fin 2) :
    criticalPoints 𝓘(ℝ) (circleCosTwo δ r) :=
  ⟨circleCosTwoMax r j, circleCosTwoMax_mem_criticalPoints δ r j⟩

/-- The minimum $`r + \pi / 2 + j \pi` as a critical point of
$`\theta \mapsto \delta \cos (2 (\theta - r))`. -/
noncomputable def circleCosTwoMinCrit (δ r : ℝ) (j : Fin 2) :
    criticalPoints 𝓘(ℝ) (circleCosTwo δ r) :=
  ⟨circleCosTwoMin r j, circleCosTwoMin_mem_criticalPoints δ r j⟩

/-- The critical point {lean}`circleCosTwoMaxCrit δ r j` is the angle {lean}`circleCosTwoMax r j`.
-/
@[simp]
theorem coe_circleCosTwoMaxCrit (δ r : ℝ) (j : Fin 2) :
    (circleCosTwoMaxCrit δ r j : AddCircle (2 * π)) = circleCosTwoMax r j := by
  rw [circleCosTwoMaxCrit]

/-- The critical point {lean}`circleCosTwoMinCrit δ r j` is the angle {lean}`circleCosTwoMin r j`.
-/
@[simp]
theorem coe_circleCosTwoMinCrit (δ r : ℝ) (j : Fin 2) :
    (circleCosTwoMinCrit δ r j : AddCircle (2 * π)) = circleCosTwoMin r j := by
  rw [circleCosTwoMinCrit]

/-- The two maxima are equal as critical points only if their labels are. -/
@[simp]
theorem circleCosTwoMaxCrit_inj (δ r : ℝ) {i j : Fin 2} :
    circleCosTwoMaxCrit δ r i = circleCosTwoMaxCrit δ r j ↔ i = j := by
  rw [Subtype.ext_iff, coe_circleCosTwoMaxCrit, coe_circleCosTwoMaxCrit, circleCosTwoMax_inj]

/-- The two minima are equal as critical points only if their labels are. -/
@[simp]
theorem circleCosTwoMinCrit_inj (δ r : ℝ) {i j : Fin 2} :
    circleCosTwoMinCrit δ r i = circleCosTwoMinCrit δ r j ↔ i = j := by
  rw [Subtype.ext_iff, coe_circleCosTwoMinCrit, coe_circleCosTwoMinCrit, circleCosTwoMin_inj]

/-- A maximum is never a minimum as a critical point. -/
@[simp]
theorem circleCosTwoMaxCrit_ne_circleCosTwoMinCrit (δ r : ℝ) (i j : Fin 2) :
    circleCosTwoMaxCrit δ r i ≠ circleCosTwoMinCrit δ r j := by
  rw [Ne, Subtype.ext_iff, coe_circleCosTwoMaxCrit, coe_circleCosTwoMinCrit]
  exact circleCosTwoMax_ne_circleCosTwoMin r i j

/-- A minimum is never a maximum as a critical point. -/
@[simp]
theorem circleCosTwoMinCrit_ne_circleCosTwoMaxCrit (δ r : ℝ) (i j : Fin 2) :
    circleCosTwoMinCrit δ r i ≠ circleCosTwoMaxCrit δ r j :=
  (circleCosTwoMaxCrit_ne_circleCosTwoMinCrit δ r j i).symm

/-- *The labelled critical points.* For $`\delta \ne 0`, the critical points of
$`\theta \mapsto \delta \cos (2 (\theta - r))` are the maxima $`r + j \pi` and the minima
$`r + \pi / 2 + j \pi`: if $`\sin (2 (\theta - r)) = 0`, then $`2 (\theta - r)` is a multiple
$`k \pi`, and the residue of $`k` modulo $`4` gives the label. -/
theorem mem_criticalPoints_circleCosTwo_iff_exists {δ : ℝ} (hδ : δ ≠ 0) (r : ℝ)
    {x : AddCircle (2 * π)} :
    x ∈ criticalPoints 𝓘(ℝ) (circleCosTwo δ r) ↔
      ∃ j, x = circleCosTwoMax r j ∨ x = circleCosTwoMin r j := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · set y := extChartAt 𝓘(ℝ) x x
    have hy : (y : AddCircle (2 * π)) = x := coe_extChartAt_self x
    have hsin : Real.sin (2 * (y - r)) = 0 := by
      rw [sin_two_eq_of_coe_eq hy r]
      exact (mem_criticalPoints_circleCosTwo_iff hδ r).1 hx
    have hlift (a : ℝ) (n : ℤ) (h : y = a + n * (2 * π)) : x = (a : AddCircle (2 * π)) := by
      rw [← hy, h, coe_add_int_mul_period]
    -- Write `2 (y - r) = k π` with `k = 4 n + l` and `l ∈ {0, 1, 2, 3}`.
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k <;> obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' m <;>
      push_cast at hk
    · refine ⟨0, Or.inl (hlift _ n ?_)⟩
      simp only [Fin.val_zero, Nat.cast_zero]
      linear_combination -hk / 2
    · refine ⟨1, Or.inl (hlift _ n ?_)⟩
      simp only [Fin.val_one, Nat.cast_one]
      linear_combination -hk / 2
    · refine ⟨0, Or.inr (hlift _ n ?_)⟩
      simp only [Fin.val_zero, Nat.cast_zero]
      linear_combination -hk / 2
    · refine ⟨1, Or.inr (hlift _ n ?_)⟩
      simp only [Fin.val_one, Nat.cast_one]
      linear_combination -hk / 2
  · rintro ⟨j, rfl | rfl⟩
    · exact circleCosTwoMax_mem_criticalPoints δ r j
    · exact circleCosTwoMin_mem_criticalPoints δ r j

/-- For $`\delta \ne 0`, every critical point of $`\theta \mapsto \delta \cos (2 (\theta - r))` is
one of the labelled maxima {forward_lean}`circleCosTwoMaxCrit δ r j` or minima
{forward_lean}`circleCosTwoMinCrit δ r j`. -/
theorem exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit {δ : ℝ} (hδ : δ ≠ 0) (r : ℝ)
    (p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)) :
    ∃ j, p = circleCosTwoMaxCrit δ r j ∨ p = circleCosTwoMinCrit δ r j := by
  obtain ⟨j, h | h⟩ := (mem_criticalPoints_circleCosTwo_iff_exists hδ r).1 p.property
  · exact ⟨j, Or.inl (Subtype.ext h)⟩
  · exact ⟨j, Or.inr (Subtype.ext h)⟩

/-- *Rotating by $`\pi / 4` moves the critical points off each other.* For $`\delta, \delta' \ne 0`
and $`r' = r + \pi / 4`, the critical points of $`\theta \mapsto \delta \cos (2 (\theta - r))` are
zeros of $`\theta \mapsto \delta' \cos (2 (\theta - r'))`, which takes the values $`\pm\delta'` at
its own critical points; so the two functions have no common critical point. -/
theorem notMem_criticalPoints_circleCosTwo_of_eq_add_pi_div_four {δ δ' r r' : ℝ} (hδ : δ ≠ 0)
    (hδ' : δ' ≠ 0) (hr : r' = r + π / 4) {x : AddCircle (2 * π)}
    (hx : x ∈ criticalPoints 𝓘(ℝ) (circleCosTwo δ r)) :
    x ∉ criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') := by
  subst hr
  have key (t : ℝ) (n : ℕ) (ht : 2 * (t - r) = n * π) :
      circleCosTwo δ' (r + π / 4) (t : AddCircle (2 * π)) = 0 := by
    rw [circleCosTwo_coe, show 2 * (t - (r + π / 4)) = n * π - π / 2 by linarith,
      Real.cos_sub_pi_div_two, Real.sin_nat_mul_pi, mul_zero]
  have h0 : circleCosTwo δ' (r + π / 4) x = 0 := by
    obtain ⟨j, rfl | rfl⟩ := (mem_criticalPoints_circleCosTwo_iff_exists hδ r).1 hx
    · rw [circleCosTwoMax_def]
      exact key _ (2 * j) (by push_cast; ring)
    · rw [circleCosTwoMin_def]
      exact key _ (2 * j + 1) (by push_cast; ring)
  intro hx'
  obtain ⟨j, rfl | rfl⟩ := (mem_criticalPoints_circleCosTwo_iff_exists hδ' (r + π / 4)).1 hx'
  · rw [circleCosTwo_circleCosTwoMax] at h0
    exact hδ' h0
  · rw [circleCosTwo_circleCosTwoMin, neg_eq_zero] at h0
    exact hδ' h0

/-- *The maxima have Morse index $`1`.* -/
theorem manifoldMorseIndex_circleCosTwoMax {δ : ℝ} (hδ : 0 < δ) (r : ℝ) (j : Fin 2) :
    manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) (circleCosTwoMax r j) = 1 := by
  rw [manifoldMorseIndex_circleCosTwo_of_lift]
  refine morseIndex_real_of_neg ?_
  rw [iteratedDeriv_two_cos_two, cos_two_eq_of_coe_eq (coe_extChartAt_self _) r,
    toCircle_two_nsmul_circleCosTwoMax_sub, Complex.one_re, mul_one]
  linarith

/-- *The minima have Morse index $`0`.* -/
theorem manifoldMorseIndex_circleCosTwoMin {δ : ℝ} (hδ : 0 < δ) (r : ℝ) (j : Fin 2) :
    manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) (circleCosTwoMin r j) = 0 := by
  rw [manifoldMorseIndex_circleCosTwo_of_lift]
  refine morseIndex_real_of_pos ?_
  rw [iteratedDeriv_two_cos_two, cos_two_eq_of_coe_eq (coe_extChartAt_self _) r,
    toCircle_two_nsmul_circleCosTwoMin_sub, Complex.neg_re, Complex.one_re]
  linarith

/-- *The maxima have Morse index $`1`*, as critical points. -/
theorem manifoldMorseIndex_circleCosTwoMaxCrit {δ : ℝ} (hδ : 0 < δ) (r : ℝ) (j : Fin 2) :
    manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) (circleCosTwoMaxCrit δ r j) = 1 := by
  rw [coe_circleCosTwoMaxCrit, manifoldMorseIndex_circleCosTwoMax hδ]

/-- *The minima have Morse index $`0`*, as critical points. -/
theorem manifoldMorseIndex_circleCosTwoMinCrit {δ : ℝ} (hδ : 0 < δ) (r : ℝ) (j : Fin 2) :
    manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) (circleCosTwoMinCrit δ r j) = 0 := by
  rw [coe_circleCosTwoMinCrit, manifoldMorseIndex_circleCosTwoMin hδ]

/-- *The critical points of index $`1` are the two maxima*, for $`\delta > 0`: the minima have
index $`0`. -/
theorem exists_eq_circleCosTwoMax_of_manifoldMorseIndex_eq_one {δ : ℝ} (hδ : 0 < δ) (r : ℝ)
    {x : AddCircle (2 * π)} (hx : x ∈ criticalPoints 𝓘(ℝ) (circleCosTwo δ r))
    (hind : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x = 1) :
    ∃ j, x = circleCosTwoMax r j := by
  obtain ⟨j, rfl | rfl⟩ := (mem_criticalPoints_circleCosTwo_iff_exists hδ.ne' r).1 hx
  · exact ⟨j, rfl⟩
  · rw [manifoldMorseIndex_circleCosTwoMin hδ] at hind
    exact absurd hind zero_ne_one

/-- *The critical points of index $`0` are the two minima*, for $`\delta > 0`: the maxima have
index $`1`. -/
theorem exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero {δ : ℝ} (hδ : 0 < δ) (r : ℝ)
    {x : AddCircle (2 * π)} (hx : x ∈ criticalPoints 𝓘(ℝ) (circleCosTwo δ r))
    (hind : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x = 0) :
    ∃ j, x = circleCosTwoMin r j := by
  obtain ⟨j, rfl | rfl⟩ := (mem_criticalPoints_circleCosTwo_iff_exists hδ.ne' r).1 hx
  · rw [manifoldMorseIndex_circleCosTwoMax hδ] at hind
    exact absurd hind one_ne_zero
  · exact ⟨j, rfl⟩

end TauCeti
