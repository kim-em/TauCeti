/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.Calculus.Morse.ShearedTorus
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle
import scripts.DocRoles

set_option doc.verso true

/-!
# Standard profiles for the sheared torus

The sheared metric $`g = h(\theta)\, d\theta^2 + (d\varphi - a(\theta)\, d\theta)^2` on the torus
with angular coordinates $`(\theta, \varphi)` ({name}`TauCeti.shearedTorusMetric`) depends on two
profiles: the coefficient $`h > 0` of $`d\theta^2` and the shear $`a`. This file constructs explicit
smooth $`2\pi`-periodic profiles for which $`g` is standard near the two critical circles of the
Morse–Bott function $`f = \cos \theta`, the maximum circle $`C_1 = \{\theta = 0\}` and the minimum
circle $`C_0 = \{\theta = \pi\}`, and for which the shear rotates the trajectories crossing the
upper semicircle by a prescribed angle $`A`.

* *The shear* {forward_lean}`TauCeti.shearedTorusShear A` is the bump
  {lean}`fun θ : ℝ ↦ expNegInvGlue (Real.sin θ - 1/2)`, normalized so that $`\int_0^\pi a = A`
  ({forward}`TauCeti.integral_shearedTorusShear`). It is smooth, $`2\pi`-periodic and, for $`A > 0`,
  positive exactly where $`\sin \theta > 1/2` ({forward}`TauCeti.shearedTorusShear_pos_iff`), that
  is on $`(\pi/6, 5\pi/6)` modulo $`2\pi`. So it vanishes on the lower semicircle and wherever
  $`|\cos \theta| \ge 9/10`, a neighbourhood of both critical circles.
* *The coefficient* {forward}`TauCeti.shearedTorusCoeff` interpolates, through a smooth cutoff in
  $`\cos \theta`, between $`\cos^2 (\theta/2) / 2` where $`\cos \theta \ge 9/10` and
  $`\sin^2 (\theta/2) / 2` where $`\cos \theta \le -9/10`. It is smooth, $`2\pi`-periodic, even and
  positive ({forward}`TauCeti.shearedTorusCoeff_pos`); by
  {name}`TauCeti.det_toMatrix_shearedTorusMetric` it is the Gram determinant of $`g` in the
  coordinates $`(\theta, \varphi)`.
* *Signed Morse coordinates.* Near $`C_1` the coordinate $`x = \sqrt{2} \sin (\theta/2)`
  ({forward}`TauCeti.shearedTorusMaxCoord`) writes $`f = 1 - x^2`, and near $`C_0` the coordinate
  $`y = \sqrt{2} \cos (\theta/2)` ({forward}`TauCeti.shearedTorusMinCoord`) writes $`f = y^2 - 1`.
  Where $`\cos \theta \ge 9/10` and $`a \theta = 0`, the metric for the coefficient
  {forward}`TauCeti.shearedTorusCoeff` is the Euclidean metric $`dx^2 + d\varphi^2`
  ({forward}`TauCeti.shearedTorusMetric_shearedTorusCoeff_of_le_cos`), and the negative gradient of
  $`f` is the linear field $`2 x \partial_x`
  ({forward}`TauCeti.shearedTorusField_shearedTorusCoeff_of_le_cos`); along its trajectories
  $`x(t) = e^{2t} x(0)` ({forward}`TauCeti.shearedTorusMaxCoord_eq_exp_mul_of_hasDerivAt`).
  Symmetrically, where $`\cos \theta \le -9/10` the metric is $`dy^2 + d\varphi^2` and the field is
  $`-2 y \partial_y`, with $`y(t) = e^{-2t} y(0)`. Since the shear vanishes there, $`\varphi` stays
  constant ({name}`TauCeti.snd_eq_of_hasDerivAt_shearedTorusField`). These are the normal forms
  $`f = 1 - x^2` and $`f = -1 + y^2` with the Euclidean metric, in which the local negative flow
  fixes the point of the critical circle and is linear on the normal line.
* *The endpoint maps.* For these profiles a trajectory leaving the maximum circle at angle $`c`
  through the upper semicircle arrives at $`(\pi, c + A)`
  ({forward (full := TauCeti.tendsto_atTop_of_hasDerivAt_shearedTorusField_shearedTorusShear_of_mem_Ioo_zero_pi)}`tendsto_atTop_of_hasDerivAt_shearedTorusField_shearedTorusShear_of_mem_Ioo_zero_pi`,
  in the namespace TauCeti), while one through the lower semicircle arrives at $`(-\pi, c)`, the
  same point of $`C_0` as $`(\pi, c)`
  ({forward (full := TauCeti.tendsto_atTop_of_hasDerivAt_shearedTorusField_shearedTorusShear_of_mem_Ioo_neg_pi_zero)}`tendsto_atTop_of_hasDerivAt_shearedTorusField_shearedTorusShear_of_mem_Ioo_neg_pi_zero`).
  The two endpoint maps are the rotation $`R_A` and the identity, whose difference is the Bott
  trajectory correspondence of the sheared torus.

## Main declarations

* {forward}`TauCeti.shearedTorusShear`: the shear profile, with
  {forward}`TauCeti.integral_shearedTorusShear`.
* {forward}`TauCeti.shearedTorusCoeff`: the coefficient of $`d\theta^2`, with
  {forward}`TauCeti.shearedTorusCoeff_pos`, {forward}`TauCeti.shearedTorusCoeff_of_le_cos` and
  {forward}`TauCeti.shearedTorusCoeff_of_cos_le`.
* {forward}`TauCeti.shearedTorusMaxCoord`, {forward}`TauCeti.shearedTorusMinCoord`: the signed Morse
  coordinates.
* {forward}`TauCeti.shearedTorusMetric_shearedTorusCoeff_of_le_cos`,
  {forward}`TauCeti.shearedTorusMetric_shearedTorusCoeff_of_cos_le`: the metric is Euclidean in
  them.
* {forward}`TauCeti.shearedTorusField_shearedTorusCoeff_of_le_cos`,
  {forward}`TauCeti.shearedTorusField_shearedTorusCoeff_of_cos_le`: the negative gradient is linear
  in them.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (Morse–Bott homology via trajectory correspondences
  between critical submanifolds).
-/

public section

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

namespace TauCeti

/-! ### The shear profile -/

/-- The bump {lean}`fun θ : ℝ ↦ expNegInvGlue (Real.sin θ - 1/2)` is continuous. -/
private theorem continuous_shearBump : Continuous fun θ ↦ expNegInvGlue (sin θ - 2⁻¹) :=
  (expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_sin.sub continuous_const)

/-- The bump {lean}`fun θ : ℝ ↦ expNegInvGlue (Real.sin θ - 1/2)` has positive integral over
$`[0, \pi]`. -/
private theorem integral_shearBump_pos : 0 < ∫ θ in (0 : ℝ)..π, expNegInvGlue (sin θ - 2⁻¹) :=
  calc (0 : ℝ) < ∫ θ in (π / 6)..(5 * π / 6), expNegInvGlue (sin θ - 2⁻¹) :=
        intervalIntegral.intervalIntegral_pos_of_pos_on
          (continuous_shearBump.intervalIntegrable _ _)
          (fun _ hθ ↦ expNegInvGlue.pos_of_pos (sub_pos.2 (two_inv_lt_sin_of_mem_Ioo hθ)))
          (by linarith [pi_pos])
    _ ≤ ∫ θ in (0 : ℝ)..π, expNegInvGlue (sin θ - 2⁻¹) :=
        intervalIntegral.integral_mono_interval (by positivity) (by linarith [pi_pos])
          (by linarith [pi_pos]) (MeasureTheory.ae_of_all _ fun _ ↦ expNegInvGlue.nonneg _)
          (continuous_shearBump.intervalIntegrable _ _)

/-- The shear profile with total twist {lean}`A` over the upper semicircle: the bump
{lean}`expNegInvGlue (sin θ - 1/2)`, supported where {lean}`sin θ ≥ 1/2`, normalized to have
integral {lean}`A` over $`[0, \pi]`. -/
def shearedTorusShear (A θ : ℝ) : ℝ :=
  A * (expNegInvGlue (sin θ - 2⁻¹) / ∫ s in (0 : ℝ)..π, expNegInvGlue (sin s - 2⁻¹))

/-- The value of the shear profile: the normalized bump {lean}`expNegInvGlue (sin θ - 1/2)`. -/
theorem shearedTorusShear_apply (A θ : ℝ) : shearedTorusShear A θ =
    A * (expNegInvGlue (sin θ - 2⁻¹) / ∫ s in (0 : ℝ)..π, expNegInvGlue (sin s - 2⁻¹)) := by
  rw [shearedTorusShear]

/-- The shear profile is smooth. -/
theorem contDiff_shearedTorusShear (A : ℝ) : ContDiff ℝ ∞ (shearedTorusShear A) :=
  contDiff_const.mul ((expNegInvGlue.contDiff.comp (contDiff_sin.sub contDiff_const)).div_const _)

/-- The shear profile is $`2\pi`-periodic. -/
theorem periodic_shearedTorusShear (A : ℝ) : Periodic (shearedTorusShear A) (2 * π) :=
  fun θ ↦ by simp [shearedTorusShear]

/-- The shear profile with a nonnegative twist is nonnegative. -/
theorem shearedTorusShear_nonneg {A : ℝ} (hA : 0 ≤ A) (θ : ℝ) : 0 ≤ shearedTorusShear A θ :=
  mul_nonneg hA (div_nonneg (expNegInvGlue.nonneg _) integral_shearBump_pos.le)

/-- The shear profile vanishes where {lean}`sin θ ≤ 1/2`. -/
theorem shearedTorusShear_eq_zero_of_sin_le {A θ : ℝ} (hθ : sin θ ≤ 2⁻¹) :
    shearedTorusShear A θ = 0 := by
  rw [shearedTorusShear, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hθ), zero_div, mul_zero]

/-- *The support of the shear profile.* For a positive twist, the shear profile is positive
exactly where {lean}`sin θ > 1/2`, that is on $`(\pi/6, 5\pi/6)` modulo $`2\pi`. -/
theorem shearedTorusShear_pos_iff {A : ℝ} (hA : 0 < A) {θ : ℝ} :
    0 < shearedTorusShear A θ ↔ 2⁻¹ < sin θ := by
  refine ⟨fun h ↦ not_le.1 fun hθ ↦ h.ne' (shearedTorusShear_eq_zero_of_sin_le hθ), fun hθ ↦ ?_⟩
  exact mul_pos hA (div_pos (expNegInvGlue.pos_of_pos (sub_pos.2 hθ)) integral_shearBump_pos)

/-- The shear profile vanishes on the lower semicircle $`[-\pi, 0]`. -/
theorem eqOn_shearedTorusShear_Icc_neg_pi_zero (A : ℝ) :
    EqOn (shearedTorusShear A) 0 (Icc (-π) 0) := fun _ hθ ↦
  shearedTorusShear_eq_zero_of_sin_le
    ((sin_nonpos_of_nonpos_of_neg_pi_le hθ.2 hθ.1).trans (by norm_num))

/-- The shear profile vanishes where {lean}`|cos θ| ≥ 9/10`, a neighbourhood of the two critical
circles $`\theta = 0` and $`\theta = \pi`. -/
theorem shearedTorusShear_eq_zero_of_le_abs_cos {A θ : ℝ} (hθ : 9 / 10 ≤ |cos θ|) :
    shearedTorusShear A θ = 0 := by
  refine shearedTorusShear_eq_zero_of_sin_le (not_lt.1 fun hs ↦ ?_)
  have hc : (9 / 10) ^ 2 ≤ cos θ ^ 2 := by
    rw [← sq_abs (cos θ)]
    exact pow_le_pow_left₀ (by norm_num) hθ 2
  nlinarith [sin_sq_add_cos_sq θ]

/-- *The twist of the shear profile.* The integral of the shear profile over the upper
semicircle $`[0, \pi]` is {lean}`A`. -/
@[simp]
theorem integral_shearedTorusShear (A : ℝ) : ∫ θ in (0 : ℝ)..π, shearedTorusShear A θ = A := by
  simp only [shearedTorusShear, intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    div_self integral_shearBump_pos.ne', mul_one]

/-! ### The coefficient of $`d\theta^2` -/

/-- The cutoff $`\operatorname{smoothTransition}((c + 9/10) \cdot 5/9)` in $`c = \cos \theta`: it is
$`0` where {lean}`cos θ ≤ -9/10` and $`1` where {lean}`cos θ ≥ 9/10`. -/
private def coeffCutoff (θ : ℝ) : ℝ := smoothTransition ((cos θ + 9 / 10) * (5 / 9))

private theorem coeffCutoff_of_le_cos {θ : ℝ} (hθ : 9 / 10 ≤ cos θ) : coeffCutoff θ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

private theorem coeffCutoff_of_cos_le {θ : ℝ} (hθ : cos θ ≤ -(9 / 10)) : coeffCutoff θ = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith)

/-- The coefficient of $`d\theta^2` of the standard sheared metric: the interpolation
$`((1 + \cos \theta) \chi + (1 - \cos \theta) (1 - \chi)) / 4` for a smooth cutoff $`\chi` of
{lean}`cos θ` which is $`1` where {lean}`cos θ ≥ 9/10` and $`0` where {lean}`cos θ ≤ -9/10`. There
it is $`\cos^2 (\theta/2) / 2` and $`\sin^2 (\theta/2) / 2` respectively
({forward}`TauCeti.shearedTorusCoeff_of_le_cos`, {forward}`TauCeti.shearedTorusCoeff_of_cos_le`),
which make the sheared metric Euclidean in the signed Morse coordinates of the two critical circles
of {lean}`cos θ`. -/
def shearedTorusCoeff (θ : ℝ) : ℝ :=
  ((1 + cos θ) * coeffCutoff θ + (1 - cos θ) * (1 - coeffCutoff θ)) / 4

/-- The value of the coefficient: the interpolation through the cutoff
$`\operatorname{smoothTransition}((\cos \theta + 9/10) \cdot 5/9)`, which is $`1` where
{lean}`cos θ ≥ 9/10` and $`0` where {lean}`cos θ ≤ -9/10`. -/
theorem shearedTorusCoeff_apply (θ : ℝ) : shearedTorusCoeff θ =
    ((1 + cos θ) * smoothTransition ((cos θ + 9 / 10) * (5 / 9)) +
      (1 - cos θ) * (1 - smoothTransition ((cos θ + 9 / 10) * (5 / 9)))) / 4 := by
  rw [shearedTorusCoeff, coeffCutoff]

/-- The coefficient is a smooth function of $`\cos \theta`. -/
private theorem shearedTorusCoeff_eq_comp_cos :
    shearedTorusCoeff = (fun c ↦ ((1 + c) * smoothTransition ((c + 9 / 10) * (5 / 9)) +
      (1 - c) * (1 - smoothTransition ((c + 9 / 10) * (5 / 9)))) / 4) ∘ cos :=
  rfl

/-- The coefficient is smooth. -/
theorem contDiff_shearedTorusCoeff : ContDiff ℝ ∞ shearedTorusCoeff := by
  rw [shearedTorusCoeff_eq_comp_cos]
  refine ContDiff.comp ?_ contDiff_cos
  have hχ : ContDiff ℝ ∞ fun c : ℝ ↦ smoothTransition ((c + 9 / 10) * (5 / 9)) :=
    smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).mul contDiff_const)
  exact (((contDiff_const.add contDiff_id).mul hχ).add
    ((contDiff_const.sub contDiff_id).mul (contDiff_const.sub hχ))).div_const _

/-- The coefficient is $`2\pi`-periodic. -/
theorem periodic_shearedTorusCoeff : Periodic shearedTorusCoeff (2 * π) :=
  fun θ ↦ by simp [shearedTorusCoeff, coeffCutoff]

/-- The coefficient is even. -/
theorem even_shearedTorusCoeff : shearedTorusCoeff.Even :=
  fun θ ↦ by simp [shearedTorusCoeff, coeffCutoff]

/-- *Positivity of the coefficient.* The coefficient is positive, so the sheared metric for it is
a Riemannian metric ({name}`TauCeti.shearedTorusMetric_self_pos`). -/
theorem shearedTorusCoeff_pos (θ : ℝ) : 0 < shearedTorusCoeff θ := by
  -- A convex combination of `1 + cos θ ≥ 0` and `1 - cos θ ≥ 0`; the cutoff is `1` where the
  -- second vanishes and `0` where the first does.
  have h0 := smoothTransition.nonneg ((cos θ + 9 / 10) * (5 / 9))
  have h1 := smoothTransition.le_one ((cos θ + 9 / 10) * (5 / 9))
  have hc₀ := neg_one_le_cos θ
  have hc₁ := cos_le_one θ
  unfold shearedTorusCoeff
  rcases eq_or_lt_of_le hc₁ with h | h
  · rw [coeffCutoff_of_le_cos (by linarith), h]
    norm_num
  rcases eq_or_lt_of_le hc₀ with h' | h'
  · rw [coeffCutoff_of_cos_le (by linarith), ← h']
    norm_num
  unfold coeffCutoff
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + cos θ) h0,
    mul_nonneg (by linarith : 0 ≤ 1 - cos θ) (sub_nonneg.2 h1)]

/-- Near the maximum circle, where {lean}`cos θ ≥ 9/10`, the coefficient is
$`\cos^2 (\theta/2) / 2`. -/
theorem shearedTorusCoeff_of_le_cos {θ : ℝ} (hθ : 9 / 10 ≤ cos θ) :
    shearedTorusCoeff θ = cos (θ / 2) ^ 2 / 2 := by
  rw [shearedTorusCoeff, coeffCutoff_of_le_cos hθ, cos_half_sq]
  ring

/-- Near the minimum circle, where {lean}`cos θ ≤ -9/10`, the coefficient is
$`\sin^2 (\theta/2) / 2`. -/
theorem shearedTorusCoeff_of_cos_le {θ : ℝ} (hθ : cos θ ≤ -(9 / 10)) :
    shearedTorusCoeff θ = sin (θ / 2) ^ 2 / 2 := by
  rw [shearedTorusCoeff, coeffCutoff_of_cos_le hθ, sin_half_sq]
  ring

/-! ### Signed Morse coordinates near the critical circles -/

/-- The signed Morse coordinate $`x = \sqrt{2} \sin (\theta/2)` near the maximum circle
$`\theta = 0`, in which $`\cos \theta = 1 - x^2`
({forward}`TauCeti.cos_eq_one_sub_shearedTorusMaxCoord_sq`). -/
def shearedTorusMaxCoord (θ : ℝ) : ℝ := √2 * sin (θ / 2)

/-- The signed Morse coordinate $`y = \sqrt{2} \cos (\theta/2)` near the minimum circle
$`\theta = \pi`, in which $`\cos \theta = y^2 - 1`
({forward}`TauCeti.cos_eq_shearedTorusMinCoord_sq_sub_one`). -/
def shearedTorusMinCoord (θ : ℝ) : ℝ := √2 * cos (θ / 2)

/-- The value of the coordinate $`x` near the maximum circle. -/
theorem shearedTorusMaxCoord_apply (θ : ℝ) : shearedTorusMaxCoord θ = √2 * sin (θ / 2) := by
  rw [shearedTorusMaxCoord]

/-- The value of the coordinate $`y` near the minimum circle. -/
theorem shearedTorusMinCoord_apply (θ : ℝ) : shearedTorusMinCoord θ = √2 * cos (θ / 2) := by
  rw [shearedTorusMinCoord]

/-- $`\sqrt{2}^2 = 2`. -/
private theorem sqrt_two_sq : √2 ^ 2 = 2 :=
  sq_sqrt zero_le_two

/-- $`(x / \sqrt{2})^2 = x^2 / 2`. -/
private theorem div_sqrt_two_sq (x : ℝ) : (x / √2) ^ 2 = x ^ 2 / 2 := by
  rw [div_pow, sqrt_two_sq]

/-- Near the maximum circle, $`\cos \theta = 1 - x^2`. -/
theorem cos_eq_one_sub_shearedTorusMaxCoord_sq (θ : ℝ) :
    cos θ = 1 - shearedTorusMaxCoord θ ^ 2 := by
  rw [shearedTorusMaxCoord, mul_pow, sqrt_two_sq, sin_half_sq]
  ring

/-- Near the minimum circle, $`\cos \theta = y^2 - 1`. -/
theorem cos_eq_shearedTorusMinCoord_sq_sub_one (θ : ℝ) :
    cos θ = shearedTorusMinCoord θ ^ 2 - 1 := by
  rw [shearedTorusMinCoord, mul_pow, sqrt_two_sq, cos_half_sq]
  ring

/-- The derivative of the coordinate $`x = \sqrt{2} \sin (\theta/2)` is {lean}`cos (θ/2) / √2`. -/
theorem hasDerivAt_shearedTorusMaxCoord (θ : ℝ) :
    HasDerivAt shearedTorusMaxCoord (cos (θ / 2) / √2) θ := by
  have h := (((hasDerivAt_id' θ).div_const 2).sin).const_mul √2
  rwa [show √2 * (cos (θ / 2) * (1 / 2)) = cos (θ / 2) / √2 by
    rw [eq_div_iff (sqrt_ne_zero'.2 two_pos)]; linear_combination cos (θ / 2) / 2 * sqrt_two_sq]
    at h

/-- The derivative of the coordinate $`y = \sqrt{2} \cos (\theta/2)` is
$`-\sin (\theta/2) / \sqrt{2}`. -/
theorem hasDerivAt_shearedTorusMinCoord (θ : ℝ) :
    HasDerivAt shearedTorusMinCoord (-(sin (θ / 2) / √2)) θ := by
  have h := (((hasDerivAt_id' θ).div_const 2).cos).const_mul √2
  rwa [show √2 * (-sin (θ / 2) * (1 / 2)) = -(sin (θ / 2) / √2) by
    rw [neg_div', eq_div_iff (sqrt_ne_zero'.2 two_pos)]
    linear_combination -sin (θ / 2) / 2 * sqrt_two_sq] at h

/-- The coordinate $`x` is strictly increasing on $`[-\pi, \pi]`, so it is a coordinate on the
neighbourhood $`(-\pi, \pi)` of the maximum circle. -/
theorem strictMonoOn_shearedTorusMaxCoord : StrictMonoOn shearedTorusMaxCoord (Icc (-π) π) :=
  fun _ hx _ hy hxy ↦ mul_lt_mul_of_pos_left
    (strictMonoOn_sin ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith))
    (sqrt_pos.2 two_pos)

/-- The coordinate $`y` is strictly decreasing on $`[0, 2\pi]`, so it is a coordinate on the
neighbourhood $`(0, 2\pi)` of the minimum circle. -/
theorem strictAntiOn_shearedTorusMinCoord : StrictAntiOn shearedTorusMinCoord (Icc 0 (2 * π)) :=
  fun _ hx _ hy hxy ↦ mul_lt_mul_of_pos_left
    (strictAntiOn_cos ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith))
    (sqrt_pos.2 two_pos)

/-- Where {lean}`cos θ ≥ 9/10`, {lean}`cos (θ/2) ≠ 0`. -/
private theorem cos_half_ne_zero_of_le_cos {θ : ℝ} (hθ : 9 / 10 ≤ cos θ) : cos (θ / 2) ≠ 0 := by
  intro h
  have := cos_half_sq θ
  rw [h, zero_pow two_ne_zero] at this
  linarith

/-- Where {lean}`cos θ ≤ -9/10`, {lean}`sin (θ/2) ≠ 0`. -/
private theorem sin_half_ne_zero_of_cos_le {θ : ℝ} (hθ : cos θ ≤ -(9 / 10)) :
    sin (θ / 2) ≠ 0 := by
  intro h
  have := sin_half_sq θ
  rw [h, zero_pow two_ne_zero] at this
  linarith

variable {a : ℝ → ℝ}

/-- *The metric is Euclidean near the maximum circle.* Where {lean}`cos θ ≥ 9/10` and the shear
vanishes, the sheared metric for the coefficient {name}`TauCeti.shearedTorusCoeff` is
$`dx^2 + d\varphi^2` in the signed Morse coordinate $`x = \sqrt{2} \sin (\theta/2)`, whose
differential is $`\cos (\theta/2) / \sqrt{2}\, d\theta`. -/
theorem shearedTorusMetric_shearedTorusCoeff_of_le_cos {θ : ℝ} (hθ : 9 / 10 ≤ cos θ)
    (ha : a θ = 0) (v w : ℝ × ℝ) :
    shearedTorusMetric shearedTorusCoeff a θ v w =
      cos (θ / 2) / √2 * v.1 * (cos (θ / 2) / √2 * w.1) + v.2 * w.2 := by
  rw [shearedTorusMetric_apply, shearedTorusCoeff_of_le_cos hθ, ha]
  linear_combination -(v.1 * w.1) * div_sqrt_two_sq (cos (θ / 2))

/-- *The metric is Euclidean near the minimum circle.* Where {lean}`cos θ ≤ -9/10` and the shear
vanishes, the sheared metric for the coefficient {name}`TauCeti.shearedTorusCoeff` is
$`dy^2 + d\varphi^2` in the signed Morse coordinate $`y = \sqrt{2} \cos (\theta/2)`, whose
differential is $`-\sin (\theta/2) / \sqrt{2}\, d\theta`. -/
theorem shearedTorusMetric_shearedTorusCoeff_of_cos_le {θ : ℝ} (hθ : cos θ ≤ -(9 / 10))
    (ha : a θ = 0) (v w : ℝ × ℝ) :
    shearedTorusMetric shearedTorusCoeff a θ v w =
      -(sin (θ / 2) / √2) * v.1 * (-(sin (θ / 2) / √2) * w.1) + v.2 * w.2 := by
  rw [shearedTorusMetric_apply, shearedTorusCoeff_of_cos_le hθ, ha]
  linear_combination -(v.1 * w.1) * div_sqrt_two_sq (sin (θ / 2))

/-- Where {lean}`cos θ ≥ 9/10`, the {lean}`θ`-component of the negative gradient, read in the
coordinate $`x`, is $`2 x`. -/
private theorem mul_shearedTorusField_fst_of_le_cos {θ : ℝ} (hθ : 9 / 10 ≤ cos θ) (p : ℝ × ℝ)
    (hp : p.1 = θ) :
    cos (θ / 2) / √2 * (shearedTorusField shearedTorusCoeff a p).1 =
      2 * shearedTorusMaxCoord θ := by
  have hc := cos_half_ne_zero_of_le_cos hθ
  rw [shearedTorusField_apply, hp, shearedTorusCoeff_of_le_cos hθ, shearedTorusMaxCoord,
    show sin θ = sin (2 * (θ / 2)) by ring_nf, sin_two_mul]
  field_simp
  linear_combination -sin (θ / 2) * sqrt_two_sq

/-- Where {lean}`cos θ ≤ -9/10`, the {lean}`θ`-component of the negative gradient, read in the
coordinate $`y`, is $`-2 y`. -/
private theorem mul_shearedTorusField_fst_of_cos_le {θ : ℝ} (hθ : cos θ ≤ -(9 / 10))
    (p : ℝ × ℝ) (hp : p.1 = θ) :
    -(sin (θ / 2) / √2) * (shearedTorusField shearedTorusCoeff a p).1 =
      -(2 * shearedTorusMinCoord θ) := by
  have hs := sin_half_ne_zero_of_cos_le hθ
  rw [shearedTorusField_apply, hp, shearedTorusCoeff_of_cos_le hθ, shearedTorusMinCoord,
    show sin θ = sin (2 * (θ / 2)) by ring_nf, sin_two_mul]
  field_simp
  linear_combination cos (θ / 2) * sqrt_two_sq

/-- *The negative gradient is linear near the maximum circle.* Where {lean}`cos θ ≥ 9/10` and the
shear vanishes, the negative gradient of {lean}`cos θ` for the coefficient
{name}`TauCeti.shearedTorusCoeff`, read in the coordinates $`(x, \varphi)`, is the linear field
$`2 x \partial_x` of the normal form $`f = 1 - x^2`.
-/
theorem shearedTorusField_shearedTorusCoeff_of_le_cos {θ : ℝ} (hθ : 9 / 10 ≤ cos θ)
    (ha : a θ = 0) (φ : ℝ) :
    (cos (θ / 2) / √2 * (shearedTorusField shearedTorusCoeff a (θ, φ)).1,
      (shearedTorusField shearedTorusCoeff a (θ, φ)).2) = (2 * shearedTorusMaxCoord θ, 0) := by
  rw [mul_shearedTorusField_fst_of_le_cos hθ _ rfl, shearedTorusField_apply, ha, zero_mul]

/-- *The negative gradient is linear near the minimum circle.* Where {lean}`cos θ ≤ -9/10` and the
shear vanishes, the negative gradient of {lean}`cos θ` for the coefficient
{name}`TauCeti.shearedTorusCoeff`, read in the coordinates $`(y, \varphi)`, is the linear field
$`-2 y \partial_y` of the normal form $`f = -1 + y^2`. -/
theorem shearedTorusField_shearedTorusCoeff_of_cos_le {θ : ℝ} (hθ : cos θ ≤ -(9 / 10))
    (ha : a θ = 0) (φ : ℝ) :
    (-(sin (θ / 2) / √2) * (shearedTorusField shearedTorusCoeff a (θ, φ)).1,
      (shearedTorusField shearedTorusCoeff a (θ, φ)).2) = (-(2 * shearedTorusMinCoord θ), 0) := by
  rw [mul_shearedTorusField_fst_of_cos_le hθ _ rfl, shearedTorusField_apply, ha, zero_mul]

variable {γ : ℝ → ℝ × ℝ}

/-- *The linear flow near the maximum circle.* If an integral curve of the negative gradient for the
coefficient {name}`TauCeti.shearedTorusCoeff` stays where $`\cos \theta \ge 9/10` between the times
$`0` and {lean}`t`, then its coordinate $`x` is multiplied by $`e^{2t}`. -/
theorem shearedTorusMaxCoord_eq_exp_mul_of_hasDerivAt
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField shearedTorusCoeff a (γ t)) t) {t : ℝ}
    (hθ : ∀ s ∈ uIcc 0 t, 9 / 10 ≤ cos (γ s).1) :
    shearedTorusMaxCoord (γ t).1 = exp (2 * t) * shearedTorusMaxCoord (γ 0).1 := by
  have h := eq_exp_smul_of_hasDerivWithinAt_smul (v := fun s ↦ shearedTorusMaxCoord (γ s).1)
    (c := 2) (s := 0) (t := t) fun s hs ↦ by
    have hd := (hasDerivAt_shearedTorusMaxCoord (γ s).1).comp s
      (hasDerivAt_fst_of_hasDerivAt_shearedTorusField hγ s)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    rw [smul_eq_mul]
    simpa only [shearedTorusField_apply] using
      mul_shearedTorusField_fst_of_le_cos (a := a) (hθ s hs) (γ s) rfl
  rwa [sub_zero, smul_eq_mul] at h

/-- *The linear flow near the minimum circle.* If an integral curve of the negative gradient for the
coefficient {name}`TauCeti.shearedTorusCoeff` stays where $`\cos \theta \le -9/10` between the times
$`0` and {lean}`t`, then its coordinate $`y` is multiplied by $`e^{-2t}`. -/
theorem shearedTorusMinCoord_eq_exp_neg_mul_of_hasDerivAt
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField shearedTorusCoeff a (γ t)) t) {t : ℝ}
    (hθ : ∀ s ∈ uIcc 0 t, cos (γ s).1 ≤ -(9 / 10)) :
    shearedTorusMinCoord (γ t).1 = exp (-2 * t) * shearedTorusMinCoord (γ 0).1 := by
  have h := eq_exp_smul_of_hasDerivWithinAt_smul (v := fun s ↦ shearedTorusMinCoord (γ s).1)
    (c := -2) (s := 0) (t := t) fun s hs ↦ by
    have hd := (hasDerivAt_shearedTorusMinCoord (γ s).1).comp s
      (hasDerivAt_fst_of_hasDerivAt_shearedTorusField hγ s)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    rw [smul_eq_mul, neg_mul (2 : ℝ)]
    simpa only [shearedTorusField_apply] using
      mul_shearedTorusField_fst_of_cos_le (a := a) (hθ s hs) (γ s) rfl
  rwa [sub_zero, smul_eq_mul] at h

/-! ### The endpoint maps of the two families of trajectories -/

section Endpoints

variable {A c : ℝ} (hγ : ∀ t, HasDerivAt γ (shearedTorusField shearedTorusCoeff
  (shearedTorusShear A) (γ t)) t)
include hγ

/-- *The upper family is rotated by {lean}`A`.* For the standard profiles, a trajectory through the
upper semicircle leaving the maximum circle at $`(0, c)` arrives at $`(\pi, c + A)` on the minimum
circle. -/
theorem tendsto_atTop_of_hasDerivAt_shearedTorusField_shearedTorusShear_of_mem_Ioo_zero_pi
    (h0 : (γ 0).1 ∈ Ioo 0 π) (hc : Tendsto γ atBot (𝓝 (0, c))) :
    Tendsto γ atTop (𝓝 (π, c + A)) := by
  have hh := contDiff_shearedTorusCoeff.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)
  have ha := (contDiff_shearedTorusShear A).continuous
  have hsrc := tendsto_nhds_unique hc
    (tendsto_atBot_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi hh
      periodic_shearedTorusCoeff shearedTorusCoeff_pos ha hγ h0)
  rw [show c = _ from congrArg Prod.snd hsrc]
  simpa using tendsto_atTop_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi hh
    periodic_shearedTorusCoeff shearedTorusCoeff_pos ha hγ h0

/-- *The lower family is not rotated.* For the standard profiles, a trajectory through the lower
semicircle leaving the maximum circle at $`(0, c)` arrives at $`(-\pi, c)`, the same point of the
minimum circle as $`(\pi, c)`. -/
theorem tendsto_atTop_of_hasDerivAt_shearedTorusField_shearedTorusShear_of_mem_Ioo_neg_pi_zero
    (h0 : (γ 0).1 ∈ Ioo (-π) 0) (hc : Tendsto γ atBot (𝓝 (0, c))) :
    Tendsto γ atTop (𝓝 (-π, c)) := by
  have hh := contDiff_shearedTorusCoeff.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)
  have ha := (contDiff_shearedTorusShear A).continuous
  have hsrc := tendsto_nhds_unique hc
    (tendsto_atBot_of_hasDerivAt_shearedTorusField_of_mem_Ioo_neg_pi_zero hh
      periodic_shearedTorusCoeff shearedTorusCoeff_pos ha hγ h0)
  rw [show c = _ from congrArg Prod.snd hsrc]
  exact tendsto_atTop_of_hasDerivAt_shearedTorusField_of_mem_Ioo_neg_pi_zero_of_eqOn hh
    periodic_shearedTorusCoeff shearedTorusCoeff_pos ha hγ
    (eqOn_shearedTorusShear_Icc_neg_pi_zero A) h0

end Endpoints

end TauCeti
