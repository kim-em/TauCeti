/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Principal complex powers on a sector

This file records pointwise facts about symmetric angular sectors and principal complex powers. A
closed symmetric sector can be described by a continuous inequality, and the principal $`\beta`-th
root maps the open sector of opening $`\beta\pi` to the right half-plane. Recovering a point from
its principal root is {name}`TauCeti.cpow_inv_cpow_of_arg_mem_Ioc`.

## Main results

* {forward}`TauCeti.arg_mem_Icc_iff_norm_mul_cos_le_re` characterizes a closed symmetric sector
  without referring to the discontinuous argument function on the target side.
* {forward}`TauCeti.cpow_inv_re_pos_of_arg_mem_sector` maps an open sector into the right
  half-plane.
* {forward}`TauCeti.arg_mem_Icc_of_arg_mem_sector` passes the closed-sector condition on the open
  upper part of a set to its closed upper part by continuity.
* {forward}`TauCeti.im_I_mul_cpow_inv_eq_zero` sends the boundary rays of a sector to the real axis
  under the power coordinate $`I \cdot w^{1 / \beta}`.
* {forward}`TauCeti.cos_mul_norm_rpow_le_re_exp_mul_cpow` is the cone inequality
  $`\cos \delta \|z\|^y \le \operatorname{Re} (\exp (-\varphi i) z^y)` when the phase
  $`\arg z \cdot y` lies within $`\delta \le \pi` of $`\varphi`;
  {forward}`TauCeti.cos_mul_norm_le_re_exp_mul_cpow`, {forward}`TauCeti.cos_mul_norm_le_re_cpow` and
  {forward}`TauCeti.cos_mul_norm_rpow_le_re_cpow` are its special cases.
* {forward}`TauCeti.cos_mul_norm_le_re_exp_mul_cpow` bounds $`z^{\beta}` on the closed upper
  half-plane below by a cone inequality, for $`0 \le \beta \le 2`.
* {forward}`TauCeti.cos_mul_norm_le_re_cpow` is the same cone inequality on the closed right
  half-plane.
* {forward}`TauCeti.cos_mul_pi_div_two_pos`: the cone constant $`\cos(\beta(\pi) / 2)` is positive
  for $`0 \le \beta < 1`.
* {forward}`TauCeti.cos_mul_norm_rpow_le_re_cpow` bounds the real part of $`z^y` below by
  $`\cos (y \pi) \|z\|^y` on the whole plane, for $`|y| \le 1`.
* {forward}`TauCeti.mul_exp_mul_I_cpow_of_arg_eq`: $`(z e^{i\varphi})^s = e^{i\varphi s} z^s` when
  the principal phase of $`z e^{i\varphi}` is $`\arg z + \varphi`.
* {forward}`TauCeti.neg_cpow_of_arg_nonpos`, {forward}`TauCeti.neg_cpow_of_arg_pos`:
  $`(-z)^s = e^{\pm i\pi s} z^s`, with the upper sign for $`\arg z \le 0` and the lower sign for
  $`0 < \arg z`.
* {forward}`TauCeti.eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I`: the principal phase
  of $`z e^{m\pi i}` is $`\arg z + m\pi` only for $`m = 0`, for $`m = 1` with $`z \ne 0` and
  $`\arg z \le 0`, and for $`m = -1` with $`0 < \arg z`; in the last two cases $`z e^{m\pi i} = -z`.
* {forward}`Complex.norm_one_add_cpow_le_of_abs_arg_le`: on the sector $`|\arg u| \le \pi - \delta`
  the power $`(1 + u)^c` grows at most like $`(1 + \|u\|)^{\max(0, \operatorname{Re} c)}`.
-/

public section

open Complex Set

namespace TauCeti

/-- A complex number lies in the closed sector of half-opening $`a \le \pi` around the positive real
axis exactly when {lean}`‖z‖ * Real.cos a ≤ z.re`. The right-hand side is continuous in {lean}`z`,
so this characterization passes to limits, unlike the argument itself. For $`a = \pi / 2` this
specializes to {name}`Complex.abs_arg_le_pi_div_two_iff`. -/
theorem arg_mem_Icc_iff_norm_mul_cos_le_re {z : ℂ} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi) :
    z.arg ∈ Icc (-a) a ↔ ‖z‖ * Real.cos a ≤ z.re := by
  rw [mem_Icc, ← abs_le]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [ha.1]
  rw [← norm_mul_cos_arg z, ← Real.cos_abs z.arg, mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz),
    Real.strictAntiOn_cos.le_iff_ge ha ⟨abs_nonneg _, abs_arg_le_pi z⟩]

/-- The principal inverse power maps the sector of opening $`\beta\pi` into the open right
half-plane. -/
theorem cpow_inv_re_pos_of_arg_mem_sector {z : ℂ} {β : ℝ} (hz : z ≠ 0)
    (harg : z.arg ∈ Ioo (-(Real.pi * β / 2)) (Real.pi * β / 2)) :
    0 < (z ^ ((β⁻¹ : ℝ) : ℂ)).re := by
  -- a nonempty sector has positive opening
  have hβ : 0 < β := by
    by_contra hb
    nlinarith [harg.1.trans harg.2, mul_nonneg Real.pi_pos.le (neg_nonneg.2 (not_lt.1 hb))]
  rw [cpow_ofReal_re, ← div_eq_mul_inv]
  refine mul_pos (by positivity) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · rw [lt_div_iff₀ hβ]
    linarith [harg.1]
  · rw [div_lt_iff₀ hβ]
    linarith [harg.2]

/-- A sector of opening $`\beta \cdot \pi` with $`\beta < 2` has half-opening less than $`\pi`. -/
theorem pi_mul_div_two_lt_pi {β : ℝ} (hβ : β < 2) :
    β * Real.pi / 2 < Real.pi := by
  nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hβ)]

/-- The closed upper part stays in the closed sector of half-opening {lean}`a`: the closed-sector
argument condition on the open upper part passes to its closure by continuity of {lean}`f`. -/
theorem arg_mem_Icc_of_arg_mem_sector {Ω : Set ℂ} {f : ℂ → ℂ} {a : ℝ}
    (hΩopen : IsOpen Ω) (ha : a ∈ Icc (0 : ℝ) Real.pi)
    (hfcont : ContinuousOn f (Ω ∩ {z : ℂ | 0 ≤ z.im}))
    (hsector_open : ∀ z ∈ Ω ∩ {z : ℂ | 0 < z.im}, (f z).arg ∈ Icc (-a) a)
    {z : ℂ} (hz : z ∈ Ω ∩ {z : ℂ | 0 ≤ z.im}) :
    (f z).arg ∈ Icc (-a) a := by
  have hzclosure : z ∈ closure (Ω ∩ {y : ℂ | 0 < y.im}) := by
    apply hΩopen.inter_closure
    exact ⟨hz.1, by simpa only [Complex.closure_setOfPred_lt_im, mem_ofPred_eq] using hz.2⟩
  have hqcont : ContinuousWithinAt f (Ω ∩ {y : ℂ | 0 < y.im}) z :=
    (hfcont z hz).mono fun y hy => ⟨hy.1, by simpa only [mem_ofPred_eq] using hy.2.le⟩
  have htarget : IsClosed {q : ℂ | ‖q‖ * Real.cos a ≤ q.re} :=
    isClosed_le (continuous_norm.mul continuous_const) Complex.continuous_re
  apply (arg_mem_Icc_iff_norm_mul_cos_le_re ha).2
  have hmem : f z ∈ closure {q : ℂ | ‖q‖ * Real.cos a ≤ q.re} := by
    apply hqcont.mem_closure hzclosure
    intro y hy
    exact (arg_mem_Icc_iff_norm_mul_cos_le_re ha).1 (hsector_open y hy)
  simpa only [htarget.closure_eq, mem_ofPred_eq] using hmem

/-- A point {lean}`w` that is zero or whose argument has absolute value $`\beta \cdot \pi / 2` goes
to the real axis under the power coordinate $`I \cdot w^{1 / \beta}`: the boundary rays of the
sector of opening $`\beta \cdot \pi` become the real axis. -/
theorem im_I_mul_cpow_inv_eq_zero {w : ℂ} {β : ℝ} (hβ : 0 < β)
    (hw : w ≠ 0 → |w.arg| = β * Real.pi / 2) :
    (Complex.I * w ^ ((β⁻¹ : ℝ) : ℂ)).im = 0 := by
  by_cases hw0 : w = 0
  · simp [hw0, ofReal_ne_zero.mpr hβ.ne']
  · have heq : |w.arg * β⁻¹| = Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hβ), hw hw0]
      field_simp [hβ.ne']
    simp only [I_mul_im, cpow_ofReal_re]
    rw [← Real.cos_abs, heq, Real.cos_pi_div_two, mul_zero]

/-- For $`0 \le \beta < 1`, the cone constant $`\cos(\beta(\pi) / 2)` is positive. -/
theorem cos_mul_pi_div_two_pos {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    0 < Real.cos (β * Real.pi / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- *Cone bound for a rotated real power.* If the phase {lean}`arg z * y` of the cosine formula for
the real part of $`z^y` lies within $`\delta \le \pi` of {lean}`φ`, then $`z^y`, rotated by
$`\exp(-\varphi(i))`, has real part at least {lean}`cos δ` times $`\|z\|^y`. -/
theorem cos_mul_norm_rpow_le_re_exp_mul_cpow {z : ℂ} {y φ δ : ℝ} (h : |arg z * y - φ| ≤ δ)
    (hδ : δ ≤ Real.pi) :
    Real.cos δ * ‖z‖ ^ y ≤ (exp ((-φ : ℝ) * Complex.I) * z ^ (y : ℂ)).re := by
  have hre : (exp ((-φ : ℝ) * Complex.I) * z ^ (y : ℂ)).re =
      ‖z‖ ^ y * Real.cos (arg z * y - φ) := by
    simp only [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, cpow_ofReal_re, cpow_ofReal_im,
      Real.cos_neg, Real.sin_neg, Real.cos_sub]
    ring
  rw [hre, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg z) y)
  rw [← Real.cos_abs (arg z * y - φ)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hδ h

/-- In the closed right half-plane with $`0 \le \beta \le 2`, the power $`z^{\beta}` lies in the
cone of real part at least $`\cos(\beta(\pi) / 2)` times the norm. -/
theorem cos_mul_norm_le_re_cpow {z : ℂ} {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2) (hz : 0 ≤ z.re) :
    Real.cos (β * Real.pi / 2) * ‖z ^ (β : ℂ)‖ ≤ (z ^ (β : ℂ)).re := by
  have harg : |z.arg| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.mpr hz
  have h := cos_mul_norm_rpow_le_re_exp_mul_cpow (z := z) (y := β) (φ := 0)
    (δ := β * Real.pi / 2) (by
      rw [sub_zero, abs_mul, abs_of_nonneg hβ]
      nlinarith) (by nlinarith [Real.pi_pos])
  simpa [norm_cpow_real] using h

/-- In the closed upper half-plane with $`0 \le \beta \le 2`, the power $`z^{\beta}`, rotated by
$`\exp (-(\beta \pi / 2) i)`, lies in the cone of real part at least $`\cos(\beta(\pi) / 2)` times
the norm. -/
theorem cos_mul_norm_le_re_exp_mul_cpow {z : ℂ} {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2)
    (hz : 0 ≤ z.im) :
    Real.cos (β * Real.pi / 2) * ‖z ^ (β : ℂ)‖ ≤
      (exp ((-(β * Real.pi / 2) : ℝ) * Complex.I) * z ^ (β : ℂ)).re := by
  rw [norm_cpow_real]
  refine cos_mul_norm_rpow_le_re_exp_mul_cpow (abs_le.mpr ⟨?_, ?_⟩) (by nlinarith [Real.pi_pos])
  · nlinarith [arg_nonneg_iff.mpr hz]
  · nlinarith [arg_le_pi z]

/-- For $`|y| \le 1`, the principal power $`z^y` has real part at least $`\cos (y \pi) \|z\|^y`: the
phase {lean}`arg z * y` of the cosine formula for its real part has modulus at most
$`|y| \pi \le \pi`. -/
theorem cos_mul_norm_rpow_le_re_cpow {z : ℂ} {y : ℝ} (hy : |y| ≤ 1) :
    Real.cos (y * Real.pi) * ‖z‖ ^ y ≤ (z ^ (y : ℂ)).re := by
  have h := cos_mul_norm_rpow_le_re_exp_mul_cpow (z := z) (φ := 0) (δ := |y| * Real.pi)
    (by
      rw [sub_zero, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_arg_le_pi z) (abs_nonneg y))
    (by nlinarith [Real.pi_pos])
  rw [← abs_of_pos Real.pi_pos, ← abs_mul, Real.cos_abs] at h
  simpa using h

/-- Rotating {lean}`z` by the angle {lean}`φ` multiplies its principal powers by $`e^{i\varphi s}`:
$`(z e^{i\varphi})^s = e^{i\varphi s} z^s`, provided the principal phase of $`z e^{i\varphi}` is
{lean}`arg z + φ` (for $`z = 0` this forces $`\varphi = 0`). -/
theorem mul_exp_mul_I_cpow_of_arg_eq {z : ℂ} {φ : ℝ} (h : arg (z * exp (φ * I)) = arg z + φ)
    (s : ℂ) : (z * exp (φ * I)) ^ s = exp (φ * I * s) * z ^ s := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [zero_mul, arg_zero, zero_add] at h
    simp [← h]
  have hzφ : z * exp (φ * I) ≠ 0 := mul_ne_zero hz (exp_ne_zero _)
  have hlog : log (z * exp (φ * I)) = log z + φ * I := by
    apply Complex.ext
    · simp [log_re, norm_exp_ofReal_mul_I]
    · simp [log_im, h]
  rw [cpow_def_of_ne_zero hzφ, cpow_def_of_ne_zero hz, hlog, ← exp_add]
  congr 1
  ring

/-- $`(-z)^s = e^{i\pi s} z^s` for {lean}`arg z ≤ 0`. For $`z \ne 0`, $`-z` has the principal
argument $`\arg z + \pi`. The formula also holds at $`z = 0`. -/
theorem neg_cpow_of_arg_nonpos {z : ℂ} (hz : arg z ≤ 0) (s : ℂ) :
    (-z) ^ s = exp (s * Real.pi * I) * z ^ s := by
  have harg : arg (-1) + arg z ∈ Ioc (-Real.pi) Real.pi := by
    rw [arg_neg_one]
    constructor <;> linarith [neg_pi_lt_arg z]
  rw [← neg_one_mul, mul_cpow harg, cpow_def_of_ne_zero (by norm_num), log_neg_one]
  congr 2
  ring

/-- $`(-z)^s = e^{-i\pi s} z^s` for {lean}`0 < arg z`, so that $`-z` has the principal argument
$`\arg z - \pi`. -/
theorem neg_cpow_of_arg_pos {z : ℂ} (hz : 0 < arg z) (s : ℂ) :
    (-z) ^ s = exp (-(s * Real.pi * I)) * z ^ s := by
  have hneg : arg (-z) = arg z - Real.pi := arg_neg_eq_arg_sub_pi_iff.2 <| by
    rcases (arg_nonneg_iff.1 hz.le).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, lt_of_not_ge fun hre ↦ hz.ne' (arg_eq_zero_iff.2 ⟨hre, h.symm⟩)⟩
  have h := neg_cpow_of_arg_nonpos (z := -z) (by rw [hneg]; linarith [arg_le_pi z]) s
  rw [neg_neg] at h
  rw [h, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- The principal phase of $`z e^{m\pi i}` is $`\arg z + m\pi` only for the rotations that keep it
in $`(-\pi, \pi]`: $`m = 0`; $`m = 1`, for $`z \ne 0` with {lean}`arg z ≤ 0`; and $`m = -1`, for
{lean}`0 < arg z`. In the last two cases $`z e^{m\pi i} = -z`. -/
theorem eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * Real.pi * I)) = arg z + m * Real.pi) :
    m = 0 ∨ m = 1 ∧ z ≠ 0 ∧ arg z ≤ 0 ∧ z * exp (m * Real.pi * I) = -z ∨
      m = -1 ∧ 0 < arg z ∧ z * exp (m * Real.pi * I) = -z := by
  have h₁ := neg_pi_lt_arg (z * exp (m * Real.pi * I))
  have h₂ := arg_le_pi (z * exp (m * Real.pi * I))
  have h₃ := neg_pi_lt_arg z
  have h₄ := arg_le_pi z
  rw [h] at h₁ h₂
  have hm₁ : m < 2 := by
    have : (m : ℝ) < 2 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hm₂ : -2 < m := by
    have : (-2 : ℝ) < m := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · push_cast at h₁
    exact Or.inr (Or.inr ⟨rfl, by linarith, by simp [neg_mul, exp_neg]⟩)
  · exact Or.inl rfl
  · push_cast at h₂ h
    refine Or.inr (Or.inl ⟨rfl, ?_, by linarith, by simp⟩)
    rintro rfl
    simp only [zero_mul, arg_zero, zero_add] at h
    linarith [Real.pi_pos]

end TauCeti

namespace Complex

/-- On the sector $`|\arg u| \le \pi - \delta`, $`\delta > 0`, the power $`(1 + u)^c` grows at most
like {lean}`(1 + ‖u‖) ^ max 0 c.re`. On the right half-plane {name}`Complex.norm_one_add_cpow_le`
gives the same growth without the factor depending on {lean}`δ`. -/
theorem norm_one_add_cpow_le_of_abs_arg_le {u : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hu : |arg u| ≤ Real.pi - δ) (c : ℂ) :
    ‖(1 + u) ^ c‖ ≤ Real.exp (Real.pi * |c.im|) * Real.sin (δ / 2) ^ min 0 c.re *
      (1 + ‖u‖) ^ max 0 c.re := by
  have h := norm_one_add_ofReal_mul_exp_mul_I_cpow_le (θ := arg u) (by linarith)
    (norm_nonneg u) c
  rw [norm_mul_exp_arg_mul_I] at h
  refine h.trans ?_
  gcongr ?_ * ?_ * _
  exact Real.rpow_le_rpow_of_nonpos (TauCeti.sin_half_pos_of_abs_arg_le hδ hu)
    (sin_half_le_cos_half_arg_of_abs_arg_le hδ.le hu) (min_le_left _ _)

end Complex

end
