/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import scripts.DocRoles

set_option doc.verso true

/-!
# Ratios of sines and of hyperbolic sines at proportional arguments

For a fixed $`t \in [0, 1]` this file compares $`\sin (t \cdot a)` with $`\sin a` and
{forward_lean (ns := Real)}`sinh (t * b)` with {forward_lean (ns := Real)}`sinh b`. The sine is
concave on $`[0, \pi]` and the hyperbolic sine is convex on $`[0, \infty)`, so
$`t \cdot \sin a \le \sin (t \cdot a)` for $`a \in [0, \pi]` and
{forward_lean (ns := Real)}`sinh (t * b) ≤ t * sinh b` for $`b \ge 0`. Moreover the ratio
$`\sin (t \cdot a) / \sin a` increases with $`a` on $`(0, \pi)`, while
{forward_lean (ns := Real)}`sinh (t * b) / sinh b` decreases with $`b` on $`(0, \infty)`.

These ratios are the distortion coefficients of the model spaces of constant curvature: up to
rescaling, $`\sin (t \cdot a) / \sin a` compares the Jacobi field along a geodesic of a sphere at
time $`t` with its value at time $`1`, and {forward_lean (ns := Real)}`sinh (t * b) / sinh b` does
the same in hyperbolic space. The monotonicity statements say that these comparisons grow with the
curvature.

## Main statements

* {forward}`Real.strictConvexOn_sinh_Ici`: {forward_lean (ns := Real)}`sinh` is strictly convex on
  $`[0, \infty)`.
* {forward}`Real.mul_sin_le_sin_mul`: $`t \cdot \sin a \le \sin (t \cdot a)` for $`t \in [0, 1]` and
  $`a \in [0, \pi]`.
* {forward}`Real.sqrt_two_div_two_mul_abs_mul_abs_sin_le`: an absolute sine comparison for
  $`|a \cdot x| \le \pi / 4`, using Mathlib's {name}`Real.cos_le_sinc`.
* {forward}`Real.sinh_mul_le_mul_sinh`: {forward_lean (ns := Real)}`sinh (t * b) ≤ t * sinh b` for
  $`t \in [0, 1]` and $`b \ge 0`.
* {forward}`Real.monotoneOn_sin_mul_div_sin`: $`a \mapsto \sin (t \cdot a) / \sin a` is monotone on
  $`(0, \pi)`.
* {forward}`Real.antitoneOn_sinh_mul_div_sinh`:
  {forward_lean (ns := Real)}`fun b ↦ sinh (t * b) / sinh b` is antitone on $`(0, \infty)`.
-/

public section

open Set

namespace Real

/-- The hyperbolic sine is strictly convex on $`[0, \infty)`. -/
theorem strictConvexOn_sinh_Ici : StrictConvexOn ℝ (Ici 0) sinh := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) continuous_sinh.continuousOn ?_
  rw [deriv_sinh]
  exact cosh_strictMonoOn.mono interior_subset

/-- For $`t \in [0, 1]` and $`a \in [0, \pi]`, {lean}`t * sin a ≤ sin (t * a)`. -/
theorem mul_sin_le_sin_mul {t a : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (ha₀ : 0 ≤ a) (ha : a ≤ π) :
    t * sin a ≤ sin (t * a) := by
  simpa using strictConcaveOn_sin_Icc.concaveOn.2 ⟨ha₀, ha⟩ ⟨le_rfl, pi_pos.le⟩ ht₀
    (sub_nonneg.2 ht₁) (add_sub_cancel t 1)

/-- If $`|a \cdot x| \le \pi / 4`, then {lean}`|sin (a * x)|` is at least
{lean}`√2 / 2 * |a| * |sin x|`. -/
theorem sqrt_two_div_two_mul_abs_mul_abs_sin_le {a x : ℝ} (h : |a * x| ≤ π / 4) :
    √2 / 2 * |a| * |sin x| ≤ |sin (a * x)| := by
  rcases eq_or_ne (a * x) 0 with hz | hz
  · rcases mul_eq_zero.mp hz with rfl | rfl <;> simp
  have hpos : 0 < |a * x| := abs_pos.mpr hz
  have hcos : √2 / 2 ≤ cos |a * x| := by
    rw [← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith [pi_pos]) h
  have hsinc := hcos.trans (cos_le_sinc (x := |a * x|) (by
    rw [abs_abs]
    linarith [pi_pos]))
  rw [sinc_of_ne_zero hpos.ne', le_div_iff₀ hpos] at hsinc
  calc
    _ ≤ √2 / 2 * |a| * |x| := mul_le_mul_of_nonneg_left abs_sin_le_abs (by positivity)
    _ = √2 / 2 * |a * x| := by rw [abs_mul, mul_assoc]
    _ ≤ |sin (a * x)| := by
      rwa [abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos])]

/-- For $`t \in [0, 1]` and $`b \ge 0`, {lean}`sinh (t * b) ≤ t * sinh b`. -/
theorem sinh_mul_le_mul_sinh {t b : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hb : 0 ≤ b) :
    sinh (t * b) ≤ t * sinh b := by
  simpa using strictConvexOn_sinh_Ici.convexOn.2 (mem_Ici.2 hb) (mem_Ici.2 le_rfl) ht₀
    (sub_nonneg.2 ht₁) (add_sub_cancel t 1)

/-- The numerator of the derivative of $`a \mapsto \sin (t \cdot a) / \sin a` is nonnegative on
$`[0, \pi]`. The difference {lean}`t * cos (t * a) * sin a - sin (t * a) * cos a` vanishes at $`0`
and has derivative {lean}`(1 - t ^ 2) * sin (t * a) * sin a ≥ 0`. -/
private theorem sin_mul_mul_cos_le {t a : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (ha₀ : 0 ≤ a)
    (ha : a ≤ π) : sin (t * a) * cos a ≤ t * cos (t * a) * sin a := by
  have hd (x : ℝ) : HasDerivAt (fun x ↦ t * cos (t * x) * sin x - sin (t * x) * cos x)
      ((1 - t ^ 2) * sin (t * x) * sin x) x := by
    have hc := hasDerivAt_const_mul (x := x) t
    convert ((hc.cos.const_mul t).mul (hasDerivAt_sin x)).sub (hc.sin.mul (hasDerivAt_cos x))
      using 1
    ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 π)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx
      have h₁ := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht₀ hx.1.le)
        ((mul_le_of_le_one_left hx.1.le ht₁).trans hx.2.le)
      have h₂ := sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
      have h₃ : 0 ≤ 1 - t ^ 2 := by nlinarith
      positivity
  simpa using hmono ⟨le_rfl, pi_pos.le⟩ ⟨ha₀, ha⟩ ha₀

/-- The numerator of the derivative of {forward_lean (ns := Real)}`fun b ↦ sinh (t * b) / sinh b` is
nonpositive on $`[0, \infty)`. The difference
{lean}`sinh (t * b) * cosh b - t * cosh (t * b) * sinh b` vanishes at $`0` and has derivative
{lean}`(1 - t ^ 2) * sinh (t * b) * sinh b ≥ 0`. -/
private theorem mul_cosh_mul_sinh_le {t b : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hb : 0 ≤ b) :
    t * cosh (t * b) * sinh b ≤ sinh (t * b) * cosh b := by
  have hd (x : ℝ) : HasDerivAt (fun x ↦ sinh (t * x) * cosh x - t * cosh (t * x) * sinh x)
      ((1 - t ^ 2) * sinh (t * x) * sinh x) x := by
    have hc := hasDerivAt_const_mul (x := x) t
    convert (hc.sinh.mul (hasDerivAt_cosh x)).sub ((hc.cosh.const_mul t).mul (hasDerivAt_sinh x))
      using 1
    ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt)
    fun x hx ↦ by
      rw [interior_Ici, mem_Ioi] at hx
      have h₃ : 0 ≤ 1 - t ^ 2 := by nlinarith
      positivity
  simpa using hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hb) hb

/-- For $`t \in [0, 1]`, the ratio {lean}`sin (t * a) / sin a` is monotone in {lean}`a` on
$`(0, \pi)`. -/
theorem monotoneOn_sin_mul_div_sin {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    MonotoneOn (fun a ↦ sin (t * a) / sin a) (Ioo 0 π) := by
  have hd : ∀ x ∈ Ioo 0 π, HasDerivAt (fun a ↦ sin (t * a) / sin a)
      ((cos (t * x) * t * sin x - sin (t * x) * cos x) / sin x ^ 2) x := fun x hx ↦
    (hasDerivAt_const_mul t).sin.div (hasDerivAt_sin x) (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 π)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ div_nonneg ?_ (sq_nonneg _)
  have hx := interior_subset hx
  linarith [sin_mul_mul_cos_le ht₀ ht₁ hx.1.le hx.2.le]

/-- For $`t \in [0, 1]`, the ratio {lean}`sinh (t * b) / sinh b` is antitone in {lean}`b` on
$`(0, \infty)`. -/
theorem antitoneOn_sinh_mul_div_sinh {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    AntitoneOn (fun b ↦ sinh (t * b) / sinh b) (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun b ↦ sinh (t * b) / sinh b)
      ((cosh (t * x) * t * sinh x - sinh (t * x) * cosh x) / sinh x ^ 2) x := fun x hx ↦
    (hasDerivAt_const_mul t).sinh.div (hasDerivAt_sinh x) (sinh_pos_iff.2 hx).ne'
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦
    div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hx := interior_subset hx
  linarith [mul_cosh_mul_sinh_le ht₀ ht₁ hx.le]

end Real
