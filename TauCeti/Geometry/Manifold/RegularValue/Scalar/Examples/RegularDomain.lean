/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.Calculus
import scripts.DocRoles

set_option doc.verso true

/-!
# Defining functions of regular domains: regular and critical values

A regular domain $`\{\rho \ge 0\}` in a boundaryless manifold is built from a function $`\rho` with
$`0` as a regular value. This file checks that hypothesis on functions on a real inner product space
$`E`, where it reads: at every zero of $`\rho` the derivative of $`\rho` is nonzero.

* *A positive multiplier.* For any $`e : E`, $`\rho(x) = e^{\langle e, x \rangle} (1 - \|x\|^2)` has
  $`0` as a regular value ({forward}`TauCeti.isRegularValue_exp_inner_mul_one_sub_norm_sq`), and
  $`\{\rho \ge 0\}` is the closed unit ball
  ({forward}`TauCeti.setOf_nonneg_exp_inner_mul_one_sub_norm_sq`): the multiplier
  $`e^{\langle e, x \rangle}` is positive everywhere.
* *A multiplier positive only on the ball.* For a unit vector $`e`,
  $`\rho(x) = (2 + \langle e, x \rangle) (1 - \|x\|^2)` is positive inside the ball, but
  $`\rho(-3e) = 8` ({forward}`TauCeti.two_add_inner_mul_one_sub_norm_sq_neg_three_smul`). The set
  $`\{\rho \ge 0\}` is the ball together with the half-space $`\{\langle e, x \rangle \le -2\}`
  ({forward}`TauCeti.setOf_nonneg_two_add_inner_mul_one_sub_norm_sq`), and $`0` is a regular value
  of $`\rho` ({forward}`TauCeti.isRegularValue_two_add_inner_mul_one_sub_norm_sq`): on the
  hyperplane $`\{\langle e, x \rangle = -2\}`, $`d\rho(e) = 1 - \|x\|^2 \le -3`, and on the sphere
  $`d\rho(x) = -2 (2 + \langle e, x \rangle) < 0`. So $`\rho` defines a different regular domain
  from the ball.
* *A critical value.* For $`E \ne 0`, $`\rho(x) = (1 - \|x\|^2)^3` has $`0` as a critical value: its
  derivative vanishes on the unit sphere
  ({forward}`TauCeti.not_isRegularValue_one_sub_norm_sq_pow_three`), although $`\{\rho \ge 0\}` is
  the closed unit ball ({forward}`TauCeti.setOf_nonneg_one_sub_norm_sq_pow_three`).
* *A cone.* On $`\mathbb{R} \times \mathbb{R}`, $`\rho(x_0, x_1) = x_0^2 - x_1^2` has a critical
  point at the origin, which lies in $`\{\rho = 0\}`
  ({forward}`TauCeti.not_isRegularValue_sq_sub_sq`).
* *A ball of radius zero.* For $`c \in E`, $`\rho(x) = -\|x - c\|^2` (the defining function
  $`R^2 - \|x - c\|^2` of the closed ball about $`c` with $`R = 0`) has $`\{\rho \ge 0\} = \{c\}`
  ({forward}`TauCeti.setOf_nonneg_neg_norm_sub_sq`), and $`d\rho = -2 \langle x - c, \cdot \rangle`
  vanishes at $`c` ({forward}`TauCeti.hasFDerivAt_neg_norm_sub_sq_self`), so $`0` is a critical
  value ({forward}`TauCeti.not_isRegularValue_neg_norm_sub_sq_zero`): for $`R > 0` it is
  $`|d\rho| = 2R > 0` on the sphere that makes $`0` regular.
-/

public section

open Metric Set
open scoped Manifold RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## A positive multiplier -/

/-- *A positive multiplier defines the same set.* For any $`e : E`,
$`\{x \mid e^{\langle e, x \rangle} (1 - \|x\|^2) \ge 0\}` is the closed unit ball. -/
theorem setOf_nonneg_exp_inner_mul_one_sub_norm_sq (e : E) :
    {x : E | 0 ≤ Real.exp ⟪e, x⟫ * (1 - ‖x‖ ^ 2)} = closedBall 0 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_closedBall_zero_iff, mul_nonneg_iff_of_pos_left (Real.exp_pos _),
    sub_nonneg]
  exact pow_le_one_iff_of_nonneg (norm_nonneg x) two_ne_zero

/-- *$`0` is a regular value of $`e^{\langle e, x \rangle} (1 - \|x\|^2)`*: on the unit sphere the
derivative in the direction {lean}`x` is $`-2 e^{\langle e, x \rangle} \ne 0`. -/
theorem isRegularValue_exp_inner_mul_one_sub_norm_sq (e : E) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ Real.exp ⟪e, x⟫ * (1 - ‖x‖ ^ 2)) 0 := by
  refine isRegularValue_iff.2 fun x hx ↦ ?_
  have hx1 : 1 - ‖x‖ ^ 2 = 0 :=
    (mul_eq_zero.1 hx).resolve_left (Real.exp_pos _).ne'
  have hA : HasFDerivAt (fun y : E ↦ Real.exp ⟪e, y⟫)
      (Real.exp ⟪e, x⟫ • innerSL ℝ e) x :=
    ((innerSL ℝ e).hasFDerivAt (x := x)).exp
  have hD : HasFDerivAt (fun y : E ↦ Real.exp ⟪e, y⟫ * (1 - ‖y‖ ^ 2)) _ x :=
    hA.mul (hasFDerivAt_one_sub_norm_sq x)
  rw [isRegularPoint_iff_notMem_criticalPoints, mem_criticalPoints_iff_fderiv_eq_zero, hD.fderiv]
  have hn : ‖x‖ ^ 2 = 1 := by linarith
  exact ne_of_apply_ne (· x) (by simp [hn, (Real.exp_pos _).ne'])

/-! ### A multiplier positive only on the ball -/

/-- The multiplier $`2 + \langle e, x \rangle` takes the value $`-1` at $`-3e` for a unit vector
{lean}`e`, and $`(2 + \langle e, x \rangle) (1 - \|x\|^2) = (-1)(-8) = 8` there. -/
theorem two_add_inner_mul_one_sub_norm_sq_neg_three_smul {e : E} (he : ‖e‖ = 1) :
    (2 + ⟪e, (-3 : ℝ) • e⟫) * (1 - ‖(-3 : ℝ) • e‖ ^ 2) = 8 := by
  rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, he]
  norm_num

/-- *The set defined by $`(2 + \langle e, x \rangle) (1 - \|x\|^2)`.* For a unit vector {lean}`e`,
$`\{x \mid (2 + \langle e, x \rangle) (1 - \|x\|^2) \ge 0\}` is the closed unit ball together with
the half-space $`\{\langle e, x \rangle \le -2\}`. -/
theorem setOf_nonneg_two_add_inner_mul_one_sub_norm_sq {e : E} (he : ‖e‖ = 1) :
    {x : E | 0 ≤ (2 + ⟪e, x⟫) * (1 - ‖x‖ ^ 2)} = closedBall 0 1 ∪ {x | ⟪e, x⟫ ≤ -2} := by
  ext x
  have hex : |⟪e, x⟫| ≤ ‖x‖ := by
    simpa [he] using abs_real_inner_le_norm e x
  have hn := norm_nonneg x
  simp only [mem_ofPred_eq, mem_union, mem_closedBall_zero_iff, mul_nonneg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · left
      nlinarith
    · right
      linarith
  · rintro (h | h)
    · left
      constructor
      · linarith [neg_abs_le ⟪e, x⟫]
      · nlinarith
    · right
      constructor
      · linarith
      · nlinarith [neg_abs_le ⟪e, x⟫]

/-- *$`0` is a regular value of $`(2 + \langle e, x \rangle) (1 - \|x\|^2)`* for a unit vector
{lean}`e`: on the hyperplane $`\{\langle e, x \rangle = -2\}` the derivative in the direction
{lean}`e` is $`1 - \|x\|^2 \le -3`, and on the unit sphere the derivative in the direction {lean}`x`
is $`-2 (2 + \langle e, x \rangle) \le -2`. -/
theorem isRegularValue_two_add_inner_mul_one_sub_norm_sq {e : E} (he : ‖e‖ = 1) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ (2 + ⟪e, x⟫) * (1 - ‖x‖ ^ 2)) 0 := by
  refine isRegularValue_iff.2 fun x hx ↦ ?_
  have hex : |⟪e, x⟫| ≤ ‖x‖ := by
    simpa [he] using abs_real_inner_le_norm e x
  have hA : HasFDerivAt (fun y : E ↦ 2 + ⟪e, y⟫) (innerSL ℝ e) x :=
    ((innerSL ℝ e).hasFDerivAt (x := x)).const_add 2
  have hD : HasFDerivAt (fun y : E ↦ (2 + ⟪e, y⟫) * (1 - ‖y‖ ^ 2)) _ x :=
    hA.mul (hasFDerivAt_one_sub_norm_sq x)
  rw [isRegularPoint_iff_notMem_criticalPoints, mem_criticalPoints_iff_fderiv_eq_zero, hD.fderiv]
  rcases mul_eq_zero.1 hx with h | h
  · have hx2 : 2 ≤ ‖x‖ := by linarith [neg_abs_le ⟪e, x⟫]
    have : 1 - ‖x‖ ^ 2 < 0 := by nlinarith
    exact ne_of_apply_ne (· e) (by simp [h, he, this.ne])
  · have hn : ‖x‖ ^ 2 = 1 := by linarith
    have hx1 : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
    have : 0 < 2 + ⟪e, x⟫ := by linarith [neg_abs_le ⟪e, x⟫]
    exact ne_of_apply_ne (· x) (by simp [hn, this.ne'])

/-! ### A critical value -/

omit [InnerProductSpace ℝ E] in
/-- *The set $`\{(1 - \|x\|^2)^3 \ge 0\}` is the closed unit ball.* -/
theorem setOf_nonneg_one_sub_norm_sq_pow_three :
    {x : E | 0 ≤ (1 - ‖x‖ ^ 2) ^ 3} = closedBall 0 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_closedBall_zero_iff, Odd.pow_nonneg_iff (by decide : Odd 3),
    sub_nonneg]
  exact pow_le_one_iff_of_nonneg (norm_nonneg x) two_ne_zero

/-- *$`0` is a critical value of $`(1 - \|x\|^2)^3`* on a nonzero inner product space: the
derivative $`3 (1 - \|x\|^2)^2 \cdot (-2 \langle x, \cdot \rangle)` vanishes on the unit sphere,
where the function vanishes. -/
theorem not_isRegularValue_one_sub_norm_sq_pow_three [Nontrivial E] :
    ¬ IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ (1 - ‖x‖ ^ 2) ^ 3) 0 := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  have h0 : 1 - ‖x‖ ^ 2 = 0 := by simp [hx]
  have hD : HasFDerivAt (fun y : E ↦ (1 - ‖y‖ ^ 2) ^ 3) (0 : E →L[ℝ] ℝ) x :=
    ((hasFDerivAt_one_sub_norm_sq x).pow 3).congr_fderiv (by simp [h0])
  rw [isRegularValue_iff_notMem_image_criticalPoints, not_not]
  exact ⟨x, mem_criticalPoints_iff_fderiv_eq_zero.2 hD.fderiv, by simp [h0]⟩

/-! ### A cone -/

/-- *$`0` is a critical value of $`x_0^2 - x_1^2`* on $`\mathbb{R} \times \mathbb{R}`: its
derivative vanishes at the origin, which lies in the zero set, where $`\{x_0^2 - x_1^2 \ge 0\}` is a
double cone. -/
theorem not_isRegularValue_sq_sub_sq :
    ¬ IsRegularValue 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) 0 := by
  have hD : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
      hasFDerivAt_snd
    exact ((h1.pow 2).sub (h2.pow 2)).congr_fderiv (by simp)
  rw [isRegularValue_iff_notMem_image_criticalPoints, not_not]
  exact ⟨0, mem_criticalPoints_iff_fderiv_eq_zero.2 hD.fderiv, by simp⟩

/-! ### A ball of radius zero -/

omit [InnerProductSpace ℝ E] in
/-- *A ball of radius zero is a point.* For $`c \in E`, $`\{x \mid -\|x - c\|^2 \ge 0\} = \{c\}`. -/
theorem setOf_nonneg_neg_norm_sub_sq (c : E) : {x : E | 0 ≤ -‖x - c‖ ^ 2} = {c} := by
  ext x
  simp [sub_eq_zero]

/-- The derivative of $`-\|\cdot - c\|^2` vanishes at {lean}`c`. -/
theorem hasFDerivAt_neg_norm_sub_sq_self (c : E) :
    HasFDerivAt (fun x : E ↦ -‖x - c‖ ^ 2) (0 : E →L[ℝ] ℝ) c :=
  (hasFDerivAt_norm_sq_sub c c).neg.congr_fderiv (by simp)

/-- *$`0` is a critical value of $`-\|\cdot - c\|^2`*: the derivative vanishes at {lean}`c`, where
the function vanishes. So the closed ball about {lean}`c` of radius $`R = 0`, the point
{lean}`({c} : Set E)`, is not presented as a regular domain by its defining function
$`R^2 - \|x - c\|^2`. -/
theorem not_isRegularValue_neg_norm_sub_sq_zero (c : E) :
    ¬ IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ -‖x - c‖ ^ 2) 0 := by
  rw [isRegularValue_iff_notMem_image_criticalPoints, not_not]
  exact ⟨c, mem_criticalPoints_iff_fderiv_eq_zero.2 (hasFDerivAt_neg_norm_sub_sq_self c).fderiv,
    by simp⟩

end TauCeti
