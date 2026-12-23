/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficients against a unit vector

For a unit vector $`\xi` in an inner product space over $`\mathbb{R}` or $`\mathbb{C}`, the
coefficient $`\langle \xi, x \rangle` lies within $`\|x - \xi\|` of $`1 = \langle \xi, \xi \rangle`.
For instance, a matrix coefficient $`g \mapsto \langle \xi, \rho(g) \xi \rangle` of a unitary
representation is close to $`1` wherever $`\rho g` moves $`\xi` little. For real unit vectors with
$`\langle \xi, x \rangle \ge 0`, the distance $`\|x - \xi\|` is at most $`\sqrt{2}` times the sine
$`\|x - \langle \xi, x \rangle \xi\|` of the angle between them.

In a real inner product space the coefficient $`\langle f, x \rangle` against a vector $`f` of the
closed unit ball is at most $`\|x\|`, with equality at $`f = \|x\|^{-1} \cdot x`, so $`\|x\|` is the
supremum of these coefficients.

Over $`\mathbb{R}`, splitting $`d` into its component $`\langle d, e \rangle e` along a vector $`e`
of norm at most $`1` and the remainder $`d - \langle d, e \rangle e` does not increase length:
$`\langle d, e \rangle^2 + \|d - \langle d, e \rangle e\|^2 \le \|d\|^2`, with equality, by
Pythagoras, when $`e` is a unit vector.

## Main results

* {forward}`TauCeti.norm_inner_sub_one_le`: $`\|\langle \xi, x \rangle - 1\| \le \|x - \xi\|` for a
  unit vector $`\xi`.
* {forward}`TauCeti.norm_sub_le_sqrt_two_mul_norm_sub_inner_smul`: for real unit vectors with
  $`\langle \xi, x \rangle \ge 0`, the chord $`\|x - \xi\|` is at most $`\sqrt{2}` times the sine
  $`\|x - \langle \xi, x \rangle \xi\|`.
* {forward}`TauCeti.real_inner_inv_norm_smul_self`:
  $`\langle \|x\|^{-1} \cdot x, x \rangle = \|x\|`.
* {forward}`TauCeti.norm_eq_iSup_real_inner`: $`\|x\| = \sup_{\|f\| \le 1} \langle f, x \rangle`,
  and in $`\mathbb{R}\ge0\infty` {forward}`TauCeti.enorm_eq_iSup_enorm_real_inner`:
  $`\|x\|_e = \sup_{\|f\| \le 1} \|\langle f, x \rangle\|_e`.
* {forward}`TauCeti.inner_sq_add_norm_sub_sq_eq_norm_sq`:
  $`\langle d, e \rangle^2 + \|d - \langle d, e \rangle e\|^2 = \|d\|^2` for $`\|e\| = 1`.
* {forward}`TauCeti.inner_sq_add_norm_sub_sq_le`:
  $`\langle d, e \rangle^2 + \|d - \langle d, e \rangle e\|^2 \le \|d\|^2` for $`\|e\| \le 1`.
* {forward}`TauCeti.norm_sub_inner_smul_le`: in particular
  $`\|d - \langle d, e \rangle e\| \le \|d\|` for $`\|e\| \le 1`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For a unit vector {lean}`ξ`, the coefficient $`\langle \xi, x \rangle` lies within
$`\|x - \xi\|` of $`1`. -/
theorem norm_inner_sub_one_le {ξ : E} (hξ : ‖ξ‖ = 1) (x : E) : ‖⟪ξ, x⟫_𝕜 - 1‖ ≤ ‖x - ξ‖ := by
  rw [← inner_self_eq_one_of_norm_eq_one hξ, ← inner_sub_right]
  simpa [hξ] using norm_inner_le_norm (𝕜 := 𝕜) ξ (x - ξ)

/-- For real unit vectors {lean}`ξ` and {lean}`x` with $`\langle \xi, x \rangle \ge 0`, the chord
$`\|x - \xi\|` is at most $`\sqrt{2}` times the sine $`\|x - \langle \xi, x \rangle \xi\|` of their
angle: with $`\rho = \langle \xi, x \rangle \in [0, 1]`,
$`\|x - \xi\|^2 = 2 (1 - \rho) \le 2 (1 - \rho^2) = 2 \|x - \rho \xi\|^2`. -/
theorem norm_sub_le_sqrt_two_mul_norm_sub_inner_smul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {ξ x : F} (hξ : ‖ξ‖ = 1) (hx : ‖x‖ = 1) (h : 0 ≤ ⟪ξ, x⟫_ℝ) :
    ‖x - ξ‖ ≤ √2 * ‖x - ⟪ξ, x⟫_ℝ • ξ‖ := by
  have hρ : ⟪ξ, x⟫_ℝ ≤ 1 := by simpa [hξ, hx] using real_inner_le_norm ξ x
  have h₁ : ‖x - ξ‖ ^ 2 = 2 - 2 * ⟪ξ, x⟫_ℝ := by
    rw [norm_sub_sq_real, hx, hξ, real_inner_comm]
    ring
  have h₂ : ‖x - ⟪ξ, x⟫_ℝ • ξ‖ ^ 2 = 1 - ⟪ξ, x⟫_ℝ ^ 2 := by
    simp only [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hx, hξ, real_inner_comm x ξ]
    ring
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two, h₁, h₂]
  nlinarith

section Real

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The coefficient of {lean}`x` against its normalization {lean}`‖x‖⁻¹ • x` is $`\|x\|`; both sides
are $`0` for $`x = 0`. -/
@[simp]
theorem real_inner_inv_norm_smul_self (x : F) : ⟪‖x‖⁻¹ • x, x⟫_ℝ = ‖x‖ := by
  simp [real_inner_smul_left, pow_two, ← mul_assoc]

/-- *The norm as a supremum of coefficients.* In a real inner product space, $`\|x\|` is the
supremum of $`\langle f, x \rangle` over the closed unit ball, attained at {lean}`‖x‖⁻¹ • x`. -/
theorem norm_eq_iSup_real_inner (x : F) : ‖x‖ = ⨆ f : {f : F // ‖f‖ ≤ 1}, ⟪f.val, x⟫_ℝ := by
  have hle (f : {f : F // ‖f‖ ≤ 1}) : ⟪f.val, x⟫_ℝ ≤ ‖x‖ :=
    (real_inner_le_norm f.val x).trans (mul_le_of_le_one_left (norm_nonneg x) f.property)
  have hball : ‖‖x‖⁻¹ • x‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall x)
  have : Nonempty {f : F // ‖f‖ ≤ 1} := ⟨⟨_, hball⟩⟩
  refine le_antisymm ?_ (ciSup_le hle)
  exact (real_inner_inv_norm_smul_self x).symm.le.trans
    (le_ciSup (f := fun f : {f : F // ‖f‖ ≤ 1} ↦ ⟪f.val, x⟫_ℝ) ⟨‖x‖, Set.forall_mem_range.2 hle⟩
      ⟨_, hball⟩)

/-- *The norm as a supremum of coefficients*, in $`\mathbb{R}\ge0\infty`. In a real inner product
space, {lean}`‖x‖ₑ` is the supremum of $`\|\langle f, x \rangle\|_e` over the closed unit ball,
attained at {lean}`‖x‖⁻¹ • x`. -/
theorem enorm_eq_iSup_enorm_real_inner (x : F) :
    ‖x‖ₑ = ⨆ (f : F) (_ : ‖f‖ ≤ 1), ‖⟪f, x⟫_ℝ‖ₑ := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ ?_)
  · have hball : ‖‖x‖⁻¹ • x‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall x)
    refine le_iSup₂_of_le (‖x‖⁻¹ • x) hball ?_
    rw [real_inner_inv_norm_smul_self, eNorm_norm]
  · rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      ((norm_inner_le_norm f x).trans (mul_le_of_le_one_left (norm_nonneg x) hf))

end Real

/-- *Pythagoras along a unit vector.* For $`\|e\| = 1`, the component $`\langle d, e \rangle` of
{lean}`d` along {lean}`e` and the remainder $`d - \langle d, e \rangle e` satisfy
$`\langle d, e \rangle^2 + \|d - \langle d, e \rangle e\|^2 = \|d\|^2`. -/
theorem inner_sq_add_norm_sub_sq_eq_norm_sq {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] (d : F) {e : F} (he : ‖e‖ = 1) :
    ⟪d, e⟫_ℝ ^ 2 + ‖d - ⟪d, e⟫_ℝ • e‖ ^ 2 = ‖d‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he]
  ring

/-- For $`\|e\| \le 1`, the component $`\langle d, e \rangle` of {lean}`d` along {lean}`e` and the
remainder $`d - \langle d, e \rangle e` together have length at most $`\|d\|`. -/
theorem inner_sq_add_norm_sub_sq_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (d : F) {e : F} (he : ‖e‖ ≤ 1) : ⟪d, e⟫_ℝ ^ 2 + ‖d - ⟪d, e⟫_ℝ • e‖ ^ 2 ≤ ‖d‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have : ‖e‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg e) he
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ⟪d, e⟫_ℝ)]

/-- For $`\|e\| \le 1`, the remainder $`d - \langle d, e \rangle e` of {lean}`d` after removing its
component along {lean}`e` has norm at most $`\|d\|`. -/
theorem norm_sub_inner_smul_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (d : F) {e : F} (he : ‖e‖ ≤ 1) : ‖d - ⟪d, e⟫_ℝ • e‖ ≤ ‖d‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [inner_sq_add_norm_sub_sq_le d he, sq_nonneg ⟪d, e⟫_ℝ])

end TauCeti
