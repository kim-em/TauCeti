/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine maps of the upper half-plane: dilations and moving $`I` to a given point

The dilation {forward_lean}`Matrix.SpecialLinearGroup.dilation s` acts on $`\mathbb{H}` as
$`z \mapsto \exp s \cdot z` ({forward}`TauCeti.UpperHalfPlane.coe_dilation_smul`). For
$`P : \mathbb{H}`, the affine map {forward}`UpperHalfPlane.toPoint`
$`P : z \mapsto \operatorname{im}(P) \cdot z + \operatorname{re}(P)` is the element of
$`\operatorname{PSL}(2, \mathbb{R})` given by a dilation followed by a real translation; it sends
$`I` to $`P` ({forward}`UpperHalfPlane.toPoint_smul_I`). This file records its action, the action of
its inverse, and its derivative.

Conversely, every element of $`\operatorname{PSL}(2, \mathbb{R})` fixing the ideal point $`\infty`
acts on $`\mathbb{H}` as an affine map $`z \mapsto \mu \cdot z + c` with $`\mu > 0`
({forward}`TauCeti.UpperHalfPlane.exists_coe_smul_eq_mul_add_of_smul_infty`). For $`\mu \ne 1` its
powers act by $`z \mapsto x_0 + \mu^k \cdot (z - x_0)` with $`x_0 = c / (1 - \mu)`
({forward}`TauCeti.UpperHalfPlane.coe_pow_smul_eq_of_coe_smul_eq`). For $`0 < \mu < 1`, the $`k`-th
power sends the point at real part $`u` and height $`{\mu^{-1}}^k` to a point converging to the
point at height $`1` above the fixed point $`x_0`
({forward}`TauCeti.UpperHalfPlane.tendsto_pow_smul_of_coe_smul_eq`).
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup TauCeti.UpperHalfPlane UpperHalfPlane
open scoped MatrixGroups OnePoint

open Matrix.SpecialLinearGroup (dilation)

namespace TauCeti.UpperHalfPlane

/-- The multiplier of an affine action on $`\mathbb{H}` is positive: if
$`h \in \operatorname{PSL}(2, \mathbb{R})` acts as $`z \mapsto \mu \cdot z + c`, then $`h \cdot I`
lies in $`\mathbb{H}` and has imaginary part {lean}`μ`. -/
theorem pos_of_coe_smul_eq {h : PSL(2, ℝ)} {μ c : ℝ}
    (hz : ∀ z : ℍ, ((h • z : ℍ) : ℂ) = μ * z + c) : 0 < μ := by
  have him : (((h • UpperHalfPlane.I : ℍ) : ℂ)).im = μ := by simp [hz]
  exact him ▸ (h • UpperHalfPlane.I).coe_im_pos

/-- {lean}`dilation s` acts on $`\mathbb{H}` as $`z \mapsto \exp s \cdot z`. -/
theorem coe_dilation_smul (s : ℝ) (z : ℍ) : ((dilation s • z : ℍ) : ℂ) = Real.exp s * z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Algebra.algebraMap_self_apply, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  have h2 : (Real.exp s : ℂ) = Real.exp (s / 2) * Real.exp (s / 2) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  have hne : (Real.exp (-(s / 2)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [div_eq_iff hne, h2, Real.exp_neg]
  push_cast
  field_simp

/-- *Elements fixing $`\infty` are affine.* An element of $`\operatorname{PSL}(2, \mathbb{R})`
fixing the ideal point $`\infty` acts on $`\mathbb{H}` as $`z \mapsto \mu \cdot z + c` for some real
$`\mu > 0` and $`c`: the class of $`\begin{pmatrix} a & b \\ 0 & a^{-1} \end{pmatrix}` acts by
$`\mu = a^2` and $`c = a \cdot b`. -/
theorem exists_coe_smul_eq_mul_add_of_smul_infty {g : PSL(2, ℝ)}
    (hg : g • (∞ : OnePoint ℝ) = ∞) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ c : ℝ, ∀ z : ℍ, ((g • z : ℍ) : ℂ) = μ * z + c := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [mk_smul_infty_eq_infty_iff] at hg
  have hdet :=
    Matrix.SpecialLinearGroup.apply_zero_zero_mul_apply_one_one_of_apply_one_zero_eq_zero hg
  have h00 : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  refine ⟨A 0 0 ^ 2, by positivity, A 0 0 * A 0 1, fun z ↦ ?_⟩
  have h11 : (A 1 1 : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul_eq_one hdet
  have hdetC : (A 0 0 : ℂ) * A 1 1 = 1 := by exact_mod_cast hdet
  rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply, hg]
  simp only [Algebra.algebraMap_self_apply, Complex.ofReal_zero, zero_mul, zero_add]
  rw [div_eq_iff h11]
  push_cast
  linear_combination -(A 0 0 * (z : ℂ) + A 0 1) * hdetC

/-- *Powers of an affine element.* If $`h \in \operatorname{PSL}(2, \mathbb{R})` acts on
$`\mathbb{H}` as $`z \mapsto \mu \cdot z + c` with $`\mu \ne 1`, then $`h^k` acts as
$`z \mapsto x_0 + \mu^k \cdot (z - x_0)`, where $`x_0 = c / (1 - \mu)` is the fixed point of
$`z \mapsto \mu \cdot z + c` on $`\mathbb{R}`. -/
theorem coe_pow_smul_eq_of_coe_smul_eq {h : PSL(2, ℝ)} {μ c : ℝ} (hμ : μ ≠ 1)
    (hz : ∀ z : ℍ, ((h • z : ℍ) : ℂ) = μ * z + c) (k : ℕ) (z : ℍ) :
    ((h ^ k • z : ℍ) : ℂ) =
      ((c / (1 - μ) : ℝ) : ℂ) + ((μ ^ k : ℝ) : ℂ) * (z - ((c / (1 - μ) : ℝ) : ℂ)) := by
  have hx₀ : μ * (c / (1 - μ)) + c = c / (1 - μ) := by
    field_simp [sub_ne_zero.2 hμ.symm]
    ring
  generalize c / (1 - μ) = x₀ at hx₀ ⊢
  have hx₀' : (μ : ℂ) * x₀ + c = x₀ := by exact_mod_cast hx₀
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, hz, ih]
    push_cast
    linear_combination hx₀'

/-- *Powers of a contracting affine element.* If $`h \in \operatorname{PSL}(2, \mathbb{R})` acts on
$`\mathbb{H}` as $`z \mapsto \mu \cdot z + c` with $`\mu < 1` (necessarily $`0 < \mu`, as {lean}`h`
preserves $`\mathbb{H}`), then the images of points at real part {lean}`u` and height
$`{\mu^{-1}}^k` under $`h^k` tend to the point at height $`1` over the fixed point $`c / (1 - \mu)`.
-/
theorem tendsto_pow_smul_of_coe_smul_eq {h : PSL(2, ℝ)} {μ c : ℝ} (hμ₁ : μ < 1)
    (hz : ∀ z : ℍ, ((h • z : ℍ) : ℂ) = μ * z + c) (u : ℝ) (w : ℕ → ℍ)
    (hw : ∀ k, (w k : ℂ) = u + ((μ⁻¹ ^ k : ℝ) : ℂ) * Complex.I) (z₀ : ℍ)
    (hz₀ : (z₀ : ℂ) = ((c / (1 - μ) : ℝ) : ℂ) + Complex.I) :
    Filter.Tendsto (fun k : ℕ ↦ h ^ k • w k) Filter.atTop (nhds z₀) := by
  have hμ₀ : 0 < μ := pos_of_coe_smul_eq hz
  rw [UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff, Function.comp_def, hz₀]
  have hμk : Filter.Tendsto (fun k : ℕ ↦ ((c / (1 - μ) : ℝ) : ℂ) + ((μ ^ k : ℝ) : ℂ) *
      (u - ((c / (1 - μ) : ℝ) : ℂ)) + Complex.I) Filter.atTop
      (nhds (((c / (1 - μ) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * (u - ((c / (1 - μ) : ℝ) : ℂ)) +
        Complex.I)) :=
    (((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hμ₀.le hμ₁)).mul_const _ |>.const_add _).add_const _
  convert hμk using 2 with k
  · rw [coe_pow_smul_eq_of_coe_smul_eq hμ₁.ne hz, hw]
    have : (μ : ℂ) ^ k * ((μ⁻¹ ^ k : ℝ) : ℂ) = 1 := by
      have : μ ^ k * μ⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hμ₀.ne', one_pow]
      exact_mod_cast this
    push_cast at this ⊢
    linear_combination Complex.I * this
  · simp

end TauCeti.UpperHalfPlane

namespace UpperHalfPlane

/-- The affine map {lean}`fun z : ℂ => (P.im : ℂ) * z + P.re`, an element of
$`\operatorname{PSL}(2, \mathbb{R})` sending $`I` to {lean}`P`. -/
def toPoint (P : ℍ) : PSL(2, ℝ) := upperRightHom P.re * ↑(dilation (Real.log P.im))

/-- {lean}`toPoint P` acts on $`\mathbb{H}` as {lean}`fun z : ℂ => (P.im : ℂ) * z + P.re`. -/
theorem coe_toPoint_smul (P z : ℍ) : ((toPoint P • z : ℍ) : ℂ) = P.im * z + P.re := by
  rw [toPoint, mul_smul, UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.upperRightHom_smul,
    UpperHalfPlane.coe_vadd, coe_dilation_smul, Real.exp_log P.im_pos, add_comm]

/-- {lean}`toPoint P` sends $`I` to {lean}`P`. -/
@[simp]
theorem toPoint_smul_I (P : ℍ) : toPoint P • UpperHalfPlane.I = P := by
  apply UpperHalfPlane.coe_injective
  rw [coe_toPoint_smul, UpperHalfPlane.coe_I]
  apply Complex.ext <;> simp

/-- The inverse of {lean}`toPoint P` acts on $`\mathbb{H}` as
{lean}`fun z : ℂ => (z - P.re) / P.im`. -/
theorem coe_toPoint_inv_smul (P z : ℍ) :
    (((toPoint P)⁻¹ • z : ℍ) : ℂ) = ((z : ℂ) - P.re) / P.im := by
  have h := coe_toPoint_smul P ((toPoint P)⁻¹ • z)
  rw [smul_inv_smul] at h
  rw [eq_div_iff (by exact_mod_cast P.im_pos.ne')]
  linear_combination -h

/-- The derivative of the affine map {lean}`toPoint P` is {lean}`P.im`. -/
theorem smulDeriv_toPoint (P z : ℍ) : smulDeriv (toPoint P) z = P.im := by
  rw [toPoint, smulDeriv_mul, smulDeriv_upperRightHom, smulDeriv_dilation, Real.exp_log P.im_pos,
    one_mul]

/-- The real part of the normalised point {lean}`(toPoint P)⁻¹ • z`. -/
theorem re_toPoint_inv_smul (P z : ℍ) : ((toPoint P)⁻¹ • z : ℍ).re = (z.re - P.re) / P.im := by
  rw [← UpperHalfPlane.coe_re, coe_toPoint_inv_smul, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re,
    Complex.ofReal_re, UpperHalfPlane.coe_re, div_eq_mul_inv]

/-- The norm-square of the normalised point {lean}`(toPoint P)⁻¹ • z`. -/
theorem normSq_toPoint_inv_smul (P z : ℍ) :
    Complex.normSq (((toPoint P)⁻¹ • z : ℍ) : ℂ) = Complex.normSq ((z : ℂ) - P.re) / P.im ^ 2 := by
  rw [coe_toPoint_inv_smul, map_div₀, Complex.normSq_ofReal, sq]

end UpperHalfPlane
