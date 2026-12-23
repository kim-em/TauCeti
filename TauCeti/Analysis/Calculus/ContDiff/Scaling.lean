/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivative bounds for expanding cutoffs

Subtracting a constant from $`\chi (R^{-1} \cdot \cdot)` leaves every positive-order derivative
unchanged. For $`R \ge 1`, a bound $`B` on the $`i`-th derivative of $`\chi` therefore gives a bound
$`B / R` on the corresponding derivative of the cutoff error. No regularity of $`\chi` is assumed.
Including order zero, the same hypotheses give a uniform bound $`B + \|c\|` after subtracting an
arbitrary constant $`c`.

The $`B / R` estimate is shared by the Sobolev and Schwartz-space cutoff approximations. It is
extracted from the derivative scaling argument in
{module -checked}`TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff`, using
{name}`ContinuousLinearEquiv.norm_iteratedFDeriv_comp_right_le`.

Measured in units of a scale $`h > 0`, the derivatives of a function placed at scale $`h` about a
centre $`x` are those of the function itself:
$`h^i \, \| D^i (\chi(h^{-1} \cdot (\,\cdot\, - x)))(y) \| = \| D^i \chi(h^{-1} \cdot (y - x)) \|`
({forward}`TauCeti.pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub`). This identity is used for
changes of chart in the semiclassical Sobolev norms. A function placed at a larger scale
$`\rho \ge h`, such as a cutoff to a ball of radius comparable to $`\rho`, therefore satisfies the
semiclassical bounds at scale $`h` of the function itself
({forward}`TauCeti.pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub_le`).
-/

public section

namespace TauCeti

open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a positive derivative order and $`R \ge 1`, subtracting a constant from an expanding
cutoff gives a derivative bound $`B / R`, where {lean}`B` bounds that derivative of the cutoff. -/
theorem norm_iteratedFDeriv_comp_inv_smul_sub_const_le {χ : E → F} {i : ℕ} (hi : i ≠ 0)
    {B : ℝ} (hB : ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B) {R : ℝ} (hR : 1 ≤ R) (c : F) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y ↦ χ (R⁻¹ • y) - c) x‖ ≤ B / R := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let g : E ≃L[ℝ] E := .smulLeft (Units.mk0 R⁻¹ (inv_ne_zero hR0.ne'))
  have hgχ : χ ∘ g = fun y ↦ χ (R⁻¹ • y) := by ext; simp [g]
  have hg : ‖(g : E →L[ℝ] E)‖ ≤ R⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun y ↦ by simp [g, norm_smul, abs_of_pos hR0]
  -- The constant disappears after the first derivative.
  rw [iteratedFDeriv_succ_eq_comp_right]
  simp only [fderiv_sub_const]
  -- Scaling by `R⁻¹` is a continuous linear equivalence, so no smoothness of `χ` is needed.
  rw [← iteratedFDeriv_succ_eq_comp_right, ← hgχ]
  refine (g.norm_iteratedFDeriv_comp_right_le χ x (n + 1)).trans ?_
  rw [div_eq_mul_inv, mul_comm B]
  exact mul_le_mul ((pow_le_of_le_one (norm_nonneg _) (hg.trans
    (inv_le_one_of_one_le₀ hR)) hi).trans hg) (hB _) (norm_nonneg _) (inv_pos.2 hR0).le

/-- For any derivative order and $`R \ge 1`, subtracting a constant from an expanding cutoff
gives a derivative bound $`B + \|c\|`, where {lean}`B` bounds that derivative of the cutoff. -/
theorem norm_iteratedFDeriv_comp_inv_smul_sub_const_le_add_norm {χ : E → F} {i : ℕ} {B : ℝ}
    (hB : ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B) {R : ℝ} (hR : 1 ≤ R) (c : F) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y ↦ χ (R⁻¹ • y) - c) x‖ ≤ B + ‖c‖ := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [norm_iteratedFDeriv_zero]
    exact (norm_sub_le _ _).trans (add_le_add (by simpa using hB (R⁻¹ • x)) le_rfl)
  · exact (norm_iteratedFDeriv_comp_inv_smul_sub_const_le hi hB hR c x).trans
      ((div_le_self ((norm_nonneg _).trans (hB 0)) hR).trans (le_add_of_nonneg_right
        (norm_nonneg c)))

/-- Measured in units of a scale $`h > 0`, the {lean}`i`-th derivative of a function placed at scale
{lean}`h` about a centre {lean}`x`, $`y \mapsto \chi (h^{-1} \cdot (y - x))`, has the norm of the
{lean}`i`-th derivative of {lean}`χ` at the corresponding point. No regularity of {lean}`χ` is
assumed. -/
theorem pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub (χ : E → F) {h : ℝ} (hh : 0 < h) (x : E)
    (i : ℕ) (y : E) :
    h ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ χ (h⁻¹ • (y - x))) y‖ =
      ‖iteratedFDeriv ℝ i χ (h⁻¹ • (y - x))‖ := by
  rw [iteratedFDeriv_comp_sub (f := fun w ↦ χ (h⁻¹ • w)), norm_iteratedFDeriv_comp_const_smul]
  simp [abs_of_pos hh, hh.ne']

/-- At every scale $`h \le \rho`, a function placed at scale {lean}`ρ` about a centre {lean}`x`,
$`y \mapsto \chi (\rho^{-1} \cdot (y - x))`, obeys the bound of {lean}`χ` in units of {lean}`h`: if
$`\|D^i \chi\| \le B` everywhere, then $`h^i \|D^i (\chi (\rho^{-1} \cdot (\cdot - x)))\| \le B`
everywhere. No regularity of {lean}`χ` is assumed. -/
theorem pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub_le (χ : E → F) {h ρ B : ℝ} (hh : 0 < h)
    (hρ : h ≤ ρ) (x : E) {i : ℕ} (hB : ∀ z, ‖iteratedFDeriv ℝ i χ z‖ ≤ B) (y : E) :
    h ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ χ (ρ⁻¹ • (y - x))) y‖ ≤ B :=
  calc h ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ χ (ρ⁻¹ • (y - x))) y‖
      ≤ ρ ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ χ (ρ⁻¹ • (y - x))) y‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hρ i) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ i χ (ρ⁻¹ • (y - x))‖ :=
        pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub χ (hh.trans_le hρ) x i y
    _ ≤ B := hB _

end TauCeti
