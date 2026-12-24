/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Cauchy
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for Hardy spaces of the upper half-plane

The function $`F(z) = 1 / (z + i)` is in $`H^2(\mathbb{C}_+)`
({forward (full := TauCeti.Examples.Hardy.memUpperHalfPlaneHardy_two_inv_add_I)}`memUpperHalfPlaneHardy_two_inv_add_I`).
On the line $`\operatorname{Im} z = y > 0`, $`|F(x + iy)|^2 = 1 / (x^2 + (y + 1)^2)` is
$`\pi / (y + 1)` times the Poisson kernel $`P((y + 1) i, x)`, so
$`\int |F(x + iy)|^2 \, dx = \pi / (y + 1)`
({forward (full := TauCeti.Examples.Hardy.eLpNorm_inv_add_I_add_mul_I)}`eLpNorm_inv_add_I_add_mul_I`),
and the supremum over $`y > 0` is $`\|F\|^2 = \pi`
({forward (full := TauCeti.Examples.Hardy.upperHalfPlaneHardyNorm_two_inv_add_I_sq)}`upperHalfPlaneHardyNorm_two_inv_add_I_sq`).

The product of $`F` with itself has boundary integral $`\int dx / (x + i)^2 = 0`
({forward (full := TauCeti.Examples.Hardy.integral_inv_ofReal_add_I_sq)}`integral_inv_ofReal_add_I_sq`),
as the product law for $`H^2(\mathbb{C}_+)` requires: $`-1 / (x + i)` is a primitive tending to $`0`
at both ends.

The Cauchy point bound $`|F(z)|^2 \le \|F\|^2 / (4\pi \operatorname{Im} z)` of
{name}`TauCeti.MemUpperHalfPlaneHardy.norm_sq_le` is attained by $`F` at $`z = i`: both sides are
$`1 / 4`
({forward (full := TauCeti.Examples.Hardy.norm_inv_I_add_I_sq_eq_and_upperHalfPlaneHardyNorm_two_inv_add_I_sq_div_eq)}`norm_inv_I_add_I_sq_eq_and_upperHalfPlaneHardyNorm_two_inv_add_I_sq_div_eq`).
-/

public section

noncomputable section

namespace TauCeti.Examples.Hardy

open Complex Filter MeasureTheory Set Topology
open scoped Real ENNReal

/-- On the line $`\operatorname{Im} z = y`,
$`|1 / (x + iy + i)|^2 = (\pi / (y + 1)) P((y + 1) i, x)`.
-/
private theorem enorm_inv_add_I_rpow_two {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ‖((x : ℂ) + y * I + I)⁻¹‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (π / (y + 1) * upperHalfPlanePoissonKernel (x + ((y + 1 : ℝ) : ℂ) * I) 0) := by
  have h : ‖((x : ℂ) + y * I + I)⁻¹‖ ^ 2 =
      π / (y + 1) * upperHalfPlanePoissonKernel (x + ((y + 1 : ℝ) : ℂ) * I) 0 := by
    rw [norm_inv, inv_pow, Complex.sq_norm, normSq_apply, upperHalfPlanePoissonKernel_add_mul_I_eq]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    field_simp
    ring
  rw [← h, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

/-- *The $`L^2` norm of $`1 / (z + i)` on a horizontal line*: for $`y > 0`,
$`\|1 / (\cdot + iy + i)\|_{L^2(\mathbb{R})} = \sqrt{\pi / (y + 1)}`. -/
theorem eLpNorm_inv_add_I_add_mul_I {y : ℝ} (hy : 0 < y) :
    eLpNorm (fun x : ℝ ↦ ((x : ℂ) + y * I + I)⁻¹) 2 = ENNReal.ofReal √(π / (y + 1)) := by
  have hb : 0 < y + 1 := by linarith
  have hc : 0 ≤ π / (y + 1) := (div_pos Real.pi_pos hb).le
  set g : ℝ → ℝ := fun x ↦
    π / (y + 1) * upperHalfPlanePoissonKernel (x + ((y + 1 : ℝ) : ℂ) * I) 0
  have hg_int : Integrable g :=
    (integrable_upperHalfPlanePoissonKernel_add_mul_I (y + 1) 0).const_mul _
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg hc (upperHalfPlanePoissonKernel_nonneg (by simpa using hb.le) 0)
  have hg : ∫ x, g x = π / (y + 1) := by
    simp only [g, integral_const_mul, integral_upperHalfPlanePoissonKernel_add_mul_I hb, mul_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (by fun_prop)]
  simp_rw [ENNReal.toReal_ofNat, enorm_inv_add_I_rpow_two hy]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg), hg,
    ENNReal.ofReal_rpow_of_nonneg hc (by norm_num), Real.sqrt_eq_rpow, one_div]

/-- *$`\|1 / (z + i)\|_{H^2} = \sqrt{\pi}`*. -/
theorem upperHalfPlaneHardyNorm_two_inv_add_I :
    upperHalfPlaneHardyNorm 2 (fun z : ℂ ↦ (z + I)⁻¹) = ENNReal.ofReal √π := by
  refine le_antisymm (upperHalfPlaneHardyNorm_le_iff.2 fun y hy ↦ ?_) ?_
  · rw [eLpNorm_inv_add_I_add_mul_I hy]
    gcongr
    exact div_le_self Real.pi_pos.le (by linarith)
  · have hc : ContinuousAt (fun y : ℝ ↦ ENNReal.ofReal √(π / (y + 1))) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp (f := fun y : ℝ ↦ √(π / (y + 1)))
        (by fun_prop (disch := norm_num))
    have hlim : Tendsto (fun y : ℝ ↦ ENNReal.ofReal √(π / (y + 1))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal √π)) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
    rw [← eLpNorm_inv_add_I_add_mul_I hy]
    exact eLpNorm_le_upperHalfPlaneHardyNorm (F := fun z : ℂ ↦ (z + I)⁻¹) 2 hy

/-- *$`\|1 / (z + i)\|^2_{H^2} = \pi`*. -/
theorem upperHalfPlaneHardyNorm_two_inv_add_I_sq :
    upperHalfPlaneHardyNorm 2 (fun z : ℂ ↦ (z + I)⁻¹) ^ 2 = ENNReal.ofReal π := by
  rw [upperHalfPlaneHardyNorm_two_inv_add_I, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt Real.pi_pos.le]

/-- *$`1 / (z + i)` is in $`H^2(\mathbb{C}_+)`*. -/
theorem memUpperHalfPlaneHardy_two_inv_add_I :
    MemUpperHalfPlaneHardy 2 (fun z : ℂ ↦ (z + I)⁻¹) :=
  (memUpperHalfPlaneHardy_iff _ _).2
    ⟨differentiableOn_inv_add_I_im_nonneg.mono fun _ hz ↦ mem_ofPred.2 (le_of_lt hz), by
      rw [upperHalfPlaneHardyNorm_two_inv_add_I]
      exact ENNReal.ofReal_lt_top⟩

/-- *$`\int dx / (x + i)^2 = 0`*: the boundary integral of the square of
$`1 / (z + i) \in H^2(\mathbb{C}_+)` vanishes, as the product law requires. -/
theorem integral_inv_ofReal_add_I_sq : ∫ x : ℝ, (((x : ℂ) + I) ^ 2)⁻¹ = 0 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ -((x : ℂ) + I)⁻¹) ((((x : ℂ) + I) ^ 2)⁻¹) x :=
    fun x ↦ by
    have h := ((hasDerivAt_id (x : ℂ)).add_const I).inv (add_I_ne_zero_of_im_nonneg (by simp))
    convert (h.comp_ofReal (z := x)).neg using 1
    · ext; simp
    · simp [neg_div]
  have hnorm : ∀ x : ℝ, ‖(((x : ℂ) + I) ^ 2)⁻¹‖ = (1 + x ^ 2)⁻¹ := fun x ↦ by
    rw [norm_inv, norm_pow, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have hint : Integrable fun x : ℝ ↦ (((x : ℂ) + I) ^ 2)⁻¹ := by
    refine integrable_inv_one_add_sq.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [hnorm]
  have hlim : ∀ l : Filter ℝ, Tendsto (fun x : ℝ ↦ |x|) l atTop →
      Tendsto (fun x : ℝ ↦ -((x : ℂ) + I)⁻¹) l (𝓝 0) := fun l hl ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_neg, norm_inv]
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun x ↦ ?_) hl)
    simpa using Complex.abs_re_le_norm ((x : ℂ) + I)
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint (hlim _ tendsto_abs_atBot_atTop)
    (hlim _ tendsto_abs_atTop_atTop)]
  simp

/-- *The Cauchy point bound is attained*: for $`F(z) = 1 / (z + i)` at $`z = i`,
$`|F(i)|^2 = 1 / 4 = \|F\|^2 / (4\pi \operatorname{Im} i)`, the bound of
{name}`TauCeti.MemUpperHalfPlaneHardy.norm_sq_le`. -/
theorem norm_inv_I_add_I_sq_eq_and_upperHalfPlaneHardyNorm_two_inv_add_I_sq_div_eq :
    ‖(I + I)⁻¹‖ ^ 2 = 1 / 4 ∧
      (upperHalfPlaneHardyNorm 2 (fun z : ℂ ↦ (z + I)⁻¹)).toReal ^ 2 / (4 * π * I.im) = 1 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [← two_mul]
    norm_num
  · rw [upperHalfPlaneHardyNorm_two_inv_add_I, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt Real.pi_pos.le, I_im, mul_one]
    field_simp

/-- The Cauchy point bound for `1 / (z + i)` at `z = i`, as an instance of
`TauCeti.MemUpperHalfPlaneHardy.norm_sq_le`. -/
example : ‖(I + I)⁻¹‖ ^ 2 ≤
    (upperHalfPlaneHardyNorm 2 (fun z : ℂ ↦ (z + I)⁻¹)).toReal ^ 2 / (4 * π * I.im) :=
  memUpperHalfPlaneHardy_two_inv_add_I.norm_sq_le (z := I) (by simp)

end TauCeti.Examples.Hardy
