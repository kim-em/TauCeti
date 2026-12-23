/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.PDE.HeatKernel.HomogeneousSobolev
import TauCeti.Analysis.PDE.HeatKernel.Smoothing
import TauCeti.MeasureTheory.Function.Lp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The gradient of the heat flow of real functions

At a positive time $`t` the heat flow $`e^{t\Delta} f` of a function $`f \in L^p(E; F)`,
$`1 \le p < \infty`, has a weak gradient in $`L^p`. This file records that fact for values in a
Banach space, and for $`p = 2` and values in a real Hilbert space it proves two quantitative
statements with explicit constants, using the Fourier transform. Here $`\|\nabla u\|_2` is the
$`L^2` norm of the pointwise Hilbert–Schmidt norm of a weak derivative $`\nabla u` on the whole
space. It does not depend on the choice of the weak derivative, which is unique almost everywhere.

* The smoothing estimate $`\|\nabla e^{t\Delta} f\|_2 \le (2et)^{-1/2} \|f\|_2` for $`t > 0`. The
  constant is the maximum of $`\rho \exp(-t\rho^2)` over $`\rho \ge 0`
  ({name (scope := "TauCeti.Analysis.SpecialFunctions.Exp.RpowMul")}`TauCeti.isGreatest_rpow_mul_exp_neg_mul_sq`).
* The energy identity $`\int_0^\infty \|\nabla e^{\nu t\Delta} f\|_2^2 \, dt = \|f\|_2^2 / (2\nu)`
  for $`\nu > 0`, in dimension at least one. On the Fourier side it is
  $`\int_0^\infty 4\pi^2\|\xi\|^2 \exp(-8\pi^2\nu\|\xi\|^2 t) \, dt = 1/(2\nu)` for $`\xi \ne 0`.

Both follow from the corresponding statements for functions with values in a complex Hilbert space,
in terms of the homogeneous Sobolev seminorms $`|f|_{\dot H^0}` and $`|f|_{\dot H^1}`, applied to
the complexification of $`f`. With $`F = E` they apply to velocity fields.

## Main declarations

* {forward}`TauCeti.exists_hasWeakFDerivOn_heatSemigroup`: the weak gradient of $`e^{t\Delta} f`, in
  $`L^p`.
* {forward}`TauCeti.eLpNorm_hilbertSchmidtNorm_le_of_hasWeakFDerivOn_heatSemigroup`: the smoothing
  estimate.
* {forward}`TauCeti.lintegral_eLpNorm_hilbertSchmidtNorm_sq_eq_of_hasWeakFDerivOn_heatSemigroup`:
  the energy identity.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 2.3 (the heat equation).
* T. Tao, _254A, Notes 1: Local well-posedness of the Navier–Stokes equations_, 2018 (the energy
  estimates for the heat equation).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

/-- *The weak gradient of the heat flow.* At a positive time {lean}`t`, the heat flow
$`e^{t\Delta} f` of $`f \in L^p(E; F)`, $`1 \le p < \infty`, has a weak derivative in $`L^p` on the
whole space. -/
theorem exists_hasWeakFDerivOn_heatSemigroup [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0) (f : Lp F p (volume : Measure E)) :
    ∃ D : E → E →L[ℝ] F, MemLp D p volume ∧
      HasWeakFDerivOn volume ⊤ (heatSemigroup hp t f) D := by
  obtain ⟨u, hu, hfu⟩ := exists_contDiff_ae_eq_heatSemigroup hp ht f
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  obtain ⟨C, -, hC⟩ :=
    exists_eLpNorm_iteratedFDeriv_le_of_ae_eq_heatSemigroup (E := E) (F := F) 1
  refine ⟨fderiv ℝ u, ?_, hu₁.contDiffOn.hasWeakFDerivOn_fderiv.congr_ae (by simpa using hfu.symm)⟩
  have hmeas : AEStronglyMeasurable (fderiv ℝ u) volume :=
    (hu₁.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hnorm : eLpNorm (fderiv ℝ u) p volume = eLpNorm (iteratedFDeriv ℝ 1 u) p volume :=
    eLpNorm_congr_norm_ae hmeas
      (hu₁.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (norm_iteratedFDeriv_one u).symm)
  exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
    (hnorm.trans_lt ((hC hp ht f hu₁.continuous hfu).trans_lt (by finiteness)))

variable [InnerProductSpace ℝ F] [CompleteSpace F]

/-- For a weak derivative {lean}`D` of the heat flow $`e^{t\Delta} f` of $`f \in L^2(E; F)` at a
positive time, the $`L^2` norm of $`x \mapsto \|D(x)\|_{\mathrm{HS}}` is the seminorm
$`|e^{t\Delta} f_{\mathbb{C}}|_{\dot H^1}`, where $`f_{\mathbb{C}}` is the complexification of
{lean}`f`. -/
private theorem eHomogeneousSobolevNorm_heatSemigroup_one_eq {t : ℝ≥0} (ht : t ≠ 0)
    {f : Lp F 2 (volume : Measure E)} {D : E → E →L[ℝ] F}
    (hD : HasWeakFDerivOn volume ⊤ (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t f) D) :
    eLpNorm (fun x ↦ (D x).hilbertSchmidtNorm) 2 volume =
      Lp.eHomogeneousSobolevNorm (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t
        ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume f)) 1 := by
  obtain ⟨D', hD'₂, hD'⟩ := exists_hasWeakFDerivOn_heatSemigroup ENNReal.ofNat_ne_top ht f
  have hD₂ : MemLp D 2 volume := (memLp_congr_ae (by simpa using hD.ae_eq hD')).2 hD'₂
  rw [← hD.eHomogeneousSobolevNorm_one_eq_eLpNorm_hilbertSchmidtNorm hD₂]
  have h := compLpL_heatSemigroup (p := 2) ENNReal.ofNat_ne_top t
    (WithLp.complexificationOfRealₗᵢ F).toContinuousLinearMap f
  simp only [← LinearIsometry.toContinuousLinearMap_compLpₗᵢ,
    LinearIsometry.coe_toContinuousLinearMap] at h
  rw [h]

/-- *The gradient estimate for the heat flow on $`L^2`.* For $`t > 0` and $`f \in L^2(E; F)`, with
{lean}`F` a real Hilbert space, every weak derivative $`\nabla e^{t\Delta} f` of the heat flow
satisfies $`\|\nabla e^{t\Delta} f\|_2 \le (2et)^{-1/2} \|f\|_2`, with the pointwise Hilbert–Schmidt
norm. -/
theorem eLpNorm_hilbertSchmidtNorm_le_of_hasWeakFDerivOn_heatSemigroup {t : ℝ≥0} (ht : t ≠ 0)
    {f : Lp F 2 (volume : Measure E)} {D : E → E →L[ℝ] F}
    (hD : HasWeakFDerivOn volume ⊤ (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t f) D) :
    eLpNorm (fun x ↦ (D x).hilbertSchmidtNorm) 2 volume ≤
      ENNReal.ofReal ((2 * exp 1 * t) ^ (-(1 / 2) : ℝ)) * ‖f‖ₑ := by
  have h := eHomogeneousSobolevNorm_heatSemigroup_add_le le_rfl zero_le_one ht
    ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume f)
  rw [zero_add, ← eHomogeneousSobolevNorm_heatSemigroup_one_eq ht hD,
    Lp.eHomogeneousSobolevNorm_zero, LinearIsometry.eNorm_map, one_div, inv_rpow (by positivity),
    ← rpow_neg (by positivity)] at h
  exact h

/-- *The energy identity of the heat flow on $`L^2`.* Let $`\nu > 0` and $`f \in L^2(E; F)`, with
{lean}`F` a real Hilbert space and {lean}`E` of dimension at least one. If $`D(t)` is a weak
derivative of $`e^{\nu t\Delta} f` for every $`t > 0`, then
$`\int_0^\infty \|D(t)\|_2^2 \, dt = \|f\|_2^2 / (2\nu)`, with the pointwise Hilbert–Schmidt norm.
-/
theorem lintegral_eLpNorm_hilbertSchmidtNorm_sq_eq_of_hasWeakFDerivOn_heatSemigroup [Nontrivial E]
    {ν : ℝ} (hν : 0 < ν) {f : Lp F 2 (volume : Measure E)} {D : ℝ → E → E →L[ℝ] F}
    (hD : ∀ t, 0 < t → HasWeakFDerivOn volume ⊤
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top (ν * t).toNNReal f) (D t)) :
    ∫⁻ t in Ioi 0, eLpNorm (fun x ↦ (D t x).hilbertSchmidtNorm) 2 volume ^ 2 =
      ENNReal.ofReal (2 * ν)⁻¹ * ‖f‖ₑ ^ 2 := by
  have h := lintegral_eHomogeneousSobolevNorm_heatSemigroup_sq_eq hν le_rfl
    ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 (volume : Measure E) f)
  rw [zero_add, Lp.eHomogeneousSobolevNorm_zero, LinearIsometry.eNorm_map] at h
  rw [← h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [eHomogeneousSobolevNorm_heatSemigroup_one_eq
    (Real.toNNReal_pos.2 (mul_pos hν ht)).ne' (hD t ht)]

end TauCeti
