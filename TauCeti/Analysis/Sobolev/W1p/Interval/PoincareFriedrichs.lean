/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Interval.OneEndpoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Oscillation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.Poincare.SharpConstant
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Wirtinger
import scripts.DocRoles

set_option doc.verso true

/-!
# The sharp Poincaré–Friedrichs constant of an interval with one Dirichlet endpoint

On a bounded interval $`(a, b)` of length $`L = b - a`, every $`u \in H^1(a, b)` vanishing at $`a`
satisfies

$`(\pi / (2 L))^2 \|u\|^2_{L^2(a,b)} \le \|u'\|^2_{L^2(a,b)}`,

and the constant is attained by $`u(t) = \sin (\pi (t - a) / (2 L))`. So the optimal constant $`C`
in the Poincaré–Friedrichs inequality $`\|u\|_{L^2} \le C \|u'\|_{L^2}` on $`H^1_{\{a\}}(a, b)` is
$`2 L / \pi`, below the constant $`L` that holds for every exponent
({name}`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_intervalTraceL_fst_eq_zero`). The same holds
with the roles of the endpoints exchanged, the extremal function being
$`\cos (\pi (t - a) / (2 L))`. The constant $`(\pi / (2 L))^2` is the first eigenvalue of $`-u''`
with $`u(a) = 0`, $`u'(b) = 0`; it lies between the Neumann value $`0` and the Dirichlet value
$`(\pi / L)^2`
({name (scope := "TauCeti.Analysis.PDE.Spectrum.Interval.Basic")}`TauCeti.PDE.isGreatest_mul_norm_value_sq_le_energyFormH1_intervalDomain`).

The inequality is Wirtinger's inequality for the absolutely continuous representative
({name}`AbsolutelyContinuousOnInterval.mul_integral_sq_le_integral_deriv_sq_of_eq_zero_left`), whose
derivative is the weak gradient almost everywhere. Its optimality comes from the explicit extremal
functions, whose norms are computed from $`\int \sin^2 = \int \cos^2 = L / 2` over a quarter period.

## Main declarations

* {forward}`TauCeti.W1p.mul_norm_value_sq_le_norm_gradient_sq_of_intervalTraceL_fst_eq_zero` and
  {forward}`TauCeti.W1p.mul_norm_value_sq_le_norm_gradient_sq_of_intervalTraceL_snd_eq_zero`: the
  inequality on $`H^1(a, b)` for classes vanishing at $`a`, respectively at $`b`.
* {forward}`TauCeti.W1p.isGreatest_mul_norm_value_sq_le_norm_gradient_sq_singleton_left` and
  {forward}`TauCeti.W1p.isGreatest_mul_norm_value_sq_le_norm_gradient_sq_singleton_right`:
  $`(\pi / (2 L))^2` is the best constant in $`C \|u\|^2 \le \|u'\|^2` on $`H^1_{\{a\}}(a, b)` and
  on $`H^1_{\{b\}}(a, b)`.
* {forward}`TauCeti.W1p.isLeast_norm_value_le_mul_norm_gradient_singleton_left` and
  {forward}`TauCeti.W1p.isLeast_norm_value_le_mul_norm_gradient_singleton_right`: $`2 L / \pi` is
  the optimal Poincaré–Friedrichs constant on these spaces.

## References

* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_, §8.4,
  Example 5 (a boundary condition at one endpoint only) and §8.6 (the Sturm–Liouville problem).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Real

namespace TauCeti.W1p

variable {a b : ℝ}

/-- *The sharp Poincaré–Friedrichs inequality on an interval, vanishing at {lean}`a`.* If the
continuous representative of $`u \in H^1(a, b)` vanishes at {lean}`a`, then
$`(\pi / (2 (b - a)))^2 \|u\|^2_{L^2(a,b)} \le \|u'\|^2_{L^2(a,b)}`. -/
theorem mul_norm_value_sq_le_norm_gradient_sq_of_intervalTraceL_fst_eq_zero (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hu : (intervalTraceL hab u).1 = 0) :
    (π / (2 * (b - a))) ^ 2 * ‖value u‖ ^ 2 ≤ ‖gradient u‖ ^ 2 := by
  rw [norm_value_sq_eq_integral_intervalRepresentativeL hab,
    norm_gradient_sq_eq_integral_deriv_intervalRepresentativeL hab]
  refine (absolutelyContinuousOnInterval_intervalRepresentativeL hab u)
    |>.mul_integral_sq_le_integral_deriv_sq_of_eq_zero_left hab ?_
      (intervalIntegrable_deriv_intervalRepresentativeL_sq hab u)
  rw [projIcc_left]
  rwa [intervalTraceL_apply] at hu

/-- *The sharp Poincaré–Friedrichs inequality on an interval, vanishing at {lean}`b`.* If the
continuous representative of $`u \in H^1(a, b)` vanishes at {lean}`b`, then
$`(\pi / (2 (b - a)))^2 \|u\|^2_{L^2(a,b)} \le \|u'\|^2_{L^2(a,b)}`. -/
theorem mul_norm_value_sq_le_norm_gradient_sq_of_intervalTraceL_snd_eq_zero (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hu : (intervalTraceL hab u).2 = 0) :
    (π / (2 * (b - a))) ^ 2 * ‖value u‖ ^ 2 ≤ ‖gradient u‖ ^ 2 := by
  rw [norm_value_sq_eq_integral_intervalRepresentativeL hab,
    norm_gradient_sq_eq_integral_deriv_intervalRepresentativeL hab]
  refine (absolutelyContinuousOnInterval_intervalRepresentativeL hab u)
    |>.mul_integral_sq_le_integral_deriv_sq_of_eq_zero_right hab ?_
      (intervalIntegrable_deriv_intervalRepresentativeL_sq hab u)
  rw [projIcc_right]
  rwa [intervalTraceL_apply] at hu

/-! ### Optimality of the constant -/

/-- The class of $`\sin (\pi (t - a) / (2 (b - a)))` lies in $`H^1_{\{a\}}(a, b)`, is nonzero, and
has $`\|u'\|^2 = (\pi / (2 (b - a)))^2 \|u\|^2`. -/
private theorem exists_mem_singleton_left_norm_gradient_sq_eq (hab : a < b) :
    ∃ u ∈ w1pVanishingOnSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 {a},
      0 < ‖value u‖ ^ 2 ∧ ‖gradient u‖ ^ 2 = (π / (2 * (b - a))) ^ 2 * ‖value u‖ ^ 2 := by
  obtain ⟨hs, hc⟩ := integral_sin_sq_and_integral_cos_sq_quarter_period hab
  set k := π / (2 * (b - a))
  obtain ⟨u, hrep, hv, hg⟩ := exists_intervalRepresentativeL_eq_of_contDiff (p := 2) hab
    (f := fun t ↦ Real.sin (k * (t - a))) (by fun_prop)
  replace hv := norm_value_sq_eq_intervalIntegral_of_ae_eq hab hv
  replace hg := norm_gradient_sq_eq_intervalIntegral_of_ae_eq hab hg
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [mem_w1pVanishingOnSubmodule_singleton_iff_intervalTraceL_fst_eq_zero (by simp) hab,
      intervalTraceL_apply, hrep ⟨a, left_mem_Icc.2 hab.le⟩]
    simp
  · rw [hv, hs]
    linarith
  · simp_rw [hg, hv, deriv_comp_sub_const (f := fun s ↦ Real.sin (k * s)), deriv_sin_mul,
      mul_pow]
    rw [intervalIntegral.integral_const_mul, hc, hs]

/-- The class of $`\cos (\pi (t - a) / (2 (b - a)))` lies in $`H^1_{\{b\}}(a, b)`, is nonzero, and
has $`\|u'\|^2 = (\pi / (2 (b - a)))^2 \|u\|^2`. -/
private theorem exists_mem_singleton_right_norm_gradient_sq_eq (hab : a < b) :
    ∃ u ∈ w1pVanishingOnSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 {b},
      0 < ‖value u‖ ^ 2 ∧ ‖gradient u‖ ^ 2 = (π / (2 * (b - a))) ^ 2 * ‖value u‖ ^ 2 := by
  obtain ⟨hs, hc⟩ := integral_sin_sq_and_integral_cos_sq_quarter_period hab
  have hkb : π / (2 * (b - a)) * (b - a) = π / 2 := by
    field_simp
  set k := π / (2 * (b - a))
  obtain ⟨u, hrep, hv, hg⟩ := exists_intervalRepresentativeL_eq_of_contDiff (p := 2) hab
    (f := fun t ↦ Real.cos (k * (t - a))) (by fun_prop)
  replace hv := norm_value_sq_eq_intervalIntegral_of_ae_eq hab hv
  replace hg := norm_gradient_sq_eq_intervalIntegral_of_ae_eq hab hg
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [mem_w1pVanishingOnSubmodule_singleton_iff_intervalTraceL_snd_eq_zero (by simp) hab,
      intervalTraceL_apply, hrep ⟨b, right_mem_Icc.2 hab.le⟩]
    simp [hkb]
  · rw [hv, hc]
    linarith
  · simp_rw [hg, hv, deriv_comp_sub_const (f := fun s ↦ Real.cos (k * s)), deriv_cos_mul,
      neg_sq, mul_pow]
    rw [intervalIntegral.integral_const_mul, hc, hs]

/-- *The sharp Poincaré–Friedrichs inequality on $`H^1_{\{a\}}(a, b)`, Rayleigh form.* The best
constant $`C` with $`C \|u\|^2_{L^2} \le \|u'\|^2_{L^2}` for every $`u \in H^1(a, b)` vanishing at
{lean}`a` is $`(\pi / (2 (b - a)))^2`, attained by $`\sin (\pi (t - a) / (2 (b - a)))`. -/
theorem isGreatest_mul_norm_value_sq_le_norm_gradient_sq_singleton_left (hab : a < b) :
    IsGreatest {C : ℝ | ∀ u ∈ w1pVanishingOnSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 {a},
      C * ‖value u‖ ^ 2 ≤ ‖gradient u‖ ^ 2} ((π / (2 * (b - a))) ^ 2) := by
  obtain ⟨u, hu, hu0, hgu⟩ := exists_mem_singleton_left_norm_gradient_sq_eq hab
  exact isGreatest_mul_norm_value_sq_le_norm_gradient_sq_of_eq (fun v hv ↦
    mul_norm_value_sq_le_norm_gradient_sq_of_intervalTraceL_fst_eq_zero hab
      (intervalTraceL_fst_eq_zero_of_mem_w1pVanishingOnSubmodule_singleton hab hv)) hu hu0 hgu

/-- *The sharp Poincaré–Friedrichs inequality on $`H^1_{\{b\}}(a, b)`, Rayleigh form.* The best
constant $`C` with $`C \|u\|^2_{L^2} \le \|u'\|^2_{L^2}` for every $`u \in H^1(a, b)` vanishing at
{lean}`b` is $`(\pi / (2 (b - a)))^2`, attained by $`\cos (\pi (t - a) / (2 (b - a)))`. -/
theorem isGreatest_mul_norm_value_sq_le_norm_gradient_sq_singleton_right (hab : a < b) :
    IsGreatest {C : ℝ | ∀ u ∈ w1pVanishingOnSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 {b},
      C * ‖value u‖ ^ 2 ≤ ‖gradient u‖ ^ 2} ((π / (2 * (b - a))) ^ 2) := by
  obtain ⟨u, hu, hu0, hgu⟩ := exists_mem_singleton_right_norm_gradient_sq_eq hab
  exact isGreatest_mul_norm_value_sq_le_norm_gradient_sq_of_eq (fun v hv ↦
    mul_norm_value_sq_le_norm_gradient_sq_of_intervalTraceL_snd_eq_zero hab
      (intervalTraceL_snd_eq_zero_of_mem_w1pVanishingOnSubmodule_singleton hab hv)) hu hu0 hgu

/-- *The optimal Poincaré–Friedrichs constant of $`H^1_{\{a\}}(a, b)`.* The least $`C \ge 0` with
$`\|u\|_{L^2} \le C \|u'\|_{L^2}` for every $`u \in H^1(a, b)` vanishing at {lean}`a` is
$`2 (b - a) / \pi`. -/
theorem isLeast_norm_value_le_mul_norm_gradient_singleton_left (hab : a < b) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ u ∈ w1pVanishingOnSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 {a},
      ‖value u‖ ≤ C * ‖gradient u‖} (2 * (b - a) / π) := by
  obtain ⟨u, hu, hu0, hgu⟩ := exists_mem_singleton_left_norm_gradient_sq_eq hab
  rw [← inv_div]
  exact isLeast_norm_value_le_mul_norm_gradient_of_eq (div_pos Real.pi_pos (by linarith))
    (fun v hv ↦ mul_norm_value_sq_le_norm_gradient_sq_of_intervalTraceL_fst_eq_zero hab
      (intervalTraceL_fst_eq_zero_of_mem_w1pVanishingOnSubmodule_singleton hab hv)) hu hu0 hgu

/-- *The optimal Poincaré–Friedrichs constant of $`H^1_{\{b\}}(a, b)`.* The least $`C \ge 0` with
$`\|u\|_{L^2} \le C \|u'\|_{L^2}` for every $`u \in H^1(a, b)` vanishing at {lean}`b` is
$`2 (b - a) / \pi`. -/
theorem isLeast_norm_value_le_mul_norm_gradient_singleton_right (hab : a < b) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ u ∈ w1pVanishingOnSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 {b},
      ‖value u‖ ≤ C * ‖gradient u‖} (2 * (b - a) / π) := by
  obtain ⟨u, hu, hu0, hgu⟩ := exists_mem_singleton_right_norm_gradient_sq_eq hab
  rw [← inv_div]
  exact isLeast_norm_value_le_mul_norm_gradient_of_eq (div_pos Real.pi_pos (by linarith))
    (fun v hv ↦ mul_norm_value_sq_le_norm_gradient_sq_of_intervalTraceL_snd_eq_zero hab
      (intervalTraceL_snd_eq_zero_of_mem_w1pVanishingOnSubmodule_singleton hab hv)) hu hu0 hgu

end TauCeti.W1p
