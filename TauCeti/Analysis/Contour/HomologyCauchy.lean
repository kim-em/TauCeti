/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Cauchy.IntegralFormula
import TauCeti.Analysis.Contour.Curve.Distance
import TauCeti.Analysis.Contour.Dixon.FunctionDiff
import TauCeti.Analysis.Contour.Dixon.Liouville
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology Cauchy theorem and integral formula, via Dixon's argument

Let $`f` be holomorphic on an open set $`U` and let $`\gamma` be a closed absolutely continuous
curve in $`U` that is null-homologous there. Dixon's argument in
{module}`TauCeti.Analysis.Contour.Dixon.Liouville`
({name (full := TauCeti.Contour.dixonFunction_eq_zero)}`dixonFunction_eq_zero`) proves that the
glued Dixon function of $`f` along $`\gamma` vanishes identically, and
{module}`TauCeti.Analysis.Contour.Cauchy.IntegralFormula` extracts two algebraic consequences from
its vanishing at a single point
({name (full := TauCeti.Contour.dixonH2_eq_windingNumber_mul_f_of_dixonFunction_eq_zero)}`dixonH2_eq_windingNumber_mul_f_of_dixonFunction_eq_zero`
and
{name (full := TauCeti.Contour.intervalIntegral_deriv_smul_eq_zero_of_dixonFunction_eq_zero)}`intervalIntegral_deriv_smul_eq_zero_of_dixonFunction_eq_zero`).
This file discharges the vanishing hypothesis and records the two resulting statements:

* {forward (full := TauCeti.Contour.cauchyIntegralFormula_nullHomologous)}`cauchyIntegralFormula_nullHomologous`
  — *Cauchy's integral formula in homology form*: for a point $`z` off the curve,
  $`\int_a^b \operatorname{deriv}(\gamma)(t) \cdot \frac{f(\gamma(t))}{\gamma(t) - z}\,dt = 2\pi i \cdot \operatorname{windingNumber}(\gamma, a, b, z) \cdot f(z)`.
* {forward (full := TauCeti.Contour.homologyCauchyTheorem)}`homologyCauchyTheorem` — *the homology
  form of Cauchy's theorem*: $`\int_a^b \operatorname{deriv}(\gamma)(t) \cdot f(\gamma(t))\,dt = 0`.
  The base point off the curve that Dixon's argument needs comes from
  {name (full := TauCeti.Contour.exists_mem_off_curve)}`exists_mem_off_curve`.

Absolute continuity is the natural regularity for the contour integral
$`\int_a^b \operatorname{deriv}(\gamma)(t) \cdot f(\gamma(t))\,dt`: it makes
$`\operatorname{deriv}(\gamma)` interval-integrable and the winding number of a closed curve an
integer off its trace, which is all Dixon's argument uses. It covers every piecewise-$`C^1` curve
({name (scope := "TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous")}`TauCeti.IsPiecewiseC1On.absolutelyContinuousOnInterval`)
and every continuous curve that is differentiable off a countable set with interval-integrable
derivative ({name}`ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable`).

## Provenance

These are the final assembly steps of Dixon's proof, migrated from the AINTLIB LeanModularForms
development (the file DixonTheorem.lean) and restated for the raw curve
$`\gamma : \mathbb{R} \to \mathbb{C}`. See J. D. Dixon, _A brief proof of Cauchy's integral
theorem_, Proc. Amer. Math. Soc. 29 (1971).
-/

public section

open Complex MeasureTheory Set

open scoped Real Interval

namespace TauCeti.Contour

/-- *Cauchy's integral formula, homology form.* Let {lean}`f` be holomorphic on an open set
{lean}`U`, let {lean}`γ` be a closed absolutely continuous curve in {lean}`U` that is
null-homologous there, and let {lean}`z` be a point off the curve. Then

$`\int_a^b \gamma'(t) \cdot \frac{f(\gamma(t))}{\gamma(t) - z}\,dt = 2\pi i \cdot n_z(\gamma) \cdot f(z)`,

where $`n_z(\gamma) = \operatorname{windingNumber}(\gamma, a, b, z)` is the generalized winding
number. The Cauchy-type integral thus determines the winding-weighted value
$`n_z(\gamma) \cdot f z`; it determines {lean}`f z` itself only when $`n_z(\gamma) \ne 0`. The point
{lean}`z` need not lie in {lean}`U`: for $`z \notin U` the winding number vanishes by null-homology
and the formula says that the integral is $`0`.

The companion statement without the Cauchy kernel is
{forward}`TauCeti.Contour.homologyCauchyTheorem`, and the formulas for the derivatives of {lean}`f`
are
{name (scope := "TauCeti.Analysis.Contour.Cauchy.HomologyFormula")}`TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_nullHomologous`.
-/
theorem cauchyIntegralFormula_nullHomologous {f : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b) (hnull : IsNullHomologous γ a b U)
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ z) :
    ∫ t in a..b, deriv γ t • (f (γ t) / (γ t - z))
      = 2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b z * f z := by
  have hderiv_int := hγ.intervalIntegrable_deriv_of_finiteDimensional
  -- Dixon's function vanishes at `z`. On `U` that is the formula, by the `h₁`/`h₂` identity; off
  -- `U` it says that the Cauchy-type integral `dixonH2` vanishes, and so does the winding number.
  have h_zero := dixonFunction_eq_zero hU hf hγ hγU hclosed hnull z
  have hH2 : dixonH2 f γ a b z = 2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b z * f z := by
    by_cases hzU : z ∈ U
    · exact dixonH2_eq_windingNumber_mul_f_of_dixonFunction_eq_zero hγ.continuousOn hzU hoff h_zero
        (cauchy_integrand_intervalIntegrable hf.continuousOn hγ.continuousOn hγU hderiv_int hoff)
        (intervalIntegrable_inv_sub_mul_deriv hγ.continuousOn hoff hderiv_int)
    · rw [dixonFunction_eq_dixonH2 hzU] at h_zero
      rw [h_zero, isNullHomologous_iff.mp hnull z hzU]
      simp
  rw [← hH2, dixonH2_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul, mul_comm]

/-- *The homology Cauchy theorem.* Let {lean}`γ` be a closed absolutely continuous curve on
$`[[a, b]]`, null-homologous in an open set {lean}`Ω` containing it, and let {lean}`f` be
holomorphic on {lean}`Ω`. Then the contour integral of {lean}`f` along {lean}`γ` vanishes:
{lean}`∫ t in a..b, deriv γ t • f (γ t) = 0`. -/
theorem homologyCauchyTheorem {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (γ : ℝ → ℂ) (a b : ℝ)
    (hγ_ac : AbsolutelyContinuousOnInterval γ a b) (hγ : ∀ t ∈ uIcc a b, γ t ∈ Ω)
    (hclosed : γ a = γ b) (hf : DifferentiableOn ℂ f Ω) (hnull : IsNullHomologous γ a b Ω) :
    ∫ t in a..b, deriv γ t • f (γ t) = 0 := by
  have hγ_cont := hγ_ac.continuousOn
  have hderiv_int := hγ_ac.intervalIntegrable_deriv_of_finiteDimensional
  -- Dixon's argument. The compact curve image cannot exhaust the open `Ω`, which gives a base
  -- point `w₀ ∈ Ω` off the curve. The glued Dixon function of `(· - w₀) * f` vanishes identically,
  -- and its vanishing at `w₀` reads `∫ t in a..b, deriv γ t • f (γ t) = 0`.
  -- Mathlib keeps path-connectedness of real vector spaces out of instance search.
  have : PathConnectedSpace ℂ := IsTopologicalAddGroup.pathConnectedSpace
  obtain ⟨w₀, hw₀Ω, hw₀off⟩ := exists_mem_off_curve hΩ hγ_cont hγ
  have hg : DifferentiableOn ℂ (fun z ↦ (z - w₀) * f z) Ω := by
    fun_prop
  exact intervalIntegral_deriv_smul_eq_zero_of_dixonFunction_eq_zero hγ_cont w₀ hw₀Ω hw₀off
    (dixonFunction_eq_zero hΩ hg hγ_ac hγ hclosed hnull w₀)
    (hderiv_int.smul_continuousOn (hf.continuousOn.comp hγ_cont hγ))
    (intervalIntegrable_inv_sub_mul_deriv hγ_cont hw₀off hderiv_int)

end TauCeti.Contour

end
