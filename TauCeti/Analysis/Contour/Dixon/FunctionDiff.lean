/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Dixon.Def
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Dixon.H1Diff
import TauCeti.Analysis.Contour.Dixon.H2.Diff
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dixon function is entire

Dixon's glued function {forward_lean (ns := TauCeti.Contour)}`dixonFunction f U γ a b` — equal to
{forward_lean (ns := TauCeti.Contour)}`dixonH1` on $`U` and
{forward_lean (ns := TauCeti.Contour)}`dixonH2` off $`U` — is complex-differentiable on all of
$`\mathbb{C}` when $`f` is holomorphic on the open set $`U` and the curve $`\gamma` lives in $`U`,
is null-homologous there, and is absolutely continuous. On $`U` it agrees with the holomorphic
{forward_lean (ns := TauCeti.Contour)}`dixonH1`; off $`U` (hence off the curve) it agrees with the
holomorphic {forward_lean (ns := TauCeti.Contour)}`dixonH2`, and the two pieces match across
$`\partial U` because the winding number vanishes there, so the $`h_1`/$`h_2` identity collapses.

## Main results

* {forward}`TauCeti.Contour.differentiable_dixonFunction` —
  {forward_lean (ns := TauCeti.Contour)}`dixonFunction f U γ a b` is entire for a null-homologous
  absolutely continuous curve. It is built from a private gluing core that takes the off-$`U`
  winding-vanishing hypothesis directly, which the null-homologous case then discharges.
* {forward}`TauCeti.Contour.dixonFunction_eq_dixonH2_of_windingNumber_zero` — off the curve with
  winding number $`0` and the Cauchy integrand integrable,
  {forward_lean (ns := TauCeti.Contour)}`dixonFunction` equals
  {forward_lean (ns := TauCeti.Contour)}`dixonH2` (the pointwise gluing fact used here and
  downstream).
* {forward}`TauCeti.Contour.cauchy_integrand_intervalIntegrable` — the
  {forward_lean (ns := TauCeti.Contour)}`dixonH2` integrand
  $`f(\gamma \cdot) / (\gamma \cdot - w) \cdot \operatorname{deriv}(\gamma)` is interval-integrable
  for $`w` off the curve (discharges the integrand hypothesis above, needing only $`f` continuous on
  $`U`).

This is the analyticity input to the Liouville step of Dixon's proof of the homology form of
Cauchy's theorem, recorded as
{name (scope := "TauCeti.Analysis.Contour.HomologyCauchy")}`TauCeti.Contour.homologyCauchyTheorem`.

## Provenance

Adapted from the source's differentiability lemma for Dixon's function in the file DixonDiff.lean of
the AINTLIB LeanModularForms development, restated for a raw $`\gamma : \mathbb{R} \to \mathbb{C}`
on an oriented interval. See J. D. Dixon, *A brief proof of Cauchy's integral theorem* (1971).
-/

public section

open Complex MeasureTheory Set

open scoped Real Interval Topology

namespace TauCeti.Contour

section

variable {f : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ}

/-- *The Cauchy-type integrand is interval-integrable.*
$`f(\gamma \cdot) / (\gamma \cdot - w) \cdot \operatorname{deriv}(\gamma)` is interval-integrable
for {lean}`w` off the curve: a continuous factor (using {lean}`f` continuous on
$`U \supseteq \gamma`, {lean}`γ` continuous, and {lean}`γ` avoiding {lean}`w`) times the
interval-integrable derivative. This is the integrand of {lean}`dixonH2 f γ a b w`, and supplies the
Cauchy-integrand integrability (h_cauchy_int) hypothesis of
{name}`dixonH1_eq_dixonH2_sub_windingNumber_mul_f` and of
{forward}`dixonFunction_eq_dixonH2_of_windingNumber_zero`; in Dixon's application {lean}`f` is
holomorphic on {lean}`U`, but only continuity is used here. -/
theorem cauchy_integrand_intervalIntegrable (hf : ContinuousOn f U)
    (hγ_cont : ContinuousOn γ (uIcc a b)) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b)
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ w) :
    IntervalIntegrable (fun t ↦ f (γ t) / (γ t - w) * deriv γ t) volume a b :=
  hderiv_int.continuousOn_mul (((hf.comp hγ_cont hγU).div
    (hγ_cont.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr (hoff t ht)))

/-- *Off the curve with vanishing winding number, {name}`dixonFunction` equals {name}`dixonH2`.* For
{lean}`w` off the curve with {lean}`windingNumber γ a b w = 0` and the Cauchy integrand
$`f(\gamma \cdot) / (\gamma \cdot - w) \cdot \operatorname{deriv}(\gamma)` interval-integrable, the
two branches of {name}`dixonFunction` agree: on {lean}`U` the $`h_1`/$`h_2` identity collapses
because the winding term vanishes, and off {lean}`U` it is {name}`dixonH2` by definition. Only
integrability is needed, not holomorphy of {lean}`f`; when {lean}`f` is differentiable on
$`U \supseteq \gamma` the integrand hypothesis is discharged by
{name}`cauchy_integrand_intervalIntegrable`. This is the pointwise gluing fact shared by the
analyticity of {name}`dixonFunction` and its vanishing at infinity. -/
theorem dixonFunction_eq_dixonH2_of_windingNumber_zero (hγ_cont : ContinuousOn γ (uIcc a b))
    (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b)
    (h_cauchy_int : IntervalIntegrable (fun t ↦ f (γ t) / (γ t - w) * deriv γ t) volume a b)
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ w) (hwn : windingNumber γ a b w = 0) :
    dixonFunction f U γ a b w = dixonH2 f γ a b w := by
  by_cases hw : w ∈ U
  · rw [dixonFunction_eq_dixonH1 hw, dixonH1_eq_dixonH2_sub_windingNumber_mul_f hγ_cont hoff
      h_cauchy_int (intervalIntegrable_inv_sub_mul_deriv hγ_cont hoff hderiv_int), hwn]
    ring
  · rw [dixonFunction_eq_dixonH2 hw]

/-- *Analytic gluing of the Dixon function.* If {lean}`f` is differentiable on the open set
{lean}`U`, the curve {lean}`γ` is continuous on {lean}`uIcc a b` with image in {lean}`U` and
interval-integrable derivative, and around every point $`w \notin U` the winding number vanishes on
an entire ball that stays off the curve, then {lean}`dixonFunction f U γ a b` is
complex-differentiable on all of $`\mathbb{C}`. On {lean}`U` it agrees with the holomorphic
{name}`dixonH1`; off {lean}`U` (hence off the curve) it agrees with the holomorphic {name}`dixonH2`,
and the two pieces match across $`\partial U` because the local winding hypothesis collapses the
$`h_1`/$`h_2` identity. This is the gluing core; {forward}`differentiable_dixonFunction` discharges
the local hypothesis for a null-homologous closed curve. -/
private theorem differentiable_dixonFunction_of_windingNumber_zero_near (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hγ_cont : ContinuousOn γ (uIcc a b))
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b)
    (h_local : ∀ w ∉ U, ∃ ε > 0, ∀ w' ∈ Metric.ball w ε,
      (∀ t ∈ uIcc a b, γ t ≠ w') ∧ windingNumber γ a b w' = 0) :
    Differentiable ℂ (dixonFunction f U γ a b) := by
  intro w
  by_cases hw : w ∈ U
  · refine ((differentiableOn_dixonH1 hU hf hγ_cont hγU hderiv_int).differentiableAt
      (hU.mem_nhds hw)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hw] with w' hw' using dixonFunction_eq_dixonH1 hw'
  · have hoff : ∀ t ∈ uIcc a b, γ t ≠ w := fun t ht heq ↦ hw (heq ▸ hγU t ht)
    obtain ⟨ε, hε_pos, h_ball⟩ := h_local w hw
    refine (hasDerivAt_dixonH2 (f := f) hγ_cont hoff).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds w hε_pos] with w' hw'
    obtain ⟨hoff', hwz'⟩ := h_ball w' hw'
    exact dixonFunction_eq_dixonH2_of_windingNumber_zero hγ_cont hderiv_int
      (cauchy_integrand_intervalIntegrable hf.continuousOn hγ_cont hγU hderiv_int hoff') hoff' hwz'

/-- *The Dixon function is entire.* For {lean}`f` differentiable on the open set {lean}`U` and an
absolutely continuous curve {lean}`γ` with image in {lean}`U` that is null-homologous in {lean}`U`,
the glued function {lean}`dixonFunction f U γ a b` is complex-differentiable on all of
$`\mathbb{C}`. Closedness of {lean}`γ` is not needed here: it follows from null-homology about any
point outside {lean}`U`, and there is no such point when $`U = \mathbb{C}`. -/
theorem differentiable_dixonFunction (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (h_null : IsNullHomologous γ a b U) :
    Differentiable ℂ (dixonFunction f U γ a b) :=
  differentiable_dixonFunction_of_windingNumber_zero_near hU hf hγ.continuousOn hγU
    hγ.intervalIntegrable_deriv_of_finiteDimensional
    fun w hw ↦ hγ.exists_ball_windingNumber_zero
      (fun t ht heq ↦ hw (heq ▸ hγU t ht)) ((isNullHomologous_iff.mp h_null) w hw)

end

end TauCeti.Contour
