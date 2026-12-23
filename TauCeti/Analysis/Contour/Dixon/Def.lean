/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import Mathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.Calculus.DSlope.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Dixon's $`h_1` and $`h_2` functions and their defining identity

Dixon's proof of the homology form of Cauchy's theorem hinges on a single auxiliary function that is
analytic on all of $`\mathbb{C}`. This file records its two constituent integrals and the algebraic
identity relating them; the analyticity, boundedness, and Liouville steps are developed downstream.

For a curve $`\gamma : \mathbb{R} \to \mathbb{C}` on the oriented interval with endpoints $`a`, $`b`
and a function $`f`:

* {forward_lean (ns := TauCeti.Contour)}`dixonH1 f γ a b w = ∫ t in a..b, dslope f w (γ t) * deriv γ t`
  — built from the *difference quotient* $`\operatorname{dslope}(f, w, z)`, which equals
  $`(f(z) - f(w)) / (z - w)` for $`z \ne w` and $`\operatorname{deriv}(f, w)` at $`z = w`, so the
  integrand is defined for *every* $`w`, including points on $`\gamma`.
* {forward_lean (ns := TauCeti.Contour)}`dixonH2 f γ a b w = ∫ t in a..b, f (γ t) / (γ t - w) * deriv γ t`
  — the Cauchy-type integral, defined for $`w` off the curve.
* {forward_lean (ns := TauCeti.Contour)}`dixonFunction f U γ a b w` — selects
  {forward (full := TauCeti.Contour.dixonH1)}`dixonH1` on $`U` and
  {forward (full := TauCeti.Contour.dixonH2)}`dixonH2` on its complement.

Each definition is an unexposed {lit}`def` with a public equation lemma
({forward}`TauCeti.Contour.dixonH1_def`, {forward}`TauCeti.Contour.dixonH2_def` and
{forward}`TauCeti.Contour.dixonFunction_def`), which keeps the body opaque outside this file.

## Main results

* {forward}`TauCeti.Contour.dixonH1_eq_dixonH2_sub_windingNumber_mul_f` — for $`\gamma` continuous
  on $`\operatorname{uIcc}(a, b)` and $`w` off the curve, with the index and Cauchy-type integrands
  interval-integrable,
  $`\operatorname{dixonH1}(f, \gamma, a, b, w) = \operatorname{dixonH2}(f, \gamma, a, b, w) - 2\pi i \cdot n(\gamma, w) \cdot f(w)`,
  where $`n(\gamma, w)` is the generalized {forward_lean (ns := TauCeti.Contour)}`windingNumber`.
  This is what makes {forward (full := TauCeti.Contour.dixonFunction)}`dixonFunction` well-glued
  across $`\partial U`.

These are the building blocks of Dixon's proof of the homology form of Cauchy's theorem, recorded as
{name (scope := "TauCeti.Analysis.Contour.HomologyCauchy")}`TauCeti.Contour.homologyCauchyTheorem`.

## Provenance

Adapted from {forward (full := TauCeti.Contour.dixonH1)}`dixonH1`,
{forward (full := TauCeti.Contour.dixonH2)}`dixonH2`,
{forward (full := TauCeti.Contour.dixonFunction)}`dixonFunction`, and the source's $`h_1`/$`h_2`
winding-number identity in the file DixonDef.lean of the AINTLIB LeanModularForms development,
restated for a raw $`\gamma : \mathbb{R} \to \mathbb{C}` on an oriented interval with endpoints $`a`
and $`b`. See J. D. Dixon, *A brief proof of Cauchy's integral theorem*, Proc. Amer. Math. Soc. 29
(1971), and N. Hungerbühler, M. Wasem, *A generalized notion of winding numbers*.
-/

public section

open Complex MeasureTheory Set

open scoped Real Interval

namespace TauCeti.Contour

/-- *Dixon's $`h_1` integral* {lean}`∫ t in a..b, dslope f w (γ t) * deriv γ t`. The difference
quotient $`\operatorname{dslope}(f, w, z)` equals $`(f(z) - f(w)) / (z - w)` for $`z \ne w` and
{lean}`deriv f w` at $`z = w`, so the integrand is defined for _every_ {lean}`w`, including points
on the curve {lean}`γ`. -/
noncomputable def dixonH1 (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) : ℂ :=
  ∫ t in a..b, dslope f w (γ t) * deriv γ t

theorem dixonH1_def (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    dixonH1 f γ a b w = ∫ t in a..b, dslope f w (γ t) * deriv γ t := by
  rw [dixonH1]

/-- *Dixon's $`h_2` integral* {lean}`∫ t in a..b, f (γ t) / (γ t - w) * deriv γ t`, the ordinary
Cauchy-type integral, defined for {lean}`w` off the curve. -/
noncomputable def dixonH2 (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) : ℂ :=
  ∫ t in a..b, f (γ t) / (γ t - w) * deriv γ t

theorem dixonH2_def (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    dixonH2 f γ a b w = ∫ t in a..b, f (γ t) / (γ t - w) * deriv γ t := by
  rw [dixonH2]

open Classical in
/-- *Dixon's glued function*: {name}`dixonH1` on {lean}`U`, {name}`dixonH2` on its complement. That
these two pieces glue, under null-homology, into a function analytic on all of $`\mathbb{C}` is the
downstream content of Dixon's argument, established in later results; here the function is only
defined. -/
noncomputable def dixonFunction (f : ℂ → ℂ) (U : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ)
    (w : ℂ) : ℂ :=
  if w ∈ U then dixonH1 f γ a b w else dixonH2 f γ a b w

open Classical in
theorem dixonFunction_def (f : ℂ → ℂ) (U : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    dixonFunction f U γ a b w = if w ∈ U then dixonH1 f γ a b w else dixonH2 f γ a b w := by
  rw [dixonFunction]

/-- Off the curve, the {name}`dslope` integrand splits into the Cauchy-type integrand minus the
winding-number integrand scaled by {lean}`f w`. -/
private theorem dslope_integrand_eq {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ}
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ w) :
    ∀ t ∈ uIcc a b, dslope f w (γ t) * deriv γ t =
      f (γ t) / (γ t - w) * deriv γ t - f w / (γ t - w) * deriv γ t := fun t ht ↦ by
  have h := sub_inv_smul_eq_dslope_add_sub_inv_smul f (hoff t ht)
  simp only [smul_eq_mul] at h
  linear_combination (-deriv γ t) * h

/-- The {lean}`f w`-weighted term of the split integrand as a constant times the index integrand. -/
private theorem fw_div_eq (f : ℂ → ℂ) (γ : ℝ → ℂ) (w : ℂ) :
    (fun t ↦ f w / (γ t - w) * deriv γ t) = fun t ↦ f w * ((γ t - w)⁻¹ * deriv γ t) := by
  funext t; rw [div_eq_mul_inv, mul_assoc]

/-- *The $`h_1`/$`h_2` identity.* For {lean}`γ` continuous on {lean}`uIcc a b` and {lean}`w` off the
curve, with the index and Cauchy-type integrands interval-integrable, {lean}`dixonH1 f γ a b w`
differs from {lean}`dixonH2 f γ a b w` by exactly $`2\pi i \cdot n(\gamma, w) \cdot f(w)`, the
generalized winding number of {lean}`γ` about {lean}`w` scaled by {lean}`f w`. -/
theorem dixonH1_eq_dixonH2_sub_windingNumber_mul_f {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ}
    (h_cont : ContinuousOn γ (uIcc a b)) (hoff : ∀ t ∈ uIcc a b, γ t ≠ w)
    (h_cauchy_int : IntervalIntegrable (fun t ↦ f (γ t) / (γ t - w) * deriv γ t) volume a b)
    (h_base_int : IntervalIntegrable (fun t ↦ (γ t - w)⁻¹ * deriv γ t) volume a b) :
    dixonH1 f γ a b w =
      dixonH2 f γ a b w - 2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b w * f w := by
  have hw_int : ∫ t in a..b, (γ t - w)⁻¹ * deriv γ t =
      2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b w := by
    rw [windingNumber_eq_integral_of_avoidance h_cont hoff h_base_int, ← mul_assoc,
      mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  have h_fw_div_int : IntervalIntegrable (fun t ↦ f w / (γ t - w) * deriv γ t) volume a b :=
    (fw_div_eq f γ w) ▸ (h_base_int.const_mul (f w))
  rw [dixonH1_def, dixonH2_def, intervalIntegral.integral_congr (dslope_integrand_eq hoff),
    intervalIntegral.integral_sub h_cauchy_int h_fw_div_int, fw_div_eq,
    intervalIntegral.integral_const_mul, hw_int]
  ring

/-- On {lean}`U`, the glued Dixon function is {name}`dixonH1`. -/
@[simp]
theorem dixonFunction_eq_dixonH1 {f : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ}
    (hw : w ∈ U) : dixonFunction f U γ a b w = dixonH1 f γ a b w := by
  rw [dixonFunction_def, ite_eq_left hw]

/-- Off {lean}`U`, the glued Dixon function is {name}`dixonH2`. -/
@[simp]
theorem dixonFunction_eq_dixonH2 {f : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ}
    (hw : w ∉ U) : dixonFunction f U γ a b w = dixonH2 f γ a b w := by
  rw [dixonFunction_def, ite_eq_right hw]

/-- The weight $`f(\gamma \cdot) \cdot \operatorname{deriv}(\gamma)` of Dixon's $`h_2` is interval
integrable whenever a function {lean}`g` with
$`(\gamma(t) - w)^n \cdot g(t) = f(\gamma(t)) \cdot \operatorname{deriv}(\gamma)(t)` on
{lean}`Ι a b` is, for a curve {lean}`γ` continuous on {lean}`uIcc a b`: multiplying by the
continuous factor $`(\gamma t - w)^n` preserves interval integrability. Off the curve this recovers
the weight from the Cauchy integrand and its powers. -/
theorem intervalIntegrable_mul_deriv_of_pow_sub_mul_eq {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    {g : ℝ → ℂ} {w : ℂ} {n : ℕ} (hγ : ContinuousOn γ (uIcc a b))
    (hg : IntervalIntegrable g volume a b)
    (hgf : ∀ t ∈ Ι a b, (γ t - w) ^ n * g t = f (γ t) * deriv γ t) :
    IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b :=
  (intervalIntegrable_congr hgf).mp (hg.continuousOn_mul ((hγ.sub continuousOn_const).pow n))

end TauCeti.Contour
