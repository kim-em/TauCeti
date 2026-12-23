/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Dixon.Def
import scripts.DocRoles

set_option doc.verso true

/-!
# Cauchy's integral formula and the pointwise homology Cauchy theorem

Once Dixon's glued function vanishes at a point —
{forward_lean (ns := TauCeti.Contour)}`dixonFunction f U γ a b w = 0`, the output of the Liouville
step
{name (scope := "TauCeti.Analysis.Contour.Dixon.Liouville")}`TauCeti.Contour.dixonFunction_eq_zero`
— two classical consequences follow by pure algebra, needing no curve regularity beyond continuity
of $`\gamma` and interval-integrability of the two integrands:

* *Cauchy's integral formula*
  ({forward (full := TauCeti.Contour.dixonH2_eq_windingNumber_mul_f_of_dixonFunction_eq_zero)}`dixonH2_eq_windingNumber_mul_f_of_dixonFunction_eq_zero`):
  on $`U` the vanishing collapses the $`h_1`/$`h_2` identity to
  $`\operatorname{dixonH2}(f, \gamma, a, b, w) = 2\pi i \cdot n(\gamma, w) \cdot f(w)`, so the
  Cauchy-type integral recovers $`2\pi i` times the generalized winding number weighted by $`f(w)`.
* *The pointwise homology Cauchy theorem*
  ({forward (full := TauCeti.Contour.intervalIntegral_deriv_smul_eq_zero_of_dixonFunction_eq_zero)}`intervalIntegral_deriv_smul_eq_zero_of_dixonFunction_eq_zero`):
  applied to the twist $`g z = (z - w_0) \cdot f z`, which has $`g w_0 = 0`, the right side
  vanishes; and as $`g(\gamma(t)) / (\gamma(t) - w_0) = f(\gamma(t))` off the curve, the Cauchy-type
  integral of $`g` is the contour integral of $`f`, giving
  $`\int_a^b \operatorname{deriv}(\gamma)(t) \cdot f(\gamma(t)) \, dt = 0`.

Both take the pointwise vanishing {name}`TauCeti.Contour.dixonFunction` $`\ldots = 0` as a
hypothesis. Discharging it through
{name (scope := "TauCeti.Analysis.Contour.Dixon.Liouville")}`TauCeti.Contour.dixonFunction_eq_zero`
for a null-homologous closed curve yields the homology Cauchy theorem
{name (scope := "TauCeti.Analysis.Contour.HomologyCauchy")}`TauCeti.Contour.homologyCauchyTheorem`.

## Main results

* {forward}`TauCeti.Contour.dixonH2_eq_windingNumber_mul_f_of_dixonFunction_eq_zero`
* {forward}`TauCeti.Contour.intervalIntegral_deriv_smul_eq_zero_of_dixonFunction_eq_zero`

## Provenance

Adapted from the source's null-homologous Cauchy integral formula and the source's null-homologous
contour-integral vanishing lemma in the file DixonTheorem.lean of the AINTLIB LeanModularForms
development, restated for a raw $`\gamma : \mathbb{R} \to \mathbb{C}` on an oriented interval. See
J. D. Dixon, _A brief proof of Cauchy's integral theorem_, Proc. Amer. Math. Soc. 29 (1971).
-/

public section

open Complex MeasureTheory Set

open scoped Real Interval

namespace TauCeti.Contour

/-- *Cauchy's integral formula from pointwise Dixon-vanishing.* If Dixon's glued function vanishes
at $`w \in U` ({lean}`dixonFunction f U γ a b w = 0`), then for {lean}`γ` continuous on
{lean}`uIcc a b` and avoiding {lean}`w` with the Cauchy-type and index integrands
interval-integrable, the Cauchy-type integral evaluates to
$`\operatorname{dixonH2}(f, \gamma, a, b, w) = 2\pi i \cdot n(\gamma, w) \cdot f(w)`: on {lean}`U`
the vanishing collapses the $`h_1`/$`h_2` identity, whose winding term is exactly this value.
Discharging the vanishing hypothesis via
{name (scope := "TauCeti.Analysis.Contour.Dixon.Liouville")}`TauCeti.Contour.dixonFunction_eq_zero`
gives Cauchy's integral formula for a null-homologous curve. -/
theorem dixonH2_eq_windingNumber_mul_f_of_dixonFunction_eq_zero {f : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ}
    {a b : ℝ} {w : ℂ} (h_cont : ContinuousOn γ (uIcc a b)) (hw : w ∈ U)
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ w) (h_zero_at : dixonFunction f U γ a b w = 0)
    (h_cauchy_int : IntervalIntegrable (fun t ↦ f (γ t) / (γ t - w) * deriv γ t) volume a b)
    (h_base_int : IntervalIntegrable (fun t ↦ (γ t - w)⁻¹ * deriv γ t) volume a b) :
    dixonH2 f γ a b w = 2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b w * f w := by
  rw [dixonFunction_eq_dixonH1 hw] at h_zero_at
  have h_identity := dixonH1_eq_dixonH2_sub_windingNumber_mul_f h_cont hoff h_cauchy_int h_base_int
  rw [h_zero_at] at h_identity
  exact sub_eq_zero.mp h_identity.symm

/-- *The pointwise homology Cauchy theorem* $`\oint_\gamma f = 0`. Applying the Cauchy integral
formula to the twist $`g z = (z - w_0) \cdot f z`, which satisfies $`g w_0 = 0`, forces
{forward_lean}`dixonH2 g γ a b w₀ = 0`; and since $`g(\gamma(t)) / (\gamma(t) - w_0) = f(\gamma(t))`
for {lean}`γ` off {lean}`w₀`, that Cauchy-type integral is the contour integral of {lean}`f`. Hence
{lean}`∫ t in a..b, deriv γ t • f (γ t) = 0`, given the pointwise vanishing
{lean}`dixonFunction (fun z ↦ (z - w₀) * f z) U γ a b w₀ = 0`, interval-integrability of the contour
integrand {lean}`deriv γ • f ∘ γ`, and of the index integrand. Discharging the vanishing via
{name (scope := "TauCeti.Analysis.Contour.Dixon.Liouville")}`TauCeti.Contour.dixonFunction_eq_zero`
yields
{name (scope := "TauCeti.Analysis.Contour.HomologyCauchy")}`TauCeti.Contour.homologyCauchyTheorem`. -/
theorem intervalIntegral_deriv_smul_eq_zero_of_dixonFunction_eq_zero {f : ℂ → ℂ} {U : Set ℂ}
    {γ : ℝ → ℂ} {a b : ℝ} (h_cont : ContinuousOn γ (uIcc a b)) (w₀ : ℂ) (hw₀_in_U : w₀ ∈ U)
    (hw₀_off : ∀ t ∈ uIcc a b, γ t ≠ w₀)
    (h_zero_at : dixonFunction (fun z ↦ (z - w₀) * f z) U γ a b w₀ = 0)
    (h_int : IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume a b)
    (h_base_int : IntervalIntegrable (fun t ↦ (γ t - w₀)⁻¹ * deriv γ t) volume a b) :
    ∫ t in a..b, deriv γ t • f (γ t) = 0 := by
  have key : ∀ t ∈ uIcc a b,
      (γ t - w₀) * f (γ t) / (γ t - w₀) * deriv γ t = deriv γ t • f (γ t) := fun t ht ↦ by
    rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hw₀_off t ht)), smul_eq_mul, mul_comm]
  have h_cif := dixonH2_eq_windingNumber_mul_f_of_dixonFunction_eq_zero
    (f := fun z ↦ (z - w₀) * f z) h_cont hw₀_in_U hw₀_off h_zero_at
    (h_int.congr fun t ht ↦ (key t (uIoc_subset_uIcc ht)).symm) h_base_int
  simp only [sub_self, zero_mul, mul_zero] at h_cif
  rw [dixonH2_def] at h_cif
  rw [← h_cif]
  exact intervalIntegral.integral_congr fun t ht ↦ (key t ht).symm

end TauCeti.Contour
