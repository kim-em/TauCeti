/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Dixon.Def
import TauCeti.Analysis.Contour.Curve.IntegralBound
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm bound and decay at infinity of Dixon's {forward_lean (ns := TauCeti.Contour)}`dixonH2`

For $`w` outside a ball containing the curve, Dixon's Cauchy-type integral
{forward_lean (ns := TauCeti.Contour)}`dixonH2 f γ a b w = ∫ t in a..b, f (γ t) / (γ t - w) * deriv γ t`
is small and tends to $`0` as $`\|w\| \to \infty`. The distance lower bound
$`\|w\| - R \le \|\gamma t - w\|` (for $`\|\gamma\| \le R < \|w\|`) controls the Cauchy kernel; the
numerator $`f(\gamma \cdot) \cdot \operatorname{deriv}(\gamma)` is then bounded either uniformly or
in $`L^1`:

* with a uniform bound $`M` on the integrand,
  {forward_lean (ns := TauCeti.Contour)}`‖dixonH2 f γ a b w‖ ≤ M / (‖w‖ - R) * |b - a|`;
* using only interval-integrability of the weight (rewrite the integrand as
  $`(\gamma(t) - w)^{-1} \cdot (f(\gamma(t)) \cdot \operatorname{deriv}(\gamma)(t))`),
  $`\|\operatorname{dixonH2}(f, \gamma, a, b, w)\| \le \left(\int \|f(\gamma(\cdot)) \cdot \operatorname{deriv}(\gamma)\|\right) / (\|w\| - R)`.

The two hypotheses are incomparable — the uniform bound needs no integrability, the $`L^1` bound
needs no uniform bound — so both are kept. The $`L^1` form is what applies to raw curves whose
derivative is only interval-integrable.

## Main results

* {forward}`TauCeti.Contour.dixonH2_norm_le` /
  {forward (full := TauCeti.Contour.dixonH2_tendsto_zero)}`dixonH2_tendsto_zero` — the uniform-bound
  norm estimate and its decay at infinity.
* {forward}`TauCeti.Contour.dixonH2_norm_le_of_integrable` /
  {forward (full := TauCeti.Contour.dixonH2_tendsto_zero_of_integrable)}`dixonH2_tendsto_zero_of_integrable`
  — the $`L^1` versions, via the shared estimate
  {name (full := TauCeti.Contour.norm_integral_inv_sub_smul_le)}`norm_integral_inv_sub_smul_le`.
* {forward}`TauCeti.Contour.dixonH2_tendsto_zero_of_continuousOn`: decay at infinity for every $`f`,
  for a curve continuous on $`\operatorname{uIcc}(a, b)`.

The decay of {forward_lean (ns := TauCeti.Contour)}`dixonH2` (hence of Dixon's glued function, which
agrees with it far out) is the input to the Liouville step of Dixon's proof of the homology form of
Cauchy's theorem
({name (scope := "TauCeti.Analysis.Contour.HomologyCauchy") (full := TauCeti.Contour.homologyCauchyTheorem)}`homologyCauchyTheorem`).

## Provenance

Adapted from {forward (full := TauCeti.Contour.dixonH2_norm_le)}`dixonH2_norm_le` and
{forward (full := TauCeti.Contour.dixonH2_tendsto_zero)}`dixonH2_tendsto_zero` in the Dixon theorem
file of the AINTLIB LeanModularForms development, restated for a raw
$`\gamma : \mathbb{R} \to \mathbb{C}` on an oriented interval (the $`|b - a|` factor is the interval
length, invisible in the $`[0, 1]`-parametrised original). The $`L^1` variants additionally shed the
boundedness hypothesis, bounding by $`\int \|f(\gamma(\cdot)) \cdot \operatorname{deriv}(\gamma)\|`
instead.
-/

public section

open Complex MeasureTheory Set Filter

open scoped Real Interval Topology

namespace TauCeti.Contour

variable {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}

/-- *Norm bound for {name}`dixonH2`.* When $`\|w\| > R`, {lean}`R` bounds $`\|\gamma\|`, and
{lean}`M` bounds the numerator product $`\|f(\gamma(\cdot)) \cdot \operatorname{deriv}(\gamma)\|` on
{lean}`uIcc a b`, the Cauchy-type integral is bounded by $`M / (\|w\| - R) \cdot |b - a|`. -/
theorem dixonH2_norm_le {R M : ℝ}
    (hR : ∀ t ∈ uIcc a b, ‖γ t‖ ≤ R) (hM : ∀ t ∈ uIcc a b, ‖f (γ t) * deriv γ t‖ ≤ M)
    {w : ℂ} (hw : R < ‖w‖) :
    ‖dixonH2 f γ a b w‖ ≤ M / (‖w‖ - R) * |b - a| := by
  rw [dixonH2_def]
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM a Set.left_mem_uIcc)
  have h_ptwise : ∀ t ∈ Set.uIoc a b,
      ‖f (γ t) / (γ t - w) * deriv γ t‖ ≤ M / (‖w‖ - R) := by
    intro t ht_ui
    have ht : t ∈ uIcc a b := Set.uIoc_subset_uIcc ht_ui
    have h_dist_lb : ‖w‖ - R ≤ ‖γ t - w‖ := by
      linarith [norm_sub_norm_le w (γ t), norm_sub_rev w (γ t), hR t ht]
    rw [show f (γ t) / (γ t - w) * deriv γ t = f (γ t) * deriv γ t / (γ t - w) by ring, norm_div]
    gcongr
    exact hM t ht
  exact intervalIntegral.norm_integral_le_of_norm_le_const h_ptwise

/-- *A $`C / (\|w\| - R)` bound forces decay along {name}`cocompact`.* If
$`\|F w\| \le C / (\|w\| - R)` for every $`w` with $`R < \|w\|`, then {lean}`F` tends to $`0` along
{lean}`cocompact ℂ`: outside a large closed ball the bound drops below any $`\varepsilon > 0`.
Shared scaffolding for the uniform and $`L^1` decay lemmas below. -/
private theorem tendsto_zero_cocompact_of_norm_le_div {F : ℂ → ℂ} {R C : ℝ}
    (hbound : ∀ w : ℂ, R < ‖w‖ → ‖F w‖ ≤ C / (‖w‖ - R)) :
    Tendsto F (cocompact ℂ) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [dist_zero_right]
  filter_upwards [(isCompact_closedBall (0 : ℂ)
      (max R (R + C / ε))).compl_mem_cocompact] with w hw
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw
  have hRw : R < ‖w‖ := lt_of_le_of_lt (le_max_left _ _) hw
  have hpos : 0 < ‖w‖ - R := by linarith
  calc ‖F w‖ ≤ C / (‖w‖ - R) := hbound w hRw
    _ < ε := by
        rw [div_lt_iff₀ hpos]
        have h2 : C / ε < ‖w‖ - R := by
          linarith [lt_of_le_of_lt (le_max_right _ _) hw]
        rw [div_lt_iff₀ hε] at h2
        linarith [mul_comm ε (‖w‖ - R)]

/-- *{lean}`dixonH2 f γ a b` tends to $`0` along {lean}`cocompact ℂ`.* The norm bound
{name}`dixonH2_norm_le` has the form $`C / (\|w\| - R)` with $`C = M \cdot |b - a|`, so
{name}`tendsto_zero_cocompact_of_norm_le_div` applies. -/
theorem dixonH2_tendsto_zero {R M : ℝ}
    (hR : ∀ t ∈ uIcc a b, ‖γ t‖ ≤ R) (hM : ∀ t ∈ uIcc a b, ‖f (γ t) * deriv γ t‖ ≤ M) :
    Tendsto (dixonH2 f γ a b) (cocompact ℂ) (nhds 0) := by
  refine tendsto_zero_cocompact_of_norm_le_div (R := R) (C := M * |b - a|) fun w hw ↦ ?_
  rw [← div_mul_eq_mul_div]
  exact dixonH2_norm_le hR hM hw

/-- *$`L^1` norm bound for {name}`dixonH2`.* When $`\|w\| > R`, {lean}`R` bounds $`\|\gamma\|` on
{lean}`Ι a b`, and the weight $`f(\gamma \cdot) \cdot \operatorname{deriv}(\gamma)` is
interval-integrable, {name}`dixonH2` is bounded by that weight's $`L^1` norm divided by
$`\|w\| - R`. Unlike {name}`dixonH2_norm_le` this needs no uniform bound on the integrand, so it
applies to raw curves whose derivative is only interval-integrable: rewrite the integrand as
{lean}`fun t ↦ (γ t - w)⁻¹ • (f (γ t) * deriv γ t)` and apply {name}`norm_integral_inv_sub_smul_le`.
Only the bound on the half-open interval {lean}`Ι a b` is needed. -/
theorem dixonH2_norm_le_of_integrable {R : ℝ} (hR : ∀ t ∈ Ι a b, ‖γ t‖ ≤ R)
    (hg : IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b) {w : ℂ} (hw : R < ‖w‖) :
    ‖dixonH2 f γ a b w‖ ≤ (∫ t in Ι a b, ‖f (γ t) * deriv γ t‖) / (‖w‖ - R) := by
  have hcongr : (∫ t in a..b, f (γ t) / (γ t - w) * deriv γ t)
      = ∫ t in a..b, (γ t - w)⁻¹ • (f (γ t) * deriv γ t) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul]; ring
  rw [dixonH2_def, hcongr]
  exact norm_integral_inv_sub_smul_le hg hR hw

/-- *{lean}`dixonH2 f γ a b` tends to $`0` along {lean}`cocompact ℂ` ($`L^1` form).* The $`L^1` norm
bound {name}`dixonH2_norm_le_of_integrable` is already of the form $`C / (\|w\| - R)`, so
{name}`tendsto_zero_cocompact_of_norm_le_div` applies; the interval-integrable weight replaces the
uniform bound of {name}`dixonH2_tendsto_zero`. -/
theorem dixonH2_tendsto_zero_of_integrable {R : ℝ} (hR : ∀ t ∈ Ι a b, ‖γ t‖ ≤ R)
    (hg : IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b) :
    Tendsto (dixonH2 f γ a b) (cocompact ℂ) (nhds 0) :=
  tendsto_zero_cocompact_of_norm_le_div fun _ hw ↦ dixonH2_norm_le_of_integrable hR hg hw

/-- *{lean}`dixonH2 f γ a b` tends to $`0` along {lean}`cocompact ℂ` for a continuous curve.* For
every $`f : \mathbb{C} \to \mathbb{C}` and every curve {lean}`γ` continuous on {lean}`uIcc a b`,
$`\operatorname{dixonH2}(f, \gamma, a, b, w) \to 0` as $`w \to \infty`. -/
theorem dixonH2_tendsto_zero_of_continuousOn (hγ : ContinuousOn γ (uIcc a b)) :
    Tendsto (dixonH2 f γ a b) (cocompact ℂ) (nhds 0) := by
  -- With an interval-integrable weight `f (γ ·) * deriv γ` this is the `L¹` decay bound. Otherwise
  -- the Cauchy integrand is not integrable at any `w` off the curve, so `dixonH2 f γ a b w = 0`
  -- at every `w` of large norm.
  obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hγ
  by_cases hg : IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b
  · exact dixonH2_tendsto_zero_of_integrable (fun t ht ↦ hR t (uIoc_subset_uIcc ht)) hg
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact] with w hw
  have hoff : ∀ t ∈ uIcc a b, γ t - w ≠ 0 := fun t ht h ↦
    hw (mem_closedBall_zero_iff.mpr (sub_eq_zero.mp h ▸ hR t ht))
  -- Multiplying the Cauchy integrand by the continuous factor `γ t - w` recovers the weight.
  refine ((dixonH2_def f γ a b w).trans (intervalIntegral.integral_undef fun hint ↦ hg
    (intervalIntegrable_mul_deriv_of_pow_sub_mul_eq (n := 1) (w := w) hγ hint fun t ht ↦ ?_))).symm
  field_simp [hoff t (uIoc_subset_uIcc ht)]

end TauCeti.Contour
