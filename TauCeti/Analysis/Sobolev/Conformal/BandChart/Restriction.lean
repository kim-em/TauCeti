/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Normed.Operator.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Reading sections of a planar domain along a conformal band chart, with a cutoff

Let $`\Phi` be a conformal band chart of a domain $`U \subseteq \mathbb{R} \times \mathbb{R}`
({name}`TauCeti.ConformalBandChart`), with chart $`\varphi`, conformal scale $`r` and center $`c`,
and let $`\rho` be a weight on $`U`. The transfer along $`\Phi`
({name}`TauCeti.ConformalBandChart.transfer`) moves sections of the cylinder
$`\mathbb{R} \times S^1` to $`U`. This file constructs a map in the other direction: a section
$`\xi` of $`U` is read along the chart and cut off in the longitudinal coordinate $`s` of the
cylinder, giving the section $`\zeta \mapsto \chi(s) \xi(\varphi(\zeta))` of the cylinder for a
cutoff $`\chi : \mathbb{R} \to \mathbb{R}`.

The cutoff is what makes this work near the center. The chart may send one end of the band to the
center, and the center may lie in $`U`: the end lift of a PSS plane sends $`s \to -\infty` to the
pole. Near that end a section of $`U` read along the chart does not decay, and the conformal factor
$`r \sqrt{\rho}` of the weight read along the chart tends to $`0`, so reading the value of a section
costs the unbounded factor $`1 / (r \sqrt{\rho})`. A cutoff $`\chi` vanishing on that side, for the
end lift one supported in $`[a, \infty)`, removes it, and the factor is bounded once
$`r \sqrt{\rho} \ge c > 0` over the support of $`\chi`. The constant cutoff $`\chi = 1` is
admissible only when $`r \sqrt{\rho}` is bounded below on the whole cylinder and the chart leaves
every compact subset of $`U` as $`|s| \to \infty`, as for the end charts of the pair of pants, whose
centers are punctures. This is the cutting operation of linear gluing at the end of a domain: an
element of the kernel of an operator glued from an operator on $`U` and a cylinder operator along a
long neck is cut into a piece on $`U` and the piece on the cylinder read along the chart and cut off
by a slowly varying cutoff.

* *Jets.* At $`w = \varphi(\zeta)`, with $`(a, b) = d\varphi(\zeta)(1, 0)`, the chain rule and the
  product rule give the jet $`(\xi', \partial s \xi', \partial t \xi')` of
  $`\xi' = \chi(s) (\xi \circ \varphi)` at $`\zeta` from $`r` times the conformal jet
  $`(\sqrt{\rho} \xi, \partial s \xi, \partial t \xi)` of $`\xi` at $`w`, through the coefficient
  field {forward}`TauCeti.ConformalBandChart.restrictCoeff`,

  $`(x, y, z) \mapsto \left(\chi x / (r \sqrt{\rho}), \chi' x / (r \sqrt{\rho}) + \chi (a y + b z) / r, \chi (a z - b y) / r\right)`

  ({forward}`TauCeti.ConformalBandChart.jet_smul_comp_chart`). If $`r \sqrt{\rho} \ge c` over the
  support of $`\chi` and $`|\chi|, |\chi'| \le B`, it is bounded by $`B(1 / c + 2)`, since
  $`(a, b) / r` is a unit vector ({forward}`TauCeti.ConformalBandChart.norm_restrictCoeff_le`).
* *Test sections.* If $`\varphi` is $`C^2` and, for every compact subset $`K` of $`U`, for $`|s|`
  large either $`\chi(s) = 0` or $`\varphi(s, t) \notin K`, a test section of $`U` read along the
  chart and cut off by a $`C^2` cutoff is a test section of the cylinder
  ({forward}`TauCeti.ConformalBandChart.smul_comp_chart_mem_testSection`).
* *The restriction.* The inverse of the $`L^2` isometry along the chart
  ({name}`TauCeti.ConformalBandChart.lpEquiv`) followed by the operator of the coefficient field is
  the bounded operator {forward}`TauCeti.ConformalBandChart.restrict`, which sends the conformal jet
  of a test section $`\xi` of $`U` to the jet of $`\chi(s) (\xi \circ \varphi)`
  ({forward}`TauCeti.ConformalBandChart.restrict_jet_ae_eq`). Hence it maps $`W^{1,2}_0(U, V)` into
  $`W^{1,2}(\mathbb{R} \times S^1, V)` ({forward}`TauCeti.ConformalBandChart.restrict_mem_H1`),
  giving the bounded operator {forward}`TauCeti.ConformalBandChart.restrictH1` of norm at most
  $`B(1 / c + 2)` ({forward}`TauCeti.ConformalBandChart.norm_restrictH1_apply_le`).
* *Transfer after restriction.* On jets, transferring back with the cutoff $`1`
  ({name}`TauCeti.ConformalBandChart.transferCoeff`) inverts the reading along the chart up to the
  cutoff: it gives $`\chi(s) v` plus $`\chi'(s)` times the transfer of the value of the read jet
  placed in the $`s`-derivative slot
  ({forward}`TauCeti.ConformalBandChart.transferCoeff_one_restrictCoeff_apply`). For $`\chi = 1`
  this is the jet itself
  ({forward}`TauCeti.ConformalBandChart.transferCoeff_one_restrictCoeff_one_apply`). Hence, where
  $`r \sqrt{\rho} \ge 1`, an operator on jets has at most twice the norm of its composite with the
  transfer coefficient
  ({forward}`TauCeti.ConformalBandChart.norm_le_two_mul_norm_comp_transferCoeff_one`).

## Main definitions

* {forward}`TauCeti.ConformalBandChart.restrictCoeff`: the coefficient field of the restriction.
* {forward}`TauCeti.ConformalBandChart.restrict`: the restriction of $`L^2` jets along the chart.
* {forward}`TauCeti.ConformalBandChart.restrictH1`: the restriction as an operator from
  $`W^{1,2}_0(U)` to $`W^{1,2}` of the cylinder.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on linear gluing and the kernel of the glued operator through cutting.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The coefficient field of the restriction -/

section Coeff

/-- The *coefficient field of the restriction along a band chart with a cutoff* {lean}`χ` in the
longitudinal coordinate. At a point $`\zeta = (s, t)` of the cylinder, with $`w = \varphi(\zeta)`,
conformal scale $`r` and $`(a, b) = d\varphi(\zeta)(1, 0)`, it sends $`r` times the conformal jet
$`(\sqrt{\rho} \xi, \partial s \xi, \partial t \xi)` of a section $`\xi` of {lean}`U` at $`w` to the
jet of $`\chi(s) (\xi \circ \varphi)` at {lean}`ζ`
({forward}`TauCeti.ConformalBandChart.jet_smul_comp_chart`):

$`(x, y, z) \mapsto \left(\chi x / (r \sqrt{\rho}), \chi' x / (r \sqrt{\rho}) + \chi (a y + b z) / r, \chi (a z - b y) / r\right)`.
-/
def restrictCoeff (ρ : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (ζ : ℝ × ℝ) : V × V × V →L[ℝ] V × V × V :=
  let r := Φ.scale ζ
  let a := (fderiv ℝ Φ.chart ζ (1, 0)).1
  let b := (fderiv ℝ Φ.chart ζ (1, 0)).2
  let k := (r * √(ρ (Φ.chart ζ)))⁻¹
  let P₀ := ContinuousLinearMap.fst ℝ V (V × V)
  let P₁ := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let P₂ := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let I₀ := ContinuousLinearMap.inl ℝ V (V × V)
  let I₁ := (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inl ℝ V V)
  let I₂ := (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inr ℝ V V)
  (χ ζ.1 * k) • I₀.comp P₀ +
    ((deriv χ ζ.1 * k) • I₁.comp P₀ + (χ ζ.1 * a / r) • I₁.comp P₁ +
      (χ ζ.1 * b / r) • I₁.comp P₂) +
    ((χ ζ.1 * a / r) • I₂.comp P₂ - (χ ζ.1 * b / r) • I₂.comp P₁)

/-- The coefficient field of the restriction on a jet $`(x, y, z)`. -/
@[simp]
theorem restrictCoeff_apply (ρ : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (ζ : ℝ × ℝ) (v : V × V × V) :
    Φ.restrictCoeff ρ χ ζ v =
      ((χ ζ.1 * (Φ.scale ζ * √(ρ (Φ.chart ζ)))⁻¹) • v.1,
        (deriv χ ζ.1 * (Φ.scale ζ * √(ρ (Φ.chart ζ)))⁻¹) • v.1 +
          (χ ζ.1 * (fderiv ℝ Φ.chart ζ (1, 0)).1 / Φ.scale ζ) • v.2.1 +
          (χ ζ.1 * (fderiv ℝ Φ.chart ζ (1, 0)).2 / Φ.scale ζ) • v.2.2,
        (χ ζ.1 * (fderiv ℝ Φ.chart ζ (1, 0)).1 / Φ.scale ζ) • v.2.2 -
          (χ ζ.1 * (fderiv ℝ Φ.chart ζ (1, 0)).2 / Φ.scale ζ) • v.2.1) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [restrictCoeff]

/-- Off the support of the cutoff, the coefficient field of the restriction vanishes. -/
theorem restrictCoeff_eq_zero_of_notMem_tsupport {ρ : ℝ × ℝ → ℝ} {χ : ℝ → ℝ} {ζ : ℝ × ℝ}
    (hζ : ζ.1 ∉ tsupport χ) : Φ.restrictCoeff (V := V) ρ χ ζ = 0 := by
  have hd : deriv χ ζ.1 = 0 := Function.notMem_support.1 fun h ↦ hζ (support_deriv_subset h)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [restrictCoeff_apply, image_eq_zero_of_notMem_tsupport hζ, hd]
  simp

/-- *Jets read along a band chart and cut off.* For a section {lean}`ξ` of the plane differentiable
at $`w = \varphi(\zeta)` and a cutoff {lean}`χ` differentiable at $`s` (that is, {lean}`ζ.1`), the
jet of $`\chi(s) (\xi \circ \varphi)` at {lean}`ζ` is the coefficient field of the restriction
applied to $`r` times the conformal jet of {lean}`ξ` at $`w`, provided that
$`r \sqrt{\rho}(w) \ne 0` there. -/
theorem jet_smul_comp_chart_of_ne_zero {ρ : ℝ × ℝ → ℝ} {χ : ℝ → ℝ} {ξ : ℝ × ℝ → V}
    {ζ : ℝ × ℝ} (hχ : DifferentiableAt ℝ χ ζ.1) (hξ : DifferentiableAt ℝ ξ (Φ.chart ζ))
    (hk : Φ.scale ζ * √(ρ (Φ.chart ζ)) ≠ 0) :
    StripSobolev.jet (fun η : ℝ × ℝ ↦ χ η.1 • ξ (Φ.chart η)) ζ =
      Φ.restrictCoeff ρ χ ζ (Φ.scale ζ • ConformalSobolev.jet ρ ξ (Φ.chart ζ)) := by
  have hr : Φ.scale ζ ≠ 0 := (Φ.scale_pos ζ).ne'
  have hs : √(ρ (Φ.chart ζ)) ≠ 0 := right_ne_zero_of_mul hk
  set L := fderiv ℝ ξ (Φ.chart ζ)
  set a := (fderiv ℝ Φ.chart ζ (1, 0)).1
  set b := (fderiv ℝ Φ.chart ζ (1, 0)).2
  -- The product rule and the chain rule, with `dφ(ζ)(1, 0) = (a, b)` and `dφ(ζ)(0, 1) = (-b, a)`.
  have hχφ : HasFDerivAt (fun η : ℝ × ℝ ↦ χ η.1)
      (deriv χ ζ.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) ζ :=
    hχ.hasDerivAt.comp_hasFDerivAt ζ (hasFDerivAt_fst (p := ζ))
  have hξφ : HasFDerivAt (fun η ↦ ξ (Φ.chart η)) (L.comp (fderiv ℝ Φ.chart ζ)) ζ :=
    hξ.hasFDerivAt.comp ζ (Φ.differentiable_chart ζ).hasFDerivAt
  have hD : fderiv ℝ (fun η : ℝ × ℝ ↦ χ η.1 • ξ (Φ.chart η)) ζ =
      χ ζ.1 • L.comp (fderiv ℝ Φ.chart ζ) +
        (deriv χ ζ.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ξ (Φ.chart ζ)) :=
    (hχφ.smul hξφ).fderiv
  have hlin (c d : ℝ) : L (c, d) = c • L (1, 0) + d • L (0, 1) := by
    rw [show ((c, d) : ℝ × ℝ) = c • (1, 0) + d • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul]
  have hab : fderiv ℝ Φ.chart ζ (1, 0) = (a, b) := Prod.mk.eta.symm
  rw [StripSobolev.jet_apply, restrictCoeff_apply, ConformalSobolev.jet_apply, hD]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', Φ.fderiv_chart_zero_one, hab, Prod.smul_mk, smul_eq_mul]
  rw [hlin a b, hlin (-b) a]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [smul_smul]
    congr 1
    field_simp
  · simp only [smul_add, smul_smul]
    match_scalars <;> field_simp
  · simp only [smul_add, smul_smul, mul_zero, zero_smul]
    match_scalars <;> field_simp

/-- *Jets read along a band chart and cut off*, for a cutoff {lean}`χ` and a chart along which
$`r \sqrt{\rho} \ge c > 0` over the support of {lean}`χ`: the identity of
{name}`TauCeti.ConformalBandChart.jet_smul_comp_chart_of_ne_zero` holds at every point, since off
the support of {lean}`χ` both sides vanish. -/
theorem jet_smul_comp_chart {ρ : ℝ × ℝ → ℝ} {χ : ℝ → ℝ} {c : ℝ} (hχ : Differentiable ℝ χ)
    (hc : 0 < c) (hrc : ∀ ζ : ℝ × ℝ, ζ.1 ∈ tsupport χ → c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    {ξ : ℝ × ℝ → V} (hξ : Differentiable ℝ ξ) (ζ : ℝ × ℝ) :
    StripSobolev.jet (fun η : ℝ × ℝ ↦ χ η.1 • ξ (Φ.chart η)) ζ =
      Φ.restrictCoeff ρ χ ζ (Φ.scale ζ • ConformalSobolev.jet ρ ξ (Φ.chart ζ)) := by
  by_cases hζ : ζ.1 ∈ tsupport χ
  · exact Φ.jet_smul_comp_chart_of_ne_zero (hχ _) (hξ _) (lt_of_lt_of_le hc (hrc ζ hζ)).ne'
  · -- Off the support of the cutoff the section vanishes near `ζ`.
    have h0 : (fun η : ℝ × ℝ ↦ χ η.1 • ξ (Φ.chart η)) =ᶠ[𝓝 ζ] 0 :=
      ((continuous_fst.tendsto ζ).eventually (notMem_tsupport_iff_eventuallyEq.1 hζ)).mono
        fun η hη ↦ by simp [hη]
    rw [Φ.restrictCoeff_eq_zero_of_notMem_tsupport hζ, StripSobolev.jet_apply, h0.fderiv_eq,
      h0.eq_of_nhds]
    simp

/-- *Bound on the coefficient field of the restriction.* If $`r \sqrt{\rho} \ge c` over the support
of the cutoff {lean}`χ` and $`|\chi|, |\chi'| \le B`, the coefficient field of the restriction is
bounded by $`B(1 / c + 2)`. -/
theorem norm_restrictCoeff_le {ρ : ℝ × ℝ → ℝ} {χ : ℝ → ℝ} {c B : ℝ} (hc : 0 < c)
    (hrc : ∀ ζ : ℝ × ℝ, ζ.1 ∈ tsupport χ → c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hB : ∀ s, |χ s| ≤ B) (hB' : ∀ s, |deriv χ s| ≤ B) (ζ : ℝ × ℝ) :
    ‖Φ.restrictCoeff (V := V) ρ χ ζ‖ ≤ B * (c⁻¹ + 2) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hC : 0 ≤ B * (c⁻¹ + 2) := mul_nonneg hB0 (by positivity)
  by_cases hζ : ζ.1 ∉ tsupport χ
  · rw [Φ.restrictCoeff_eq_zero_of_notMem_tsupport hζ, norm_zero]
    exact hC
  rw [not_not] at hζ
  set r := Φ.scale ζ
  set a' := (fderiv ℝ Φ.chart ζ (1, 0)).1
  set b' := (fderiv ℝ Φ.chart ζ (1, 0)).2
  have hr : 0 < r := Φ.scale_pos ζ
  have hk : 0 < r * √(ρ (Φ.chart ζ)) := lt_of_lt_of_le hc (hrc ζ hζ)
  have hkc : (r * √(ρ (Φ.chart ζ)))⁻¹ ≤ c⁻¹ := inv_anti₀ hc (hrc ζ hζ)
  have hk0 : 0 ≤ (r * √(ρ (Φ.chart ζ)))⁻¹ := inv_nonneg.2 hk.le
  -- `(a, b) / r` is a unit vector.
  have ha : |a' / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]; exact Φ.abs_fst_fderiv_chart_le ζ
  have hb : |b' / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]; exact Φ.abs_snd_fderiv_chart_le ζ
  have hsm (e : ℝ) (C : ℝ) (he : |e| ≤ C) (x : V) : ‖e • x‖ ≤ C * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg x)
  have hχk : |χ ζ.1 * (r * √(ρ (Φ.chart ζ)))⁻¹| ≤ B * c⁻¹ := by
    rw [abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul (hB _) hkc hk0 hB0
  have hdk : |deriv χ ζ.1 * (r * √(ρ (Φ.chart ζ)))⁻¹| ≤ B * c⁻¹ := by
    rw [abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul (hB' _) hkc hk0 hB0
  have hχa' : |χ ζ.1 * a' / r| ≤ B := by
    rw [mul_div_assoc, abs_mul]
    exact (mul_le_mul (hB _) ha (abs_nonneg _) hB0).trans (le_of_eq (mul_one B))
  have hχb' : |χ ζ.1 * b' / r| ≤ B := by
    rw [mul_div_assoc, abs_mul]
    exact (mul_le_mul (hB _) hb (abs_nonneg _) hB0).trans (le_of_eq (mul_one B))
  have hv₂ (v : V × V × V) : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have hv₃ (v : V × V × V) : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  have hcB : 0 ≤ B * c⁻¹ := mul_nonneg hB0 (inv_nonneg.2 hc.le)
  refine ContinuousLinearMap.opNorm_le_bound_of_components _ hC (fun v ↦ ?_) (fun v ↦ ?_)
    (fun v ↦ ?_) <;> rw [restrictCoeff_apply]
  · nlinarith [hsm _ _ hχk v.1, norm_fst_le v, norm_nonneg v, norm_nonneg v.1]
  · refine (norm_add_le _ _).trans ?_
    have h₀ := norm_add_le ((deriv χ ζ.1 * (r * √(ρ (Φ.chart ζ)))⁻¹) • v.1)
      ((χ ζ.1 * a' / r) • v.2.1)
    have h₁ := hsm _ _ hdk v.1
    have h₂ := hsm _ _ hχa' v.2.1
    have h₃ := hsm _ _ hχb' v.2.2
    nlinarith [norm_fst_le v, hv₂ v, hv₃ v, norm_nonneg v]
  · have h₂ := hsm _ _ hχa' v.2.2
    have h₃ := hsm _ _ hχb' v.2.1
    nlinarith [norm_sub_le ((χ ζ.1 * a' / r) • v.2.2) ((χ ζ.1 * b' / r) • v.2.1), hv₂ v, hv₃ v,
      norm_nonneg v]

/-- The coefficient field of the restriction is essentially bounded on the strip, for a measurable
weight and a $`C^1` cutoff as in {name}`TauCeti.ConformalBandChart.norm_restrictCoeff_le`. -/
theorem memLp_restrictCoeff {ρ : ℝ × ℝ → ℝ} (hρ : Measurable ρ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) {c B : ℝ} (hc : 0 < c)
    (hrc : ∀ ζ : ℝ × ℝ, ζ.1 ∈ tsupport χ → c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hB : ∀ s, |χ s| ≤ B) (hB' : ∀ s, |deriv χ s| ≤ B) :
    MemLp (Φ.restrictCoeff (V := V) ρ χ) ∞ StripSobolev.stripMeasure := by
  have hdφ : Continuous fun ζ ↦ fderiv ℝ Φ.chart ζ (1, 0) :=
    (Φ.contDiff_chart.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hr := Φ.continuous_scale
  have hrne : ∀ ζ, Φ.scale ζ ≠ 0 := fun ζ ↦ (Φ.scale_pos ζ).ne'
  have hχc : Continuous fun ζ : ℝ × ℝ ↦ χ ζ.1 := hχ.continuous.comp continuous_fst
  have hχ' : Continuous fun ζ : ℝ × ℝ ↦ deriv χ ζ.1 :=
    hχ.continuous_deriv_one.comp continuous_fst
  -- The weight is only measurable, so the coefficient field is measurable, not continuous.
  have hk : Measurable fun ζ ↦ (Φ.scale ζ * √(ρ (Φ.chart ζ)))⁻¹ :=
    (hr.measurable.mul (hρ.comp Φ.continuous_chart.measurable).sqrt).inv
  have hmeas : AEStronglyMeasurable (Φ.restrictCoeff (V := V) ρ χ) StripSobolev.stripMeasure := by
    unfold restrictCoeff
    refine ((hχc.measurable.mul hk).aestronglyMeasurable.smul_const _).add
      (((((hχ'.measurable.mul hk).aestronglyMeasurable.smul_const _).add ?_).add ?_)) |>.add ?_
    · exact ((hχc.mul hdφ.fst).div hr hrne).aestronglyMeasurable.smul_const _
    · exact ((hχc.mul hdφ.snd).div hr hrne).aestronglyMeasurable.smul_const _
    · exact (((hχc.mul hdφ.fst).div hr hrne).aestronglyMeasurable.smul_const _).sub
        (((hχc.mul hdφ.snd).div hr hrne).aestronglyMeasurable.smul_const _)
  exact memLp_top_of_bound hmeas _
    (ae_of_all _ (Φ.norm_restrictCoeff_le hc hrc hB hB'))

/-- *Transfer after restriction, on jets.* Where $`r \sqrt{\rho} \ne 0`, a conformal jet {lean}`v`
read along the chart with the cutoff {lean}`χ` and transferred back with the cutoff $`1` is
$`\chi(s) v` plus $`\chi'(s)` times the transfer of the value of the read jet placed in the
$`s`-derivative slot. -/
theorem transferCoeff_one_restrictCoeff_apply {ρ : ℝ × ℝ → ℝ} (χ : ℝ → ℝ) {ζ : ℝ × ℝ}
    (hk : Φ.scale ζ * √(ρ (Φ.chart ζ)) ≠ 0) (v : V × V × V) :
    Φ.transferCoeff ρ (fun _ ↦ 1) ζ (Φ.restrictCoeff ρ χ ζ v) =
      χ ζ.1 • v + deriv χ ζ.1 •
        Φ.transferCoeff ρ (fun _ ↦ 1) ζ (0, (Φ.scale ζ * √(ρ (Φ.chart ζ)))⁻¹ • v.1, 0) := by
  have hr : Φ.scale ζ ≠ 0 := (Φ.scale_pos ζ).ne'
  -- `(a, b) / r` is a unit vector.
  have hab : (fderiv ℝ Φ.chart ζ (1, 0)).1 / Φ.scale ζ *
        ((fderiv ℝ Φ.chart ζ (1, 0)).1 / Φ.scale ζ) +
      (fderiv ℝ Φ.chart ζ (1, 0)).2 / Φ.scale ζ *
        ((fderiv ℝ Φ.chart ζ (1, 0)).2 / Φ.scale ζ) = 1 := by
    field_simp
    linarith [Φ.sq_scale ζ]
  rw [transferCoeff_apply, transferCoeff_apply, restrictCoeff_apply]
  have hs : √(ρ (Φ.chart ζ)) ≠ 0 := right_ne_zero_of_mul hk
  simp only [fderiv_const_apply, zero_apply, mul_zero, zero_smul, zero_add, mul_one, smul_zero,
    add_zero, sub_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, smul_smul, smul_zero, add_zero]
    rw [show Φ.scale ζ * √(ρ (Φ.chart ζ)) * (χ ζ.1 * (Φ.scale ζ * √(ρ (Φ.chart ζ)))⁻¹) =
      χ ζ.1 by field_simp]
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_add, smul_sub,
      smul_smul]
    match_scalars
    · ring
    · linear_combination χ ζ.1 * hab
    · ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_add, smul_sub, smul_smul]
    match_scalars
    · ring
    · ring
    · linear_combination χ ζ.1 * hab

/-- *The transfer inverts the restriction on jets* for the cutoff $`1`: where
$`r \sqrt{\rho} \ne 0`, a conformal jet read along the chart and transferred back, both with the
cutoff $`1`, is the jet itself. -/
theorem transferCoeff_one_restrictCoeff_one_apply {ρ : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ}
    (hk : Φ.scale ζ * √(ρ (Φ.chart ζ)) ≠ 0) (v : V × V × V) :
    Φ.transferCoeff ρ (fun _ ↦ 1) ζ (Φ.restrictCoeff ρ (fun _ ↦ 1) ζ v) = v := by
  rw [Φ.transferCoeff_one_restrictCoeff_apply _ hk]
  simp

/-- *Operators on jets through the transfer.* Where $`r \sqrt{\rho}(w) \ge 1` at
$`w = \varphi(\zeta)`, with conformal scale $`r`, an operator on jets has at most twice the norm of
its composite with the jet coefficient of the transfer with the cutoff $`1`, which has the reading
along the chart as a right inverse
({name}`TauCeti.ConformalBandChart.transferCoeff_one_restrictCoeff_one_apply`) and loses at most a
factor $`2` ({name}`TauCeti.ConformalBandChart.norm_le_two_mul_norm_transferCoeff_one`). -/
theorem norm_le_two_mul_norm_comp_transferCoeff_one {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {ρ : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ} (hρ : 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (A : V × V × V →L[ℝ] W) :
    ‖A‖ ≤ 2 * ‖A.comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set v' := Φ.restrictCoeff ρ (fun _ ↦ 1) ζ v
  have hv : Φ.transferCoeff ρ (fun _ ↦ 1) ζ v' = v :=
    Φ.transferCoeff_one_restrictCoeff_one_apply (zero_lt_one.trans_le hρ).ne' v
  calc ‖A v‖ = ‖A.comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) v'‖ := by
        rw [ContinuousLinearMap.comp_apply, hv]
    _ ≤ ‖A.comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ)‖ * ‖v'‖ :=
        (A.comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ)).le_opNorm v'
    _ ≤ ‖A.comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ)‖ * (2 * ‖v‖) := by
        gcongr
        simpa [hv] using Φ.norm_le_two_mul_norm_transferCoeff_one hρ v'
    _ = _ := by ring

end Coeff

/-! ### Test sections read along a band chart and cut off -/

section TestSection

/-- *Test sections of {lean}`U` read along a band chart and cut off.* Suppose the chart is $`C^2`
and, for every compact subset $`K` of {lean}`U`, far out on the cylinder either the cutoff
$`\chi(s)` vanishes or the chart misses $`K`. Then a test section {lean}`ξ` of {lean}`U` read along
the chart and multiplied by a $`C^2` cutoff $`\chi(s)` is a test section of the cylinder: it is
$`C^2`, of period one in the angular coordinate, and vanishes for $`|s|` large. -/
theorem smul_comp_chart_mem_testSection (hφ : ContDiff ℝ 2 Φ.chart) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ)
    (hend : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → χ ζ.1 = 0 ∨ Φ.chart ζ ∉ K)
    {ξ : ℝ × ℝ → V} (hξ : ξ ∈ ConformalSobolev.testSection V U) :
    (fun ζ : ℝ × ℝ ↦ χ ζ.1 • ξ (Φ.chart ζ)) ∈ CylinderSobolev.testSection V := by
  obtain ⟨hξ2, hξc, hξU⟩ := ConformalSobolev.mem_testSection_iff.1 hξ
  refine CylinderSobolev.mem_testSection_iff.2 ⟨(hχ.comp contDiff_fst).smul (hξ2.comp hφ),
    fun s t ↦ by simp only [Φ.chart_add_one], ?_⟩
  obtain ⟨N, hN⟩ := hend _ hξU hξc.isCompact
  refine ⟨N, fun s t hs ↦ ?_⟩
  rcases hN (s, t) hs with h | h
  · rw [h, zero_smul]
  · rw [image_eq_zero_of_notMem_tsupport h, smul_zero]

end TestSection

/-! ### The restriction -/

section Restriction

/-- The *restriction along a band chart with a cutoff* {lean}`χ` in the longitudinal coordinate: an
$`L^2` jet on {lean}`U` is read along the chart and multiplied by the conformal scale
({name}`TauCeti.ConformalBandChart.coeFn_lpEquiv_symm`), then sent by the coefficient field
{name}`TauCeti.ConformalBandChart.restrictCoeff` to an $`L^2` jet on the strip. On the conformal jet
of a test section $`\xi` of {lean}`U` it is the jet of $`\chi(s) (\xi \circ \varphi)`
({forward}`restrict_jet_ae_eq`), so it maps $`W^{1,2}_0(U, V)` into
$`W^{1,2}(\mathbb{R} \times S^1, V)` ({forward}`restrict_mem_H1`). -/
def restrict (ρ : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) :
    Lp (V × V × V) 2 (volume.restrict U) →L[ℝ] Lp (V × V × V) 2 StripSobolev.stripMeasure :=
  (jetOperator 2 StripSobolev.stripMeasure (Φ.restrictCoeff ρ χ)).comp
    ((Φ.lpEquiv (W := V × V × V)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem restrict_apply (ρ : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (f : Lp (V × V × V) 2 (volume.restrict U)) :
    Φ.restrict ρ χ f =
      jetOperator 2 StripSobolev.stripMeasure (Φ.restrictCoeff ρ χ) (Φ.lpEquiv.symm f) :=
  (rfl)

variable {ρ : ℝ × ℝ → ℝ} {χ : ℝ → ℝ} {c B : ℝ}

/-- *The restriction of the jet of a test section* is the jet of the test section read along the
chart and cut off. -/
theorem restrict_jet_ae_eq (hρ : Measurable ρ) (hχ : ContDiff ℝ 1 χ) (hc : 0 < c)
    (hrc : ∀ ζ : ℝ × ℝ, ζ.1 ∈ tsupport χ → c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hB : ∀ s, |χ s| ≤ B) (hB' : ∀ s, |deriv χ s| ≤ B) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ ConformalSobolev.testSection V U) {f : Lp (V × V × V) 2 (volume.restrict U)}
    (hf : f =ᵐ[volume.restrict U] ConformalSobolev.jet ρ ξ) :
    Φ.restrict ρ χ f =ᵐ[StripSobolev.stripMeasure]
      StripSobolev.jet (fun ζ : ℝ × ℝ ↦ χ ζ.1 • ξ (Φ.chart ζ)) := by
  have hξd := (ConformalSobolev.mem_testSection_iff.1 hξ).1.differentiable (by norm_num)
  filter_upwards [coeFn_jetOperator (Φ.memLp_restrictCoeff hρ hχ hc hrc hB hB')
      (Φ.lpEquiv.symm f), Φ.coeFn_lpEquiv_symm f, Φ.quasiMeasurePreserving_chart.ae hf]
    with ζ h₁ h₂ h₃
  rw [restrict_apply, h₁, h₂, h₃,
    Φ.jet_smul_comp_chart (hχ.differentiable one_ne_zero) hc hrc hξd ζ]

/-- The restriction of the jet of a test section {lean}`ξ` of {lean}`U` is the $`L^2` jet of the
test section $`\chi(s) (\xi \circ \varphi)` of the cylinder. -/
theorem restrict_eq_jetLp (hρ : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart) (hχ : ContDiff ℝ 2 χ)
    (hend : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → χ ζ.1 = 0 ∨ Φ.chart ζ ∉ K)
    (hc : 0 < c) (hrc : ∀ ζ : ℝ × ℝ, ζ.1 ∈ tsupport χ → c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hB : ∀ s, |χ s| ≤ B) (hB' : ∀ s, |deriv χ s| ≤ B) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ ConformalSobolev.testSection V U) {f : Lp (V × V × V) 2 (volume.restrict U)}
    (hf : f =ᵐ[volume.restrict U] ConformalSobolev.jet ρ ξ) :
    Φ.restrict ρ χ f = StripSobolev.jetLp 2 (CylinderSobolev.testSection V)
      ⟨_, Φ.smul_comp_chart_mem_testSection hφ hχ hend hξ⟩ :=
  Lp.ext ((Φ.restrict_jet_ae_eq hρ (hχ.of_le one_le_two) hc hrc hB hB' hξ hf).trans
    (StripSobolev.coeFn_jetLp 2 (S := CylinderSobolev.testSection V)
      ⟨_, Φ.smul_comp_chart_mem_testSection hφ hχ hend hξ⟩).symm)

/-- *The restriction along a band chart with a cutoff maps $`W^{1,2}_0(U)` into $`W^{1,2}` of the
cylinder.* -/
theorem restrict_mem_H1 (hρ : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart) (hχ : ContDiff ℝ 2 χ)
    (hend : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → χ ζ.1 = 0 ∨ Φ.chart ζ ∉ K)
    (hc : 0 < c) (hrc : ∀ ζ : ℝ × ℝ, ζ.1 ∈ tsupport χ → c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hB : ∀ s, |χ s| ≤ B) (hB' : ∀ s, |deriv χ s| ≤ B)
    {f : Lp (V × V × V) 2 (volume.restrict U)} (hf : f ∈ ConformalSobolev.H1 V U ρ) :
    Φ.restrict ρ χ f ∈ CylinderSobolev.H1 V := by
  refine ConformalSobolev.H1_subset_of_isClosed (S := Φ.restrict ρ χ ⁻¹'
      (CylinderSobolev.H1 V : Set (Lp (V × V × V) 2 StripSobolev.stripMeasure)))
    ((StripSobolev.isClosed_jetClosure 2 _).preimage (Φ.restrict ρ χ).continuous) ?_ hf
  intro g hg
  obtain ⟨ξ, hξ, hg⟩ := ConformalSobolev.mem_jetSubmodule_iff.1 hg
  rw [mem_preimage, SetLike.mem_coe,
    Φ.restrict_eq_jetLp hρ hφ hχ hend hc hrc hB hB' hξ hg]
  exact StripSobolev.jetLp_mem_jetClosure _

/-- *The restriction along a band chart with a cutoff* as a bounded operator from $`W^{1,2}_0(U, V)`
to $`W^{1,2}(\mathbb{R} \times S^1, V)`: an element of $`W^{1,2}_0(U, V)` read along the chart and
multiplied by the cutoff $`\chi(s)`. On the conformal jet of a test section $`\xi` of {lean}`U` it
is the jet of $`\chi(s) (\xi \circ \varphi)`
({name}`TauCeti.ConformalBandChart.restrict_jet_ae_eq`). -/
def restrictH1 (hρ : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart) (hχ : ContDiff ℝ 2 χ)
    (hend : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → χ ζ.1 = 0 ∨ Φ.chart ζ ∉ K)
    (hc : 0 < c) (hrc : ∀ ζ : ℝ × ℝ, ζ.1 ∈ tsupport χ → c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hB : ∀ s, |χ s| ≤ B) (hB' : ∀ s, |deriv χ s| ≤ B) :
    ConformalSobolev.H1 V U ρ →L[ℝ] CylinderSobolev.H1 V :=
  ((Φ.restrict ρ χ).comp (ConformalSobolev.H1 V U ρ).subtypeL).codRestrict _ fun x ↦
    Φ.restrict_mem_H1 hρ hφ hχ hend hc hrc hB hB' x.property

/-- As an $`L^2` jet, {name}`restrictH1` is {name}`restrict`. -/
@[simp]
theorem coe_restrictH1 (hρ : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart) (hχ : ContDiff ℝ 2 χ)
    (hend : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → χ ζ.1 = 0 ∨ Φ.chart ζ ∉ K)
    (hc : 0 < c) (hrc : ∀ ζ : ℝ × ℝ, ζ.1 ∈ tsupport χ → c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hB : ∀ s, |χ s| ≤ B) (hB' : ∀ s, |deriv χ s| ≤ B) (x : ConformalSobolev.H1 V U ρ) :
    (Φ.restrictH1 hρ hφ hχ hend hc hrc hB hB' x :
        Lp (V × V × V) 2 StripSobolev.stripMeasure) =
      Φ.restrict ρ χ (x : Lp (V × V × V) 2 (volume.restrict U)) :=
  (rfl)

/-- The restriction along a band chart with a cutoff has norm at most $`B(1 / c + 2)`. -/
theorem norm_restrictH1_apply_le (hρ : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart)
    (hχ : ContDiff ℝ 2 χ)
    (hend : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → χ ζ.1 = 0 ∨ Φ.chart ζ ∉ K)
    (hc : 0 < c) (hrc : ∀ ζ : ℝ × ℝ, ζ.1 ∈ tsupport χ → c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hB : ∀ s, |χ s| ≤ B) (hB' : ∀ s, |deriv χ s| ≤ B) (x : ConformalSobolev.H1 V U ρ) :
    ‖Φ.restrictH1 hρ hφ hχ hend hc hrc hB hB' x‖ ≤ B * (c⁻¹ + 2) * ‖x‖ := by
  have h := norm_jetOperator_apply_le
    (Φ.memLp_restrictCoeff (V := V) hρ (hχ.of_le one_le_two) hc hrc hB hB')
    (ae_of_all _ (Φ.norm_restrictCoeff_le hc hrc hB hB'))
    (Φ.lpEquiv.symm (x : Lp (V × V × V) 2 (volume.restrict U)))
  rw [LinearIsometryEquiv.norm_map] at h
  rw [← Submodule.norm_coe, coe_restrictH1, restrict_apply, ← Submodule.norm_coe x]
  exact h

end Restriction

end ConformalBandChart

end TauCeti
