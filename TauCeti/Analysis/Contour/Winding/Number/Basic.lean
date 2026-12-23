/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The generalized winding number (Hungerbühler–Wasem Def 2.1)

For a curve $`\gamma : \mathbb{R} \to \mathbb{C}` on $`[a, b]` and a point $`z_0`, the *generalized
winding number* {forward_lean (ns := TauCeti.Contour)}`windingNumber γ a b z₀` is the
principal-value normalization of the index integral
$`(2\pi i)^{-1} \cdot \operatorname{PV} \oint_\gamma \frac{dz}{z - z_0}` (Hungerbühler–Wasem Def
2.1); see
{forward (full := TauCeti.Contour.windingNumber_eq_integral_of_avoidance)}`windingNumber_eq_integral_of_avoidance`
for its reduction to the ordinary index integral under the hypotheses stated there. As an
unconditional {name (full := Filter.limUnder)}`limUnder`-based value it is junk when the principal
value does not exist.

## Main definitions

* {forward}`TauCeti.Contour.windingNumber` — the generalized winding number.
* {forward}`TauCeti.Contour.IsNullHomologous` — a curve whose winding number vanishes outside a set
  $`\Omega`.

## Main results

* {forward}`TauCeti.Contour.windingNumber_eq_cauchyPVAt` — characteristic value lemma for the raw
  {forward_lean (ns := TauCeti.Contour)}`cauchyPVAt` defining value.
* {forward}`TauCeti.Contour.windingNumber_eq_of_hasCauchyPVAt` — evaluate
  {forward (full := TauCeti.Contour.windingNumber)}`windingNumber` from a Cauchy principal-value
  witness, without unfolding the definition.
* {forward}`TauCeti.Contour.windingNumber_const` — a constant curve has winding number zero on every
  parameter interval.
* {forward}`TauCeti.Contour.windingNumber_congr_curve_ae` — the winding number is unchanged when the
  curves agree almost everywhere on the integration interval and their derivatives agree almost
  everywhere where the curve misses $`z_0`; {forward}`TauCeti.Contour.windingNumber_congr_curve` —
  the pointwise corollary, needing agreement only on the open interval {name}`Set.uIoo` of $`a` and
  $`b`. This is what lets a piecewise contour be evaluated one piece at a time.
* {forward}`TauCeti.Contour.windingNumber_same` — the generalized winding number on $`[a, a]` is
  $`0`.
* {forward}`TauCeti.Contour.windingNumber_eq_zero_of_eq` — if the two endpoints are equal, the
  generalized winding number is $`0`.
* {forward}`TauCeti.Contour.isNullHomologous_iff` — restates
  {forward (full := TauCeti.Contour.IsNullHomologous)}`IsNullHomologous` as its vanishing condition,
  so consumers use the predicate without unfolding its hidden body.
* {forward}`TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv` — integrability of the index
  integrand for a point off the curve.
* {forward}`TauCeti.Contour.windingNumber_eq_integral_of_avoidance` — reduces
  {forward (full := TauCeti.Contour.windingNumber)}`windingNumber` to the ordinary index integral
  $`(2\pi i)^{-1} \cdot \oint_\gamma \frac{dz}{z - z_0}` under the continuity, avoidance, and
  integrability hypotheses stated there.

This provides the foundation for the generalized residue theorem (Hungerbühler–Wasem, Thm 3.3).

## Provenance

Adapted from the AINTLIB LeanModularForms project, file
ForMathlib/GeneralizedWindingNumber.lean, specialised to the raw-function
($`\gamma : \mathbb{R} \to \mathbb{C}` on $`[a, b]`) setting.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997.
-/

public section

noncomputable section

open Filter Topology MeasureTheory

namespace TauCeti.Contour

/-- *Generalized winding number* (HW Def 2.1):
$`n_{z_0}(\gamma) = (2\pi i)^{-1} \cdot \operatorname{PV} \oint_\gamma \frac{dz}{z - z_0}`, the
principal-value normalization of the index integral for a curve
$`\gamma : \mathbb{R} \to \mathbb{C}` on $`[a, b]` and any point {lean}`z₀`. See
{forward}`windingNumber_eq_integral_of_avoidance` for its reduction to the ordinary index integral;
as a {name}`limUnder`-based value it is junk when the principal value does not exist. -/
def windingNumber (γ : ℝ → ℂ) (a b : ℝ) (z₀ : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * cauchyPVAt γ a b (fun z => (z - z₀)⁻¹) z₀

/-- *Characteristic value lemma.* The generalized winding number is the normalized raw
single-point principal-value value. This is the public, module-safe form of the definition for
value-level rewrites. -/
theorem windingNumber_eq_cauchyPVAt {γ : ℝ → ℂ} {a b : ℝ} {z₀ : ℂ} :
    windingNumber γ a b z₀ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * cauchyPVAt γ a b (fun z => (z - z₀)⁻¹) z₀ :=
  (rfl)

/-- *Characteristic value lemma.* From a Cauchy principal-value witness for $`(\cdot - z_0)^{-1}`
along {lean}`γ`, the generalized winding number is the normalized value $`(2\pi i)^{-1} \cdot L`.
This evaluates {name}`windingNumber` through the {name}`HasCauchyPVAt` predicate without unfolding
the definition. -/
theorem windingNumber_eq_of_hasCauchyPVAt {γ : ℝ → ℂ} {a b : ℝ} {z₀ L : ℂ}
    (h : HasCauchyPVAt γ a b (fun z => (z - z₀)⁻¹) z₀ L) :
    windingNumber γ a b z₀ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * L := by
  rw [windingNumber_eq_cauchyPVAt, h.cauchyPVAt_eq]

/-- The generalized winding number over a zero-length interval is $`0`. -/
@[simp]
theorem windingNumber_same (γ : ℝ → ℂ) (a : ℝ) (z₀ : ℂ) :
    windingNumber γ a a z₀ = 0 := by
  rw [windingNumber_eq_cauchyPVAt, cauchyPVAt_same, mul_zero]

/-- The generalized winding number of a constant curve is zero on every parameter interval. -/
@[simp]
theorem windingNumber_const (x : ℂ) (a b : ℝ) (z : ℂ) :
    windingNumber (fun _ : ℝ => x) a b z = 0 := by
  have hpv :
      HasCauchyPVAt (fun _ : ℝ => x) a b (fun w => (w - z)⁻¹) z 0 := by
    refine HasCauchyPVAt.intro ?_ ?_
    · filter_upwards with ε
      simp only [deriv_const, mul_zero, ite_self]
      exact IntervalIntegrable.zero
    · simpa only [deriv_const, mul_zero, ite_self, intervalIntegral.integral_zero] using
        (tendsto_const_nhds :
          Filter.Tendsto (fun _ : ℝ => (0 : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
  rw [windingNumber_eq_of_hasCauchyPVAt hpv, mul_zero]

/-- *The generalized winding number is unchanged when the curves agree almost everywhere and their
derivatives agree almost everywhere off {lean}`z₀`.* Derivative agreement is only needed where the
curve misses {lean}`z₀`: the $`\varepsilon`-truncation deletes the integrand at {lean}`z₀` for every
positive $`\varepsilon`. Curve equality alone does not suffice — the index integrand contains
$`\operatorname{deriv}(\gamma)`. -/
theorem windingNumber_congr_curve_ae {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ} {z₀ : ℂ}
    (h_eq : γ₁ =ᵐ[volume.restrict (Set.uIoc a b)] γ₂)
    (h_deriv : ∀ᵐ t ∂volume.restrict (Set.uIoc a b),
      γ₁ t ≠ z₀ → deriv γ₁ t = deriv γ₂ t) :
    windingNumber γ₁ a b z₀ = windingNumber γ₂ a b z₀ := by
  rw [windingNumber_eq_cauchyPVAt, windingNumber_eq_cauchyPVAt,
    cauchyPVAt_congr_curve_ae h_eq h_deriv]

/-- *The generalized winding number depends on the curve only through its values on the open
interval between {lean}`a` and {lean}`b`.* Agreement on the open interval suffices even though the
index integrand involves $`\operatorname{deriv}(\gamma)`, since an open set is a neighbourhood of
each of its points. This is what lets a piecewise contour be evaluated one piece at a time: on each
piece the assembled curve agrees with the simple curve computing that piece's contribution. -/
theorem windingNumber_congr_curve {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ} {z₀ : ℂ}
    (h_eq : Set.EqOn γ₁ γ₂ (Set.uIoo a b)) :
    windingNumber γ₁ a b z₀ = windingNumber γ₂ a b z₀ := by
  rw [windingNumber_eq_cauchyPVAt, windingNumber_eq_cauchyPVAt, cauchyPVAt_congr_curve h_eq]

/-- If the two endpoints are equal, the generalized winding number is $`0`. -/
theorem windingNumber_eq_zero_of_eq (γ : ℝ → ℂ) {a b : ℝ} (hab : a = b) (z₀ : ℂ) :
    windingNumber γ a b z₀ = 0 := by
  subst hab
  exact windingNumber_same γ a z₀

/-- A curve {lean}`γ` on $`[a, b]` is *null-homologous* in {lean}`Ω` when its generalized winding
number about every point outside {lean}`Ω` vanishes — the hypothesis of the homology form of
Cauchy's theorem and of the Hungerbühler–Wasem residue theorem (HW Thm 3.3). The predicate imposes
only the vanishing of the winding numbers: it does not require {lean}`γ` to be closed or piecewise
$`C^1`, so consumers assume those separately. -/
def IsNullHomologous (γ : ℝ → ℂ) (a b : ℝ) (Ω : Set ℂ) : Prop :=
  ∀ w ∉ Ω, windingNumber γ a b w = 0

/-- Restatement of {name}`IsNullHomologous` as its defining vanishing condition, so consumers can
use the predicate without unfolding its hidden body. -/
theorem isNullHomologous_iff {γ : ℝ → ℂ} {a b : ℝ} {Ω : Set ℂ} :
    IsNullHomologous γ a b Ω ↔ ∀ w ∉ Ω, windingNumber γ a b w = 0 :=
  Iff.rfl

/-- *Integrability of the index integrand for a point off the curve.* If {lean}`γ` is continuous on
{lean}`Set.uIcc a b` and avoids {lean}`w` there (so $`(\gamma \cdot - w)^{-1}` is continuous) and
{lean}`deriv γ` is interval-integrable, then {lean}`fun t ↦ (γ t - w)⁻¹ * deriv γ t` is
interval-integrable, being a continuous factor times an integrable one. -/
theorem intervalIntegrable_inv_sub_mul_deriv {γ : ℝ → ℂ} {w : ℂ} {a b : ℝ}
    (hγ_cont : ContinuousOn γ (Set.uIcc a b)) (hoff : ∀ t ∈ Set.uIcc a b, γ t ≠ w)
    (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b) :
    IntervalIntegrable (fun t ↦ (γ t - w)⁻¹ * deriv γ t) volume a b :=
  hderiv_int.continuousOn_mul ((hγ_cont.sub continuousOn_const).inv₀
    fun t ht ↦ sub_ne_zero.mpr (hoff t ht))

/-- If {lean}`γ` is continuous on $`[a, b]`, avoids {lean}`z₀` there, and the index integrand is
interval-integrable, the generalized winding number is the ordinary index integral: the principal
value collapses to $`(2\pi i)^{-1} \cdot \oint_\gamma \frac{dz}{z - z_0}`. -/
theorem windingNumber_eq_integral_of_avoidance {γ : ℝ → ℂ} {a b : ℝ} {z₀ : ℂ}
    (h_cont : ContinuousOn γ (Set.uIcc a b)) (h_avoid : ∀ t ∈ Set.uIcc a b, γ t ≠ z₀)
    (hf_int : IntervalIntegrable (fun t => (γ t - z₀)⁻¹ * deriv γ t) volume a b) :
    windingNumber γ a b z₀
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t in a..b, (γ t - z₀)⁻¹ * deriv γ t :=
  windingNumber_eq_of_hasCauchyPVAt (HasCauchyPVAt.of_avoidance h_cont h_avoid hf_int)

end TauCeti.Contour

end
