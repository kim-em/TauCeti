/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.ConformalLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import scripts.DocRoles

set_option doc.verso true

/-!
# Total scalar curvature of a conformal metric

Let $`g` be a smooth Riemannian metric on a manifold $`M` of dimension $`n \ne 2`, and let
$`\hat{g} = u^{4 / (n - 2)} g` for a positive function $`u`. The scalar curvature of
{forward_lean}`ĝ` is $`\operatorname{Scal}_{\hat{g}} = u^{-(n + 2) / (n - 2)} L_g u`, where $`L_g`
is the conformal Laplacian, and the volume of {forward_lean}`ĝ` has density $`u^p_n` with respect to
that of $`g`, where $`p_n = 2 n / (n - 2)`. Since $`p_n - (n + 2) / (n - 2) = 1`, the two factors
combine into the identity of densities

$`\operatorname{Scal}_{\hat{g}} \, dV_{\hat{g}} = u L_g u \, dV_g`.

Integrating it gives the total scalar curvature
$`\int \operatorname{Scal}_{\hat{g}} \, dV_{\hat{g}} = \int u L_g u \, dV_g`, and dividing by
$`\operatorname{Vol}(\hat{g})^{2 / p_n} = \left(\int u^{p_n} \, dV_g\right)^{2 / p_n}` gives the
identity between the volume-normalized total scalar curvature of {forward_lean}`ĝ` and a quotient of
integrals against $`g`:

$`\left(\int \operatorname{Scal}_{\hat{g}} \, dV_{\hat{g}}\right) / \operatorname{Vol}(\hat{g})^{2 / p_n} = \left(\int u L_g u \, dV_g\right) / \left(\int u^{p_n} \, dV_g\right)^{2 / p_n}`.

On a closed manifold, integration by parts turns $`\int u L_g u \, dV_g` into the energy
$`\int (a_n |du|^2 + \operatorname{Scal}_g u^2) \, dV_g`, so the right-hand side is the Yamabe
quotient $`Q_g(u)`; this file does not perform that integration by parts. When $`u` is a positive
solution of the Yamabe equation $`L_g u = \lambda u^{p_n - 1}`, the numerator is
$`\int u L_g u \, dV_g = \lambda \int u^{p_n} \, dV_g`, so the quotient equals $`\lambda` when $`u`
has unit $`L^p_n` norm.

The same density computation applies to the conformal covariance
$`L_{\hat{g}} v = u^{-(n + 2) / (n - 2)} L_g (u v)` of the conformal Laplacian: for every $`C^2`
function $`v`, $`v L_{\hat{g}} v \, dV_{\hat{g}} = (u v) L_g (u v) \, dV_g`, so
$`\int v L_{\hat{g}} v \, dV_{\hat{g}} = \int (u v) L_g (u v) \, dV_g`. Together with
{name}`TauCeti.WithMetric.integral_abs_rpow_rescale_rpow` for the denominator, this is the
invariance of the quotient
$`\left(\int v L v \, dV\right) / \left(\int |v|^{p_n} \, dV\right)^{2 / p_n}` under
$`(\hat{g}, v) \mapsto (g, u v)` for $`C^2` functions, before integration by parts.

The integrals are Bochner integrals and the identities need no integrability hypothesis: the two
integrands agree pointwise once the volume of {forward_lean}`ĝ` is written as a density against that
of $`g`. As in {name}`TauCeti.WithMetric.integral_riemannianVolume_rescale`, the two volumes live on
the metric-indexed copies {name}`TauCeti.WithMetric` {forward_lean}`g` and
{name}`TauCeti.WithMetric` {forward_lean}`ĝ` of $`M`, while the conformal Laplacian of $`g` is taken
with $`g` installed as the {name (full := Bundle.RiemannianBundle)}`RiemannianBundle` instance of
$`M`.

## Main results

* {forward}`TauCeti.Yamabe.rpow_criticalExponent_mul_scalarCurvature_rescale`: the pointwise
  identity $`u^{p_n} \operatorname{Scal}_{\hat{g}} = u L_g u`.
* {forward}`TauCeti.Yamabe.integral_scalarCurvature_rescale`:
  $`\int \operatorname{Scal}_{\hat{g}} \, dV_{\hat{g}} = \int u L_g u \, dV_g`.
* {forward}`TauCeti.Yamabe.integral_scalarCurvature_rescale_div_riemannianTotalVolume_rpow`: on a
  compact manifold,
  $`\left(\int \operatorname{Scal}_{\hat{g}} \, dV_{\hat{g}}\right) / \operatorname{Vol}(\hat{g})^{2 / p_n} = \left(\int u L_g u \, dV_g\right) / \left(\int u^{p_n} \, dV_g\right)^{2 / p_n}`.
* {forward}`TauCeti.Yamabe.integral_mul_conformalLaplacian_rescale`:
  $`\int v L_{\hat{g}} v \, dV_{\hat{g}} = \int (u v) L_g (u v) \, dV_g`.
* {forward}`TauCeti.Yamabe.integral_mul_conformalLaplacian_eq_mul_integral_rpow`: a positive
  solution of $`L_g u = c u^{p_n - 1}` has $`\int u L_g u \, dV_g = c \int u^{p_n} \, dV_g`.

## References

* J. M. Lee and T. H. Parker, _The Yamabe problem_, Bull. Amer. Math. Soc. 17 (1987), §2.
-/

public section

open Bundle MeasureTheory Module
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- *Scalar curvature density of a conformal metric.* In dimension $`n \ne 2`, let {lean}`u` be a
positive function such that $`\hat{g} = u^{4 / (n - 2)} g` is a smooth metric. Then
$`u^{p_n} \operatorname{Scal}_{\hat{g}} = u L_g u`, where $`p_n = 2 n / (n - 2)` and $`L_g` is the
conformal Laplacian of {lean}`g`. Since $`u^p_n` is the density of the volume of {forward_lean}`ĝ`
against that of {lean}`g`, this is the identity of densities
$`\operatorname{Scal}_{\hat{g}} \, dV_{\hat{g}} = u L_g u \, dV_g`. -/
theorem rpow_criticalExponent_mul_scalarCurvature_rescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : finrank ℝ E ≠ 2) {u : M → ℝ} (hu_pos : ∀ x, 0 < u x)
    {hf : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    {hf_pos : ∀ x, 0 < u x ^ (4 / ((finrank ℝ E : ℝ) - 2))} (x : M) :
    u x ^ criticalExponent (finrank ℝ E) *
        (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos).scalarCurvature x =
      u x * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        conformalLaplacian I u x) := by
  have hn' : (finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn)
  have hexp : criticalExponent (finrank ℝ E) +
      -((finrank ℝ E : ℝ) + 2) / ((finrank ℝ E : ℝ) - 2) = 1 := by
    rw [criticalExponent_def]
    field_simp
    ring
  rw [scalarCurvature_rescale_eq_rpow_mul_conformalLaplacian g hn hu_pos x, ← mul_assoc,
    ← Real.rpow_add (hu_pos x), hexp, Real.rpow_one]

variable [LindelofSpace M]

/-- *The conformal Laplacian energy of a conformal metric.* In dimension $`n \ne 2`, let {lean}`u`
be a positive function such that $`\hat{g} = u^{4 / (n - 2)} g` is a smooth metric. Then for every
$`C^2` function {lean}`v`, $`\int v L_{\hat{g}} v \, dV_{\hat{g}} = \int (u v) L_g (u v) \, dV_g`,
where $`L_{\hat{g}}` and $`L_g` are the conformal Laplacians. No integrability hypothesis is needed:
the two integrands agree once $`dV_{\hat{g}}` is written as a density against $`dV_g`. -/
theorem integral_mul_conformalLaplacian_rescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : finrank ℝ E ≠ 2) {u : M → ℝ} (hu_pos : ∀ x, 0 < u x)
    {hf : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    {hf_pos : ∀ x, 0 < u x ^ (4 / ((finrank ℝ E : ℝ) - 2))} {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) 2 v) :
    ∫ x, v x.ofWithMetric *
        (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf
            hf_pos).toRiemannianMetric⟩;
          conformalLaplacian I v x.ofWithMetric)
        ∂riemannianVolume I (WithMetric (g.rescale _ hf hf_pos)) =
      ∫ x, (u * v) x.ofWithMetric *
        (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
          conformalLaplacian I (u * v) x.ofWithMetric) ∂riemannianVolume I (WithMetric g) := by
  have hn' : (finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn)
  rw [WithMetric.integral_riemannianVolume_rescale fun y ↦ v y *
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(g.rescale _ hf hf_pos).toRiemannianMetric⟩; conformalLaplacian I v y)]
  congr 1
  funext x
  have hux := hu_pos x.ofWithMetric
  -- The volume density `u ^ pₙ` and the factor `u ^ (-(n + 2) / (n - 2))` multiply to `u`.
  have hu : u x.ofWithMetric ^ (4 / ((finrank ℝ E : ℝ) - 2) * ((finrank ℝ E : ℝ) / 2)) *
      u x.ofWithMetric ^ (-((finrank ℝ E : ℝ) + 2) / ((finrank ℝ E : ℝ) - 2)) =
      u x.ofWithMetric := by
    rw [← Real.rpow_add hux, show 4 / ((finrank ℝ E : ℝ) - 2) * ((finrank ℝ E : ℝ) / 2) +
      -((finrank ℝ E : ℝ) + 2) / ((finrank ℝ E : ℝ) - 2) = 1 by field_simp; ring, Real.rpow_one]
  rw [conformalLaplacian_rescale g hn hu_pos hv, smul_eq_mul, ← Real.rpow_mul hux.le,
    mul_left_comm, ← mul_assoc (u x.ofWithMetric ^ _), hu, Pi.mul_apply]
  ring

/-- *Total scalar curvature of a conformal metric.* In dimension $`n \ne 2`, let {lean}`u` be a
positive function such that $`\hat{g} = u^{4 / (n - 2)} g` is a smooth metric. Then
$`\int \operatorname{Scal}_{\hat{g}} \, dV_{\hat{g}} = \int u L_g u \, dV_g`, where $`L_g` is the
conformal Laplacian of {lean}`g`. No integrability hypothesis is needed: the two integrands agree
once $`dV_{\hat{g}}` is written as a density against $`dV_g`. -/
theorem integral_scalarCurvature_rescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : finrank ℝ E ≠ 2) {u : M → ℝ} (hu_pos : ∀ x, 0 < u x)
    {hf : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    {hf_pos : ∀ x, 0 < u x ^ (4 / ((finrank ℝ E : ℝ) - 2))} :
    ∫ x, (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos).scalarCurvature
        x.ofWithMetric ∂riemannianVolume I (WithMetric (g.rescale _ hf hf_pos)) =
      ∫ x, u x.ofWithMetric *
        (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
          conformalLaplacian I u x.ofWithMetric) ∂riemannianVolume I (WithMetric g) := by
  rw [WithMetric.integral_riemannianVolume_rescale]
  congr 1
  funext x
  rw [← Real.rpow_mul (hu_pos _).le, smul_eq_mul,
    ← rpow_criticalExponent_mul_scalarCurvature_rescale (hf := hf) (hf_pos := hf_pos) g hn hu_pos,
    criticalExponent_def]
  congr 2
  ring

/-- *Volume-normalized total scalar curvature of a conformal metric.* On a compact manifold of
dimension $`n \ne 2`, let {lean}`u` be a positive function such that $`\hat{g} = u^{4 / (n - 2)} g`
is a smooth metric, and let $`p_n = 2 n / (n - 2)`. Then
$`\left(\int \operatorname{Scal}_{\hat{g}} \, dV_{\hat{g}}\right) / \operatorname{Vol}(\hat{g})^{2 / p_n} = \left(\int u L_g u \, dV_g\right) / \left(\int u^{p_n} \, dV_g\right)^{2 / p_n}`,
where $`L_g` is the conformal Laplacian of {lean}`g`. -/
theorem integral_scalarCurvature_rescale_div_riemannianTotalVolume_rpow [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : finrank ℝ E ≠ 2) {u : M → ℝ} (hu_pos : ∀ x, 0 < u x)
    {hf : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    {hf_pos : ∀ x, 0 < u x ^ (4 / ((finrank ℝ E : ℝ) - 2))} :
    (∫ x, (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos).scalarCurvature
          x.ofWithMetric ∂riemannianVolume I (WithMetric (g.rescale _ hf hf_pos))) /
        riemannianTotalVolume I (WithMetric (g.rescale _ hf hf_pos)) ^
          (2 / criticalExponent (finrank ℝ E)) =
      (∫ x, u x.ofWithMetric *
          (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
            conformalLaplacian I u x.ofWithMetric) ∂riemannianVolume I (WithMetric g)) /
        (∫ x, u x.ofWithMetric ^ criticalExponent (finrank ℝ E)
          ∂riemannianVolume I (WithMetric g)) ^ (2 / criticalExponent (finrank ℝ E)) := by
  rw [integral_scalarCurvature_rescale g hn hu_pos,
    WithMetric.riemannianTotalVolume_rescale_rpow fun x ↦ (hu_pos x).le, criticalExponent_def]

/-- *Integral of the Yamabe equation.* Let {lean}`u` be a positive solution of the Yamabe equation
$`L_g u = c u^{p_n - 1}`, where $`L_g` is the conformal Laplacian and $`p_n = 2 n / (n - 2)`. Then
$`\int u L_g u \, dV_g = c \int u^{p_n} \, dV_g`. -/
theorem integral_mul_conformalLaplacian_eq_mul_integral_rpow
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu_pos : ∀ x, 0 < u x) {c : ℝ}
    (hu : ∀ x, (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      conformalLaplacian I u x) = c * u x ^ (criticalExponent (finrank ℝ E) - 1)) :
    ∫ x, u x.ofWithMetric *
        (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
          conformalLaplacian I u x.ofWithMetric) ∂riemannianVolume I (WithMetric g) =
      c * ∫ x, u x.ofWithMetric ^ criticalExponent (finrank ℝ E)
        ∂riemannianVolume I (WithMetric g) := by
  rw [← integral_const_mul]
  congr 1
  funext x
  have hpow := Real.rpow_add (hu_pos x.ofWithMetric) 1 (criticalExponent (finrank ℝ E) - 1)
  rw [Real.rpow_one, add_sub_cancel] at hpow
  rw [hu, hpow]
  ring

end TauCeti.Yamabe
