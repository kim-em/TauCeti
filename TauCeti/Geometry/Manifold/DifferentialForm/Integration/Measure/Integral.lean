/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure
public import TauCeti.Geometry.Manifold.Density.TopForm
public import TauCeti.Geometry.Manifold.Orientation.TopForm
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Oriented integration of a top form against its measure

A top form $`\varphi` on a manifold $`M` of dimension $`k` can be integrated in two ways: as an
oriented integral $`\int_M \varphi` against an orientation $`o` ({name}`TauCeti.integralTopForm`),
and through its measure $`|\varphi|` ({name}`TauCeti.RoughForm.measure`), which uses no orientation.
This file proves that the two agree when $`\varphi` is nonnegative for $`o`, that is, when the
density $`\operatorname{toDensity}(\varphi, o)` of $`\varphi` is nonnegative: for a continuous such
form and a continuous compactly supported function $`f`,

$`\int_M f \varphi = \int f \, d|\varphi|`

({forward}`TauCeti.RoughForm.integralTopForm_fun_smul_eq_integral_measure`). On a compact manifold
the integral of $`\varphi` is the total mass of $`|\varphi|`
({forward}`TauCeti.RoughForm.integralTopForm_eq_measureReal_univ`). A continuous nowhere-vanishing
top form is nonnegative for the orientation it determines
({name}`TauCeti.Manifold.Orientation.ofTopForm`), whose density is $`|\varphi|`
({name}`TauCeti.RoughForm.toDensity_ofTopForm_apply`), so its oriented integrals are integrals
against its measure
({forward}`TauCeti.RoughForm.integralTopForm_ofTopForm_fun_smul_eq_integral_measure`). This turns
identities proved for oriented integrals of forms, such as Stokes' theorem or the dependence of
$`\int_M \varphi` on the de Rham class of $`\varphi` only, into statements about the measure
$`|\varphi|`, for instance about the Liouville measure of a symplectic form.

The proof passes through the orientation-free integral of densities: $`\int_M f \varphi` is the
integral of the density $`f \cdot \operatorname{toDensity}(\varphi, o)`
({name}`TauCeti.integralTopForm_eq_integralDensity`). Over a measurable subset of a chart source,
$`\int f \, d|\varphi|` is a coordinate integral of $`f` weighted by the absolute coefficient of
$`\varphi` ({name}`TauCeti.RoughForm.setIntegral_measure_of_subset`), and this is the chart
coefficient of $`\operatorname{toDensity}(\varphi, o)` because a nonnegative density of a top form
is the absolute value of the form ({name}`TauCeti.RoughForm.toDensity_apply_eq_abs`). The
chart-cover comparison {name}`TauCeti.integral_eq_integralDensity_of_forall_setIntegral_eq` then
concludes, as it does for the Riemannian comparison
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Density")}`TauCeti.integral_riemannianVolume_eq_integralDensity`,
whose argument it follows. This holds in every dimension, including dimension $`0`, and on manifolds
with boundary or corners.

## Main results

* {forward}`TauCeti.RoughForm.integralTopForm_fun_smul_eq_integral_measure`:
  $`\int_M f \varphi = \int f \, d|\varphi|` for a continuous top form $`\varphi` nonnegative for
  the orientation.
* {forward}`TauCeti.RoughForm.integralTopForm_eq_measureReal_univ`: on a compact manifold
  $`\int_M \varphi` is the total mass of $`|\varphi|`.
* {forward}`TauCeti.RoughForm.integralTopForm_ofTopForm_fun_smul_eq_integral_measure`,
  {forward}`TauCeti.RoughForm.integralTopForm_ofTopForm_eq_measureReal_univ`: the same identities
  for the orientation determined by a nowhere-vanishing top form.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer GTM 218 (2013), Chapter 16
  (integration of top forms and of densities).
-/

public section

noncomputable section

open Module MeasureTheory Set
open scoped Manifold

namespace TauCeti

namespace RoughForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ}

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [hk : Fact (finrank ℝ E = k)]

/-- *Oriented integration against a nonnegative top form is integration against its measure.* Let
{lean}`φ` be a continuous top form whose density for the orientation {lean}`o` is nonnegative, so
that {lean}`φ` is nonnegative on positively oriented bases and nonpositive on the others. For a
continuous compactly supported function {lean}`f`, the oriented integral of the top form
$`f \varphi` is the integral of {lean}`f` against the measure $`|\varphi|`:
$`\int_M f \varphi = \int f \, d|\varphi|`. -/
theorem integralTopForm_fun_smul_eq_integral_measure (o : Manifold.Orientation I M (Fin k))
    {φ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ)
    (hpos : ∀ x (v : Fin k → TangentSpace I x), 0 ≤ φ.toDensity o x v) {f : M → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    integralTopForm o (fun x ↦ f x • φ x) = ∫ x, f x ∂φ.measure := by
  have : IsLocallyFiniteMeasure φ.measure := isLocallyFiniteMeasure_measure hφ
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set b := finBasisOfFinrankEq ℝ E hk.out
  have hd : IntegrableDensity (fun x ↦ f x • φ.toDensity o x) := by
    rw [← RoughForm.toDensity_fun_smul, integrableDensity_toDensity_iff]
    exact (hφ.fun_smul_of_continuous hf).integrableTopForm
      (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)) b
  rw [integralTopForm_eq_integralDensity, RoughForm.toDensity_fun_smul,
    integral_eq_integralDensity_of_forall_setIntegral_eq b hf hc hd fun α s hs hsub ↦ ?_]
  rw [setIntegral_measure_of_subset hφ hs hsub]
  refine setIntegral_congr_fun (hs.image_extChartAt α hsub) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [RoughDensity.inChartAt_of_mem_target _ b _ ((extChartAt I α).map_source (hsub hx)),
    φ.toDensity_apply_eq_abs (hpos _ b), RoughForm.inChartAt_apply, smul_eq_mul, mul_comm]

/-- *The integral of a nonnegative top form is its total mass.* On a compact manifold, the
oriented integral of a continuous top form whose density for the orientation is nonnegative is the
total mass of its measure: $`\int_M \varphi = |\varphi|(M)`. -/
theorem integralTopForm_eq_measureReal_univ [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {φ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ)
    (hpos : ∀ x (v : Fin k → TangentSpace I x), 0 ≤ φ.toDensity o x v) :
    integralTopForm o φ = φ.measure.real univ := by
  simpa only [one_smul, integral_const, smul_eq_mul, mul_one] using
    integralTopForm_fun_smul_eq_integral_measure o hφ hpos (f := fun _ ↦ (1 : ℝ))
      continuous_const (HasCompactSupport.of_compactSpace _)

/-- For the orientation determined by a continuous nowhere-vanishing top form {lean}`φ`, the
oriented integral of $`f \varphi`, for a continuous compactly supported function {lean}`f`, is the
integral of {lean}`f` against the measure $`|\varphi|`. -/
theorem integralTopForm_ofTopForm_fun_smul_eq_integral_measure {φ : RoughForm I M ℝ k}
    (hφ : IsSmoothForm I 0 φ) (h0 : ∀ x, φ x ≠ 0) {f : M → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    integralTopForm (Manifold.Orientation.ofTopForm hk.out φ hφ h0) (fun x ↦ f x • φ x) =
      ∫ x, f x ∂φ.measure :=
  integralTopForm_fun_smul_eq_integral_measure _ hφ
    (fun x v ↦ (toDensity_ofTopForm_apply hk.out hφ h0 x v).symm ▸ abs_nonneg _) hf hc

/-- On a compact manifold, the integral of a continuous nowhere-vanishing top form for the
orientation it determines is the total mass of its measure. -/
theorem integralTopForm_ofTopForm_eq_measureReal_univ [CompactSpace M] {φ : RoughForm I M ℝ k}
    (hφ : IsSmoothForm I 0 φ) (h0 : ∀ x, φ x ≠ 0) :
    integralTopForm (Manifold.Orientation.ofTopForm hk.out φ hφ h0) φ = φ.measure.real univ :=
  integralTopForm_eq_measureReal_univ _ hφ
    fun x v ↦ (toDensity_ofTopForm_apply hk.out hφ h0 x v).symm ▸ abs_nonneg _

end RoughForm

end TauCeti
