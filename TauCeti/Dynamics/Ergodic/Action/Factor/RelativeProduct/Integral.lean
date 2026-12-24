/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernel versions and integrals of the relatively independent product

Let $`\pi : X \to Z` and $`q : Y \to Z` carry finite measures $`\mu` and $`\nu` to $`\rho`. The
relatively independent product
$`\operatorname{relativeIndependentJoining}(\pi, q, \mu, \nu) = \int (\mu_z \otimes \nu_z)\, d\rho(z)`
is defined through the disintegrations $`\mu_z = \operatorname{factorDisintegration}(\pi, \mu, z)`
and $`\nu_z = \operatorname{factorDisintegration}(q, \nu, z)`. This file shows that it does not
depend on the chosen versions of the disintegrations: any kernels equal to them $`\rho`-almost
everywhere give the same measure ({forward}`TauCeti.relativeIndependentJoining_eq_comp_of_ae_eq`),
in particular any kernels concentrated on the fibres that average back to $`\mu` and $`\nu`
({forward}`TauCeti.relativeIndependentJoining_eq_comp_of_disintegration`).

It also proves the conditional-integral identity for bounded product observables: for bounded
measurable $`f` on $`X` and $`g` on $`Y`,

$`\int f(x)\, g(y)\, d\lambda = \int \left(\int f\, d\mu_z\right) \left(\int g\, d\nu_z\right) d\rho(z) = \int f(x) \left(\int g\, d\nu_{\pi(x)}\right) d\mu(x)`

({forward}`TauCeti.integral_mul_relativeIndependentJoining`,
{forward}`TauCeti.integral_mul_relativeIndependentJoining_eq_integral`). The second form says that
under $`\lambda`, the conditional expectation of $`g(y)` given $`x` is the fibre average of $`g`
over $`\pi x`.

## Main results

* {forward}`TauCeti.relativeIndependentJoining_eq_comp_of_ae_eq`: independence of the kernel
  versions.
* {forward}`TauCeti.relativeIndependentJoining_eq_comp_of_disintegration`: any disintegrations of
  $`\mu` and $`\nu` over $`\rho` give the relatively independent product.
* {forward}`TauCeti.integral_mul_relativeIndependentJoining`: integrals of bounded product
  observables are averages over $`\rho` of products of fibre averages.
* {forward}`TauCeti.integral_mul_relativeIndependentJoining_eq_integral`: the same integral as an
  integral against $`\mu`.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν] {ρ : Measure Z}
  {π : X → Z} {q : Y → Z}

/-- *Independence of kernel versions.* If {lean}`π` carries {lean}`μ` to {lean}`ρ` and the kernels
{lean}`κ` and {lean}`η` agree {lean}`ρ`-almost everywhere with the disintegrations of {lean}`μ` over
{lean}`π` and of {lean}`ν` over {lean}`q`, then the relatively independent product is
$`\int (\kappa(z) \otimes \eta(z))\, d\rho(z)`. -/
theorem relativeIndependentJoining_eq_comp_of_ae_eq (hπ : MeasurePreserving π μ ρ)
    {κ : Kernel Z X} {η : Kernel Z Y} [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (hκ : κ =ᵐ[ρ] factorDisintegration π μ) (hη : η =ᵐ[ρ] factorDisintegration q ν) :
    relativeIndependentJoining π q μ ν = (κ ×ₖ η) ∘ₘ ρ := by
  rw [relativeIndependentJoining_eq_comp hπ]
  refine Measure.comp_congr ?_
  filter_upwards [hκ, hη] with z h₁ h₂
  rw [Kernel.prod_apply, Kernel.prod_apply, h₁, h₂]

/-- *Any disintegrations give the relatively independent product.* If {lean}`π` and {lean}`q` carry
{lean}`μ` and {lean}`ν` to {lean}`ρ`, and finite kernels {lean}`κ` and {lean}`η` are concentrated on
the fibres of {lean}`π` and {lean}`q` and average back to {lean}`μ` and {lean}`ν`, then the
relatively independent product is $`\int (\kappa(z) \otimes \eta(z))\, d\rho(z)`. -/
theorem relativeIndependentJoining_eq_comp_of_disintegration [MeasurableEq Z]
    (hπ : MeasurePreserving π μ ρ) (hq : MeasurePreserving q ν ρ) {κ : Kernel Z X}
    {η : Kernel Z Y} [IsFiniteKernel κ] [IsFiniteKernel η]
    (hκfib : ∀ᵐ z ∂ρ, ∀ᵐ x ∂κ z, π x = z) (hκ : κ ∘ₘ ρ = μ)
    (hηfib : ∀ᵐ z ∂ρ, ∀ᵐ y ∂η z, q y = z) (hη : η ∘ₘ ρ = ν) :
    relativeIndependentJoining π q μ ν = (κ ×ₖ η) ∘ₘ ρ :=
  relativeIndependentJoining_eq_comp_of_ae_eq hπ (ae_eq_factorDisintegration hπ hκfib hκ)
    (ae_eq_factorDisintegration hq hηfib hη)

/-- *The conditional-integral identity.* If {lean}`π` carries {lean}`μ` to {lean}`ρ`, then for
bounded measurable {lean}`f` on {lean}`X` and {lean}`g` on {lean}`Y`, the integral of $`f(x)\, g(y)`
against the relatively independent product is
$`\int \left(\int f\, d\mu_z\right) \left(\int g\, d\nu_z\right) d\rho(z)`, where $`\mu_z` and
$`\nu_z` are the disintegrations of {lean}`μ` over {lean}`π` and of {lean}`ν` over {lean}`q`. -/
theorem integral_mul_relativeIndependentJoining {L : Type*} [RCLike L]
    (hπ : MeasurePreserving π μ ρ) {f : X → L} {g : Y → L} (hf : Measurable f)
    (hg : Measurable g) {C D : ℝ} (hfC : ∀ x, ‖f x‖ ≤ C) (hgD : ∀ y, ‖g y‖ ≤ D) :
    ∫ p, f p.1 * g p.2 ∂relativeIndependentJoining π q μ ν =
      ∫ z, (∫ x, f x ∂factorDisintegration π μ z) * (∫ y, g y ∂factorDisintegration q ν z) ∂ρ := by
  have : IsFiniteMeasure ρ := by
    rw [← hπ.map_eq]
    infer_instance
  have hint : Integrable (fun p : X × Y ↦ f p.1 * g p.2)
      ((factorDisintegration π μ ×ₖ factorDisintegration q ν) ∘ₘ ρ) := by
    refine Integrable.of_bound ((hf.comp measurable_fst).mul
      (hg.comp measurable_snd)).aestronglyMeasurable (C * D) (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hfC _) (hgD _) (norm_nonneg _) ((norm_nonneg _).trans (hfC p.1))
  rw [relativeIndependentJoining_eq_comp hπ,
    Measure.integral_bind (Kernel.aemeasurable _) hint]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only
  rw [Kernel.prod_apply]
  exact integral_prod_mul f g

/-- *The conditional-integral identity, integrated against {lean}`μ`.* If {lean}`π` carries
{lean}`μ` to {lean}`ρ`, then for bounded measurable {lean}`f` on {lean}`X` and {lean}`g` on
{lean}`Y`, the integral of $`f(x)\, g(y)` against the relatively independent product is
$`\int f(x) \left(\int g\, d\nu_{\pi(x)}\right) d\mu(x)`, where $`\nu_z` is the disintegration of
{lean}`ν` over {lean}`q`. -/
theorem integral_mul_relativeIndependentJoining_eq_integral {L : Type*} [RCLike L]
    (hπ : MeasurePreserving π μ ρ) {f : X → L} {g : Y → L} (hf : Measurable f)
    (hg : Measurable g) {C D : ℝ} (hfC : ∀ x, ‖f x‖ ≤ C) (hgD : ∀ y, ‖g y‖ ≤ D) :
    ∫ p, f p.1 * g p.2 ∂relativeIndependentJoining π q μ ν =
      ∫ x, f x * ∫ y, g y ∂factorDisintegration q ν (π x) ∂μ := by
  have : IsFiniteMeasure ρ := by
    rw [← hπ.map_eq]
    infer_instance
  set G : Z → L := fun z ↦ ∫ y, g y ∂factorDisintegration q ν z
  have hG : Measurable G := (hg.stronglyMeasurable.integral_kernel).measurable
  have hGD (z : Z) : ‖G z‖ ≤ D := by
    have := norm_integral_le_of_norm_le_const (μ := factorDisintegration q ν z)
      (ae_of_all _ hgD)
    rwa [probReal_univ, mul_one] at this
  have hFm : Measurable fun p : Z × X ↦ f p.2 * G p.1 :=
    (hf.comp measurable_snd).mul (hG.comp measurable_fst)
  have hint : Integrable (fun p : Z × X ↦ f p.2 * G p.1) (ρ ⊗ₘ factorDisintegration π μ) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (C * D) (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hfC _) (hGD _) (norm_nonneg _) ((norm_nonneg _).trans (hfC p.2))
  have hmeas : Measurable fun x : X ↦ (π x, x) := hπ.measurable.prodMk measurable_id
  rw [integral_mul_relativeIndependentJoining hπ hf hg hfC hgD]
  simp_rw [← integral_mul_const]
  rw [← Measure.integral_compProd hint, compProd_factorDisintegration hπ,
    integral_map hmeas.aemeasurable hFm.aestronglyMeasurable]

end TauCeti
