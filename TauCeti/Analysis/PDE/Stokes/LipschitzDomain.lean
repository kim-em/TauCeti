/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
public import TauCeti.Analysis.PDE.Stokes.CoordinateFree
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Topology.Algebra.Module.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# Boundary work and Lorentz reciprocity on bounded Lipschitz domains

Let $`\Omega` be a bounded Lipschitz domain in a finite-dimensional real inner product space $`F` of
dimension at least two, with outer normal
$`\nu = \operatorname{outerNormal}(\operatorname{volume}, \top, \Omega)` and surface measure
$`H^{n-1} = \mu H^E[\operatorname{finrank}(\mathbb{R}, F) - 1]` on its frontier. For a velocity
$`u`, a pressure $`p` and a constant viscosity $`\mu`, let
$`\sigma(u,p) = -p I + \mu (Du + Du^\dagger)` be the coordinate-free Newtonian stress
{name}`TauCeti.Stokes.stressOperator`, and write $`e(u) = (Du + Du^\dagger) / 2` for the strain,
spelled $`\operatorname{selfAdjointPart}(\mathbb{R}, \operatorname{fderiv}(\mathbb{R}, u, x))`. The
_boundary work_ of the stress of $`(u,p)` against a comparison velocity $`v` is

$`B_\Omega(v;u,p) = \int_{\partial\Omega} v \cdot \sigma(u,p) \nu \, dH^{n-1}`
({forward}`TauCeti.Stokes.boundaryWork`).

This file integrates the pointwise identity
$`\operatorname{div}(\sigma(u,p) v) = (\operatorname{Div} \sigma(u,p)) \cdot v + 2\mu\, e(u) : e(v) - p \operatorname{div} v`
({name}`TauCeti.Stokes.trace_fderiv_stressOperator_apply`) over $`\Omega` by the divergence theorem
{name}`Set.IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal_of_isBounded`.
The velocities are $`C^2`, the pressures $`C^1` and the comparison velocity $`C^1` at every point of
$`\operatorname{closure}(\Omega)`; the steady Stokes equations
$`\operatorname{Div} \sigma(u,p) + f = 0` and $`\operatorname{div}(u) = 0` are assumed only in
$`\Omega`, where
$`\operatorname{Div} \sigma = \operatorname{traceL}(\operatorname{fderiv}(\mathbb{R}, \sigma, x))`
is the divergence of the operator field $`\sigma`. The body force $`f` needs no regularity of its
own: on $`\Omega` it is $`-\operatorname{Div} \sigma(u,p)`.

## Main results

* {forward}`TauCeti.Stokes.boundaryWork_add_right`, {forward}`TauCeti.Stokes.boundaryWork_add_left`
  and their companions {forward}`TauCeti.Stokes.boundaryWork_zero_right`,
  {forward}`TauCeti.Stokes.boundaryWork_smul_right`,
  {forward}`TauCeti.Stokes.boundaryWork_zero_left` and
  {forward}`TauCeti.Stokes.boundaryWork_smul_left`:
  $`B_\Omega(v;u,p)` is linear in $`v` and in the pair $`(u,p)`.
* {forward}`TauCeti.Stokes.boundaryWork_add_setIntegral_inner`: the *general work identity*
  $`B_\Omega(v;u,p) + \int_\Omega v \cdot f = \int_\Omega (2\mu\, e(u) : e(v) - p \operatorname{div} v)`,
  for a solution $`(u,p)` of the momentum equation with body force $`f` and any $`C^1` comparison
  velocity $`v`. Neither field need be incompressible, and $`v` need not solve any equation.
* {forward}`TauCeti.Stokes.boundaryWork_reciprocity`: *Lorentz reciprocity*
  $`B_\Omega(v;u,p) + \int_\Omega v \cdot f = B_\Omega(u;v,q) + \int_\Omega u \cdot g` for two
  incompressible solutions $`(u,p,f)` and $`(v,q,g)` with the same viscosity, and its force-free
  form {forward}`TauCeti.Stokes.boundaryWork_reciprocity_of_force_eq_zero`.
* {forward}`TauCeti.Stokes.boundaryWork_dissipation`: the *work–dissipation identity*
  $`B_\Omega(u;u,p) + \int_\Omega u \cdot f = 2\mu \int_\Omega e(u) : e(u)` for an incompressible
  solution, which is nonnegative when $`\mu \ge 0`
  ({forward}`TauCeti.Stokes.boundaryWork_dissipation_nonneg`).

All identities hold for every real viscosity, and the domain need not be connected. The bounded
Lipschitz domains $`\Omega \subseteq \operatorname{WithLp}(2, \mathbb{R} \times E)` of
{name}`Set.IsLipschitzDomainWith` are included through
{name}`Set.IsLipschitzDomainWith.isLipschitzDomain`.

## References

* Sangtae Kim and Seppo J. Karrila, _Microhydrodynamics: Principles and Selected Applications_,
  Butterworth–Heinemann, 1991, §2.2 (energy dissipation) and §2.3 (the Lorentz reciprocal
  theorem).
* John Happel and Howard Brenner, _Low Reynolds Number Hydrodynamics_, 1983 edition, §3-5.
-/

public section

open ContinuousLinearMap MeasureTheory Module Set
open scoped InnerProductSpace Topology

namespace TauCeti.Stokes

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Boundary work on a Lipschitz domain -/

section Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] {Ω : Set F}

/-- The *boundary work*
$`B_\Omega(v;u,p) = \int_{\partial\Omega} v \cdot \sigma(u,p) \nu \, dH^{n-1}` of the stress of a
velocity {lean}`u` and a pressure {lean}`p`, with viscosity {lean}`μ`, against a comparison velocity
{lean}`v` on the frontier of {lean}`Ω`. Here $`\nu`, given by {name}`TauCeti.outerNormal` applied to
$`\operatorname{volume}`, $`\top` and $`\Omega` is the outer normal of {lean}`Ω`, $`\sigma(u,p) \nu`
is the traction, and $`H^{n-1} = \mu H^E[\operatorname{finrank}(\mathbb{R}, F) - 1]` is the surface
measure. -/
noncomputable def boundaryWork (Ω : Set F) (μ : ℝ) (u : F → F) (p : F → ℝ) (v : F → F) : ℝ :=
  ∫ x in frontier Ω, ⟪v x, stressOperator μ u p x (outerNormal volume ⊤ Ω x)⟫_ℝ
    ∂μHE[finrank ℝ F - 1]

theorem boundaryWork_def (Ω : Set F) (μ : ℝ) (u : F → F) (p : F → ℝ) (v : F → F) :
    boundaryWork Ω μ u p v = ∫ x in frontier Ω,
      ⟪v x, stressOperator μ u p x (outerNormal volume ⊤ Ω x)⟫_ℝ ∂μHE[finrank ℝ F - 1] :=
  (rfl)

/-! #### Linearity of the boundary work

The boundary work is linear in the comparison velocity $`v` and in the velocity–pressure pair
$`(u,p)`. Additivity needs the two integrands to be integrable on the frontier, and additivity in
$`(u,p)` also needs the velocities to be differentiable there, so that
$`D(u_1 + u_2) = Du_1 + Du_2`. -/

@[simp]
theorem boundaryWork_zero_right (Ω : Set F) (μ : ℝ) (u : F → F) (p : F → ℝ) :
    boundaryWork Ω μ u p 0 = 0 := by
  simp [boundaryWork_def]

theorem boundaryWork_smul_right (Ω : Set F) (μ : ℝ) (u : F → F) (p : F → ℝ) (c : ℝ)
    (v : F → F) : boundaryWork Ω μ u p (c • v) = c * boundaryWork Ω μ u p v := by
  simp only [boundaryWork_def, Pi.smul_apply, real_inner_smul_left, integral_const_mul]

/-- Additivity of the boundary work in the comparison velocity, for integrable work densities. -/
theorem boundaryWork_add_right (μ : ℝ) {u v w : F → F} {p : F → ℝ}
    (hv : IntegrableOn (fun x ↦ ⟪v x, stressOperator μ u p x (outerNormal volume ⊤ Ω x)⟫_ℝ)
      (frontier Ω) μHE[finrank ℝ F - 1])
    (hw : IntegrableOn (fun x ↦ ⟪w x, stressOperator μ u p x (outerNormal volume ⊤ Ω x)⟫_ℝ)
      (frontier Ω) μHE[finrank ℝ F - 1]) :
    boundaryWork Ω μ u p (v + w) = boundaryWork Ω μ u p v + boundaryWork Ω μ u p w := by
  simp only [boundaryWork_def, Pi.add_apply, inner_add_left]
  exact integral_add hv hw

@[simp]
theorem boundaryWork_zero_left (Ω : Set F) (μ : ℝ) (v : F → F) :
    boundaryWork Ω μ 0 0 v = 0 := by
  simp [boundaryWork_def]

theorem boundaryWork_smul_left (Ω : Set F) (μ c : ℝ) (u : F → F) (p : F → ℝ) (v : F → F) :
    boundaryWork Ω μ (c • u) (c • p) v = c * boundaryWork Ω μ u p v := by
  simp only [boundaryWork_def, stressOperator_smul, smul_apply, real_inner_smul_right,
    integral_const_mul]

/-- Additivity of the boundary work in the velocity–pressure pair, for velocities differentiable
on the frontier and integrable work densities. -/
theorem boundaryWork_add_left (μ : ℝ) {u₁ u₂ v : F → F} {p₁ p₂ : F → ℝ}
    (hu₁ : ∀ x ∈ frontier Ω, DifferentiableAt ℝ u₁ x)
    (hu₂ : ∀ x ∈ frontier Ω, DifferentiableAt ℝ u₂ x)
    (h₁ : IntegrableOn (fun x ↦ ⟪v x, stressOperator μ u₁ p₁ x (outerNormal volume ⊤ Ω x)⟫_ℝ)
      (frontier Ω) μHE[finrank ℝ F - 1])
    (h₂ : IntegrableOn (fun x ↦ ⟪v x, stressOperator μ u₂ p₂ x (outerNormal volume ⊤ Ω x)⟫_ℝ)
      (frontier Ω) μHE[finrank ℝ F - 1]) :
    boundaryWork Ω μ (u₁ + u₂) (p₁ + p₂) v =
      boundaryWork Ω μ u₁ p₁ v + boundaryWork Ω μ u₂ p₂ v := by
  rw [boundaryWork_def, setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by
    rw [stressOperator_add μ p₁ p₂ (hu₁ x hx) (hu₂ x hx), add_apply, inner_add_right]]
  exact integral_add h₁ h₂

/-- *General work identity on a bounded Lipschitz domain.* Let {lean}`Ω` be a bounded Lipschitz
domain in a space of dimension at least two. If the velocity {lean}`u` is $`C^2` and the pressure
{lean}`p` is $`C^1` at every point of {lean}`closure Ω`, and the momentum equation
$`\operatorname{Div} \sigma(u,p) + f = 0` holds in {lean}`Ω`, then for every comparison velocity
{lean}`v` that is $`C^1` at every point of {lean}`closure Ω`,

$`B_\Omega(v;u,p) + \int_\Omega v \cdot f = \int_\Omega (2\mu\, e(u) : e(v) - p \operatorname{div} v)`.

Neither field need be incompressible, and {lean}`v` need not satisfy any equation. -/
theorem boundaryWork_add_setIntegral_inner (hn : 2 ≤ finrank ℝ F) (hΩ : Ω.IsLipschitzDomain E)
    (hb : Bornology.IsBounded Ω) (μ : ℝ) {u v f : F → F} {p : F → ℝ}
    (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) (hp : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 p x)
    (hv : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 v x)
    (hm : ∀ x ∈ Ω, traceL (fderiv ℝ (stressOperator μ u p) x) + f x = 0) :
    boundaryWork Ω μ u p v + ∫ x in Ω, ⟪v x, f x⟫_ℝ =
      ∫ x in Ω, 2 * μ * LinearMap.trace ℝ F ((selfAdjointPart ℝ (fderiv ℝ u x) : F →L[ℝ] F) ∘L
          (selfAdjointPart ℝ (fderiv ℝ v x) : F →L[ℝ] F)) -
        p x * LinearMap.trace ℝ F (fderiv ℝ v x) := by
  have hΩm : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hσ : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 (stressOperator μ u p) x := fun x hx ↦
    contDiffAt_stressOperator μ (hu x hx) (hp x hx)
  -- The pairing `Div σ · v` and the contraction `σ : Dv` are continuous on the compact closure
  -- of `Ω`, hence integrable on `Ω`.
  have hI₁ : IntegrableOn (fun x ↦ ⟪traceL (fderiv ℝ (stressOperator μ u p) x), v x⟫_ℝ) Ω := by
    refine (ContinuousOn.integrableOn_compact hb.isCompact_closure fun x hx ↦ ?_).mono_set
      subset_closure
    have h : ContinuousAt (fun y ↦ traceL (fderiv ℝ (stressOperator μ u p) y)) x :=
      (traceL (E := F) (F := F)).continuous.continuousAt.comp
        ((hσ x hx).continuousAt_fderiv one_ne_zero)
    exact (h.inner (hv x hx).continuousAt).continuousWithinAt
  have hI₂ : IntegrableOn (fun x ↦ 2 * μ * LinearMap.trace ℝ F
      ((selfAdjointPart ℝ (fderiv ℝ u x) : F →L[ℝ] F) ∘L
        (selfAdjointPart ℝ (fderiv ℝ v x) : F →L[ℝ] F)) -
      p x * LinearMap.trace ℝ F (fderiv ℝ v x)) Ω := by
    refine ((ContinuousOn.integrableOn_compact hb.isCompact_closure fun x hx ↦
      (continuous_trace.continuousAt.comp ((hσ x hx).continuousAt.clm_comp
        ((hv x hx).continuousAt_fderiv one_ne_zero))).continuousWithinAt).mono_set
      subset_closure).congr_fun (fun x _ ↦ ?_) hΩm
    rw [Function.comp_apply, stressOperator_def, trace_newtonianStressOperator_comp]
  -- The divergence theorem for the work flux `σ(u,p) v`.
  have hdiv := hΩ.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal_of_isBounded hn hb
    (φ := fun y ↦ stressOperator μ u p y (v y)) fun x hx ↦ (hσ x hx).clm_apply (hv x hx)
  have hB : boundaryWork Ω μ u p v = ∫ x in frontier Ω,
      ⟪stressOperator μ u p x (v x), outerNormal volume ⊤ Ω x⟫_ℝ ∂μHE[finrank ℝ F - 1] :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      ((isSelfAdjoint_stressOperator μ u p x).isSymmetric _ _).symm)
  -- In `Ω` the body force is `-Div σ(u,p)`.
  have hf : ∫ x in Ω, ⟪v x, f x⟫_ℝ =
      -∫ x in Ω, ⟪traceL (fderiv ℝ (stressOperator μ u p) x), v x⟫_ℝ := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩm fun x hx ↦ ?_
    rw [eq_neg_of_add_eq_zero_right (hm x hx), inner_neg_right, real_inner_comm]
  rw [hB, ← hdiv, hf, setIntegral_congr_fun hΩm fun x hx ↦
    trace_fderiv_stressOperator_apply μ
      (((hu x (subset_closure hx)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      ((hp x (subset_closure hx)).differentiableAt one_ne_zero)
      ((hv x (subset_closure hx)).differentiableAt one_ne_zero)]
  simp_rw [add_sub_assoc]
  rw [integral_add hI₁ hI₂]
  ring

/-- The general work identity with zero body force: for a solution $`(u,p)` of
$`\operatorname{Div} \sigma(u,p) = 0` in {lean}`Ω` and any comparison velocity {lean}`v` that is
$`C^1` near {lean}`closure Ω`,
$`B_\Omega(v;u,p) = \int_\Omega (2\mu\, e(u) : e(v) - p \operatorname{div} v)`. -/
theorem boundaryWork_eq_setIntegral_of_traceL_fderiv_stressOperator_eq_zero
    (hn : 2 ≤ finrank ℝ F) (hΩ : Ω.IsLipschitzDomain E) (hb : Bornology.IsBounded Ω) (μ : ℝ)
    {u v : F → F} {p : F → ℝ}
    (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) (hp : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 p x)
    (hv : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 v x)
    (hm : ∀ x ∈ Ω, traceL (fderiv ℝ (stressOperator μ u p) x) = 0) :
    boundaryWork Ω μ u p v =
      ∫ x in Ω, 2 * μ * LinearMap.trace ℝ F ((selfAdjointPart ℝ (fderiv ℝ u x) : F →L[ℝ] F) ∘L
          (selfAdjointPart ℝ (fderiv ℝ v x) : F →L[ℝ] F)) -
        p x * LinearMap.trace ℝ F (fderiv ℝ v x) := by
  simpa using boundaryWork_add_setIntegral_inner hn hΩ hb μ hu hp hv (f := 0)
    fun x hx ↦ by simpa using hm x hx

/-- *Lorentz reciprocity on a bounded Lipschitz domain.* For two incompressible solutions $`(u,p,f)`
and $`(v,q,g)` of the steady Stokes equations in {lean}`Ω` with the same real viscosity, with $`C^2`
velocities and $`C^1` pressures near {lean}`closure Ω`, the total traction and body-force work is
symmetric:

$`B_\Omega(v;u,p) + \int_\Omega v \cdot f = B_\Omega(u;v,q) + \int_\Omega u \cdot g`. -/
theorem boundaryWork_reciprocity (hn : 2 ≤ finrank ℝ F) (hΩ : Ω.IsLipschitzDomain E)
    (hb : Bornology.IsBounded Ω) (μ : ℝ) {u v f g : F → F} {p q : F → ℝ}
    (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) (hp : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 p x)
    (hv : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 v x) (hq : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 q x)
    (huf : ∀ x ∈ Ω, traceL (fderiv ℝ (stressOperator μ u p) x) + f x = 0)
    (hvg : ∀ x ∈ Ω, traceL (fderiv ℝ (stressOperator μ v q) x) + g x = 0)
    (hdu : ∀ x ∈ Ω, LinearMap.trace ℝ F (fderiv ℝ u x) = 0)
    (hdv : ∀ x ∈ Ω, LinearMap.trace ℝ F (fderiv ℝ v x) = 0) :
    boundaryWork Ω μ u p v + ∫ x in Ω, ⟪v x, f x⟫_ℝ =
      boundaryWork Ω μ v q u + ∫ x in Ω, ⟪u x, g x⟫_ℝ := by
  rw [boundaryWork_add_setIntegral_inner hn hΩ hb μ hu hp
      (fun x hx ↦ (hv x hx).of_le (by norm_num)) huf,
    boundaryWork_add_setIntegral_inner hn hΩ hb μ hv hq
      (fun x hx ↦ (hu x hx).of_le (by norm_num)) hvg]
  refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
  rw [hdu x hx, hdv x hx, mul_zero, mul_zero, sub_zero, sub_zero, toLinearMap_comp,
    LinearMap.trace_comp_comm', ← toLinearMap_comp]

/-- *Lorentz reciprocity without body forces.* For two incompressible force-free solutions with
the same real viscosity, $`B_\Omega(v;u,p) = B_\Omega(u;v,q)`. -/
theorem boundaryWork_reciprocity_of_force_eq_zero (hn : 2 ≤ finrank ℝ F)
    (hΩ : Ω.IsLipschitzDomain E) (hb : Bornology.IsBounded Ω) (μ : ℝ) {u v : F → F}
    {p q : F → ℝ}
    (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) (hp : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 p x)
    (hv : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 v x) (hq : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 q x)
    (hum : ∀ x ∈ Ω, traceL (fderiv ℝ (stressOperator μ u p) x) = 0)
    (hvm : ∀ x ∈ Ω, traceL (fderiv ℝ (stressOperator μ v q) x) = 0)
    (hdu : ∀ x ∈ Ω, LinearMap.trace ℝ F (fderiv ℝ u x) = 0)
    (hdv : ∀ x ∈ Ω, LinearMap.trace ℝ F (fderiv ℝ v x) = 0) :
    boundaryWork Ω μ u p v = boundaryWork Ω μ v q u := by
  simpa using boundaryWork_reciprocity hn hΩ hb μ hu hp hv hq (f := 0) (g := 0)
    (fun x hx ↦ by simpa using hum x hx) (fun x hx ↦ by simpa using hvm x hx) hdu hdv

/-- *Work–dissipation identity on a bounded Lipschitz domain.* For an incompressible solution
$`(u,p,f)` of the steady Stokes equations in {lean}`Ω`, with {lean}`u` $`C^2` and {lean}`p` $`C^1`
near {lean}`closure Ω`, the boundary work plus the body-force work is the dissipation

$`B_\Omega(u;u,p) + \int_\Omega u \cdot f = 2\mu \int_\Omega e(u) : e(u)`,

for every real viscosity {lean}`μ`. -/
theorem boundaryWork_dissipation (hn : 2 ≤ finrank ℝ F) (hΩ : Ω.IsLipschitzDomain E)
    (hb : Bornology.IsBounded Ω) (μ : ℝ) {u f : F → F} {p : F → ℝ}
    (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) (hp : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 p x)
    (huf : ∀ x ∈ Ω, traceL (fderiv ℝ (stressOperator μ u p) x) + f x = 0)
    (hdu : ∀ x ∈ Ω, LinearMap.trace ℝ F (fderiv ℝ u x) = 0) :
    boundaryWork Ω μ u p u + ∫ x in Ω, ⟪u x, f x⟫_ℝ =
      2 * μ * ∫ x in Ω, LinearMap.trace ℝ F
        ((selfAdjointPart ℝ (fderiv ℝ u x) : F →L[ℝ] F) ∘L
          (selfAdjointPart ℝ (fderiv ℝ u x) : F →L[ℝ] F)) := by
  rw [boundaryWork_add_setIntegral_inner hn hΩ hb μ hu hp
      (fun x hx ↦ (hu x hx).of_le (by norm_num)) huf, ← integral_const_mul]
  refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
  rw [hdu x hx, mul_zero, sub_zero]

/-- For nonnegative viscosity, the boundary work plus the body-force work of an incompressible
solution against its own velocity is nonnegative. -/
theorem boundaryWork_dissipation_nonneg (hn : 2 ≤ finrank ℝ F) (hΩ : Ω.IsLipschitzDomain E)
    (hb : Bornology.IsBounded Ω) {μ : ℝ} (hμ : 0 ≤ μ) {u f : F → F} {p : F → ℝ}
    (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) (hp : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 p x)
    (huf : ∀ x ∈ Ω, traceL (fderiv ℝ (stressOperator μ u p) x) + f x = 0)
    (hdu : ∀ x ∈ Ω, LinearMap.trace ℝ F (fderiv ℝ u x) = 0) :
    0 ≤ boundaryWork Ω μ u p u + ∫ x in Ω, ⟪u x, f x⟫_ℝ := by
  rw [boundaryWork_dissipation hn hΩ hb μ hu hp huf hdu]
  refine mul_nonneg (mul_nonneg zero_le_two hμ)
    (setIntegral_nonneg hΩ.isOpen.measurableSet fun x _ ↦ ?_)
  -- The strain `e = (Du + Du†) / 2` is self-adjoint, so `e ∘ e = e† ∘ e` is positive.
  set e : F →L[ℝ] F := (selfAdjointPart ℝ (fderiv ℝ u x) : F →L[ℝ] F)
  have he : adjoint e = e := by
    rw [← star_eq_adjoint]
    exact (selfAdjointPart ℝ (fderiv ℝ u x)).prop.star_eq
  have h := (isPositive_adjoint_comp_self e).toLinearMap.trace_nonneg
  rwa [he] at h

end Domain

end TauCeti.Stokes
