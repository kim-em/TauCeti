/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Vorticity.Pairing
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Embedding
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak vorticity equation in the plane

Let $`E` be an oriented Euclidean plane with quarter turn $`J`. The weak scalar vorticity of a
velocity field $`u` with weak derivative $`\nabla u` is
$`\omega = -\operatorname{trace}(J \nabla u)` ({name}`Orientation.weakScalarVorticity`), which is
$`\partial_1 u_2 - \partial_2 u_1` in every positively oriented orthonormal frame
({name}`Orientation.weakScalarVorticity_eq_inner_sub_inner`). This file shows that the vorticity of
a weak solution of the Navier–Stokes equations with force $`f` satisfies the vorticity equation

$`\partial_t \omega + u \cdot \nabla \omega = \nu \Delta \omega + \operatorname{curl} f`

weakly
({forward}`TauCeti.IsNavierStokesWeakSolution.hasWeakLineDerivOn_integral_weakScalarVorticity_mul`):
for every scalar test function $`\chi`, the function $`t \mapsto \int \omega(t) \chi` has weak
derivative
$`\int \langle f(t), -J \nabla \chi \rangle + \nu \int \omega(t) \Delta \chi + \int \omega(t) \langle u(t), \nabla \chi \rangle`
on the interval of existence, where $`\int \langle f(t), -J \nabla \chi \rangle` is the weak form of
$`\int \operatorname{curl} f(t) \chi`. No regularity beyond the energy class is needed: $`\omega(t)`
lies in $`L^2` at almost every time.

## The argument

The curl $`-J \nabla\chi` of a test function is a solenoidal test field
({name}`Orientation.curlCLM`), and testing the weak formulation of the velocity equation against it
gives the vorticity equation. The three terms are the pairings
{name}`Orientation.integral_inner_curlCLM`,
{name}`Orientation.integral_hilbertSchmidtInner_fderiv_curlCLM` and
{name}`Orientation.integral_inner_fderiv_curlCLM_apply`; the last one needs $`u \in L^4`, which
Ladyzhenskaya's inequality provides in the plane.

## References

* A. J. Majda, A. L. Bertozzi, _Vorticity and Incompressible Flow_, Cambridge University Press,
  2002, Chapter 2 (the vorticity-stream formulation in two dimensions).
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, American Mathematical Society, 2022, Theorem 4.5
  (the two-dimensional theory on $`\mathbb{R}^2`).
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace Module Set SolenoidalW1p
open scoped ENNReal InnerProductSpace Gradient Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2)) {μ : Measure E}
  [μ.IsAddHaarMeasure]

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- *The weak vorticity equation in the plane.* Let {lean}`E` be an oriented plane with quarter turn
$`J` and an additive Haar measure {lean}`μ`, let $`\nu \in \mathbb{R}`, and let {lean}`u` be a weak
solution of the Navier–Stokes equations on $`(a, b)` with force {lean}`f`. Its weak scalar vorticity
$`\omega(t) = -\operatorname{trace}(J \nabla u(t))`, which is $`\partial_1 u_2 - \partial_2 u_1` in
a positively oriented orthonormal frame, solves the vorticity equation
$`\partial_t \omega + u \cdot \nabla \omega = \nu \Delta \omega + \operatorname{curl} f` weakly: for
every test function {lean}`χ`, the function $`t \mapsto \int \omega(t) \chi` has the weak derivative
$`\int \langle f(t), -J \nabla \chi \rangle + \nu \int \omega(t) \Delta \chi + \int \omega(t) \langle u(t), \nabla \chi \rangle`
on $`(a, b)`. -/
theorem IsNavierStokesWeakSolution.hasWeakLineDerivOn_integral_weakScalarVorticity_mul
    {ν a b : ℝ} {f : ℝ → Lp E 2 μ} {u₀ : (solenoidalLp E 2 μ).toSubmodule}
    {u : ℝ → SolenoidalW1p E 2 μ} (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (χ : 𝓓((⊤ : Opens E), ℝ)) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ∫ x, o.weakScalarVorticity (weakFDerivL E 2 μ (u t)) x * χ x ∂μ)
      (fun t ↦ ∫ x, ⟪f t x, o.curlCLM χ x⟫_ℝ ∂μ +
        ν * (∫ x, o.weakScalarVorticity (weakFDerivL E 2 μ (u t)) x *
          (LineDeriv.laplacianCLM ℝ E 𝓓((⊤ : Opens E), ℝ) χ) x ∂μ) +
        ∫ x, o.weakScalarVorticity (weakFDerivL E 2 μ (u t)) x *
          ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x, ∇ (χ : E → ℝ) x⟫_ℝ ∂μ) 1 := by
  refine ((h.hasWeakLineDerivOn _ (o.curlCLM_mem_solenoidalSubmodule χ)).congr_ae
    (.of_forall fun t ↦ o.integral_inner_curlCLM (hasWeakFDerivOn (u t)) χ)).congr_ae_deriv
    (.of_forall fun t ↦ ?_)
  have hw := hasWeakFDerivOn (u t)
  -- In the plane `u(t) ∈ L⁴`, by Ladyzhenskaya's inequality.
  have hw4 : MemLp (toLpL E 2 μ (u t) : Lp E 2 μ) 4 μ :=
    hw.memLp_four (by simp [(Fact.out : finrank ℝ E = 2)]) (Lp.memLp _) (Lp.memLp _)
  have hsol : IsSolenoidalOn μ ⊤ ⇑(toLpL E 2 μ (u t) : Lp E 2 μ) :=
    coeFn_prev_subtypeₗᵢ (u t) ▸ (u t).isSolenoidalOn
  dsimp only
  rw [o.integral_hilbertSchmidtInner_fderiv_curlCLM hw χ,
    o.integral_inner_fderiv_curlCLM_apply hsol hw (Lp.memLp _) hw4 (Lp.memLp _) χ]
  ring

end TauCeti
