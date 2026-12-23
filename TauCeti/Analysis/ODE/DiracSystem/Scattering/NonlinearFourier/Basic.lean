/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Reflection.Integrable
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Function
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary function of the non-linear Fourier transform

For a potential $`q` square-integrable on $`[0, \infty)`, the non-linear Fourier transform
$`\hat{q}` is the infinite-time reflection coefficient $`\rho(\infty, \cdot)` =
{name}`TauCeti.diracScatteringRhoLimit` $`q`, holomorphic on the upper half-plane $`\mathbb{C}_+`
with $`|\hat{q}| \le 1` there. Its *boundary function* $`\hat{q}^*` =
{forward}`TauCeti.diracNonlinearFourierBoundary` $`q` is the nontangential boundary function of
$`\hat{q}` on $`\mathbb{R}` ({name}`TauCeti.upperHalfPlaneBoundaryFun`). By Fatou's theorem for
bounded holomorphic functions,

* $`\hat{q} \to \hat{q}^*(x)` nontangentially through cones of every aperture for almost every $`x`
  ({forward}`TauCeti.ae_tendsto_nontangentialFilter_diracNonlinearFourierBoundary`);
* $`|\hat{q}^*| \le 1` almost everywhere and $`\hat{q} = P[\hat{q}^*]` on $`\mathbb{C}_+`.

For a truncated potential, vanishing almost everywhere after a time $`T \ge 0`, the transform
$`\hat{q} = \rho(T, \cdot)` extends continuously to the closed half-plane, and its boundary function
is $`x \mapsto b(T, x) / a(T, x)`
({forward}`TauCeti.diracNonlinearFourierBoundary_eq_of_ae_eq_zero`). For a potential integrable on
$`[0, \infty)`, $`\hat{q}^*` is the restriction of $`\hat{q}` to $`\mathbb{R}`, it is the uniform
limit on $`\mathbb{R}` of the reflection ratios $`\rho(t, \cdot)`, and it tends to zero at infinity.

## References

* A. Poltoratski, _Pointwise convergence of the non-linear Fourier transform_, Ann. of Math. (2)
  199 (2024), 741–793.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {q : ℝ → ℂ}

/-- The *boundary function* $`\hat{q}^*` of the non-linear Fourier transform
$`\hat{q} = \rho(\infty, \cdot)` of a potential {lean}`q`: the nontangential boundary function on
$`\mathbb{R}` of {lean}`TauCeti.diracScatteringRhoLimit q`. -/
def diracNonlinearFourierBoundary (q : ℝ → ℂ) (x : ℝ) : ℂ :=
  upperHalfPlaneBoundaryFun (diracScatteringRhoLimit q) x

/-- The defining formula of {name}`TauCeti.diracNonlinearFourierBoundary`. -/
theorem diracNonlinearFourierBoundary_def (q : ℝ → ℂ) (x : ℝ) :
    diracNonlinearFourierBoundary q x = upperHalfPlaneBoundaryFun (diracScatteringRhoLimit q) x :=
  (rfl)

/-- The zero potential has zero non-linear Fourier transform on the boundary. -/
@[simp]
theorem diracNonlinearFourierBoundary_zero_potential (x : ℝ) :
    diracNonlinearFourierBoundary 0 x = 0 := by
  have h : diracScatteringRhoLimit (0 : ℝ → ℂ) = fun _ ↦ 0 :=
    funext diracScatteringRhoLimit_zero_potential
  rw [diracNonlinearFourierBoundary_def, h, upperHalfPlaneBoundaryFun_const]

section SquareIntegrable

variable (hq : MemLp q 2 (volume.restrict (Ici 0)))
include hq

/-- The non-linear Fourier transform of a square-integrable potential is bounded by one on
$`\mathbb{C}_+`, in the form used by the boundary-function API. -/
private theorem norm_diracScatteringRhoLimit_le_one' :
    ∀ z ∈ upperHalfPlaneSet, ‖diracScatteringRhoLimit q z‖ ≤ 1 :=
  fun _ hz ↦ norm_diracScatteringRhoLimit_le_one hq hz

/-- *Boundary values of the non-linear Fourier transform.* For a square-integrable potential,
$`\hat{q} \to \hat{q}^*(x)` nontangentially, through cones of every aperture, for almost every $`x`.
-/
theorem ae_tendsto_nontangentialFilter_diracNonlinearFourierBoundary :
    ∀ᵐ x, ∀ α : ℝ, Tendsto (diracScatteringRhoLimit q) (nontangentialFilter α x)
      (𝓝 (diracNonlinearFourierBoundary q x)) :=
  ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun
    (differentiableOn_diracScatteringRhoLimit hq) (norm_diracScatteringRhoLimit_le_one' hq)

/-- For a square-integrable potential, $`\hat{q}^*` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_diracNonlinearFourierBoundary :
    AEStronglyMeasurable (diracNonlinearFourierBoundary q) :=
  aestronglyMeasurable_upperHalfPlaneBoundaryFun (differentiableOn_diracScatteringRhoLimit hq)
    (norm_diracScatteringRhoLimit_le_one' hq)

/-- For a square-integrable potential, $`|\hat{q}^*| \le 1` almost everywhere. -/
theorem ae_norm_diracNonlinearFourierBoundary_le_one :
    ∀ᵐ x, ‖diracNonlinearFourierBoundary q x‖ ≤ 1 :=
  ae_norm_upperHalfPlaneBoundaryFun_le (differentiableOn_diracScatteringRhoLimit hq)
    (norm_diracScatteringRhoLimit_le_one' hq)

/-- For a square-integrable potential, $`\hat{q}^* \in L^\infty(\mathbb{R})`. -/
theorem memLp_top_diracNonlinearFourierBoundary :
    MemLp (diracNonlinearFourierBoundary q) ⊤ :=
  memLp_top_upperHalfPlaneBoundaryFun (differentiableOn_diracScatteringRhoLimit hq)
    (norm_diracScatteringRhoLimit_le_one' hq)

/-- For a square-integrable potential, $`\hat{q}^*` is integrable for the Poisson measure
$`dx / (1 + x^2)`. -/
theorem integrable_upperHalfPlanePoissonMeasure_diracNonlinearFourierBoundary :
    Integrable (diracNonlinearFourierBoundary q) upperHalfPlanePoissonMeasure :=
  integrable_upperHalfPlanePoissonMeasure_upperHalfPlaneBoundaryFun
    (differentiableOn_diracScatteringRhoLimit hq) (norm_diracScatteringRhoLimit_le_one' hq)

/-- For a square-integrable potential, the non-linear Fourier transform is the Poisson integral
of its boundary function on $`\mathbb{C}_+`. -/
theorem diracScatteringRhoLimit_eq_upperHalfPlanePoissonIntegralFun {z : ℂ} (hz : 0 < z.im) :
    diracScatteringRhoLimit q z =
      upperHalfPlanePoissonIntegralFun (diracNonlinearFourierBoundary q) z :=
  eq_upperHalfPlanePoissonIntegralFun_upperHalfPlaneBoundaryFun
    (differentiableOn_diracScatteringRhoLimit hq) (norm_diracScatteringRhoLimit_le_one' hq) hz

end SquareIntegrable

/-- *Truncations.* If {lean}`q` is integrable on $`[0, T]` and vanishes almost everywhere after
$`T \ge 0`, then the boundary function of $`\hat{q}` is $`x \mapsto b(T, x) / a(T, x)`. -/
theorem diracNonlinearFourierBoundary_eq_of_ae_eq_zero {T : ℝ} (hq : IntegrableOn q (Icc 0 T))
    (hT : 0 ≤ T) (h0 : ∀ᵐ u ∂volume.restrict (Ioi T), q u = 0) (x : ℝ) :
    diracNonlinearFourierBoundary q x = diracScatteringB q T x / diracScatteringA q T x := by
  rw [diracNonlinearFourierBoundary_def, upperHalfPlaneBoundaryFun_eq_of_continuousOn
    (continuousOn_diracScatteringRhoLimit_of_ae_eq_zero hq hT h0),
    diracScatteringRhoLimit_eq_diracScatteringRho_of_ae_eq_zero hq hT (by simp) h0,
    diracScatteringRho_def]

section Integrable

variable (hq : IntegrableOn q (Ici 0))
include hq

/-- For a potential integrable on $`[0, \infty)`, the boundary function of $`\hat{q}` is its
restriction to $`\mathbb{R}`. -/
theorem diracNonlinearFourierBoundary_eq_of_integrable (x : ℝ) :
    diracNonlinearFourierBoundary q x = diracScatteringRhoLimit q x :=
  upperHalfPlaneBoundaryFun_eq_of_continuousOn
    (continuousOn_diracScatteringRhoLimit_of_integrable hq) x

/-- For a potential integrable on $`[0, \infty)`, $`\hat{q}^*` is continuous. -/
theorem continuous_diracNonlinearFourierBoundary_of_integrable :
    Continuous (diracNonlinearFourierBoundary q) := by
  rw [funext (diracNonlinearFourierBoundary_eq_of_integrable hq)]
  exact (continuousOn_diracScatteringRhoLimit_of_integrable hq).comp_continuous
    continuous_ofReal fun _ ↦ by simp

/-- For a potential integrable on $`[0, \infty)`, $`\hat{q}^*` is the uniform limit on $`\mathbb{R}`
of the reflection ratios $`\rho(t, x) = b(t, x) / a(t, x)` as $`t \to \infty`. -/
theorem tendstoUniformly_diracScatteringRho_diracNonlinearFourierBoundary_of_integrable :
    TendstoUniformly (fun t (x : ℝ) ↦ diracScatteringRho q t x)
      (diracNonlinearFourierBoundary q) atTop := by
  have h := (tendstoUniformlyOn_diracScatteringRho_of_integrable hq).comp ((↑) : ℝ → ℂ)
  have hpre : ((↑) : ℝ → ℂ) ⁻¹' {z | 0 ≤ z.im} = univ := by ext; simp
  rw [hpre, tendstoUniformlyOn_univ] at h
  rw [funext (diracNonlinearFourierBoundary_eq_of_integrable hq)]
  exact h

/-- For a potential integrable on $`[0, \infty)`, $`\hat{q}^*(x) \to 0` as $`|x| \to \infty`. -/
theorem tendsto_diracNonlinearFourierBoundary_cocompact_of_integrable :
    Tendsto (diracNonlinearFourierBoundary q) (cocompact ℝ) (𝓝 0) := by
  rw [funext (diracNonlinearFourierBoundary_eq_of_integrable hq)]
  refine (tendsto_diracScatteringRhoLimit_cocompact_of_integrable hq).comp ?_
  exact tendsto_inf.2 ⟨Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact,
    tendsto_principal.2 (Eventually.of_forall fun _ ↦ by simp)⟩

end Integrable

end TauCeti
