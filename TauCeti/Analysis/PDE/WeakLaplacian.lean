/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import scripts.DocRoles

set_option doc.verso true

/-!
# Green's identity for $`H^1` functions and distributional solutions of Poisson's equation

Let $`\Omega \subseteq \mathbb{R}^n` be open and let $`u \in H^1(\Omega)`. Against a test function
$`\varphi` on $`\Omega`, the energy form of $`-\Delta` is Green's identity
$`\int_{\Omega} \nabla \varphi \cdot \nabla u = -\int \Delta \varphi \, u`, with no boundary
condition on $`u`. Since the test functions are dense in $`H^1_0(\Omega)`, a distributional solution
$`u \in H^1(\Omega)` of $`-\Delta u = f`, with $`f \in L^2(\Omega)`, is therefore a weak solution:
$`\int_{\Omega} \nabla v \cdot \nabla u = \int_{\Omega} f v` for every $`v \in H^1_0(\Omega)`.

## Main declarations

* {forward}`TauCeti.PDE.energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_neg_integral_laplacian_smul`:
  Green's identity $`\int_{\Omega} \nabla \varphi \cdot \nabla u = -\int \Delta \varphi \, u` for
  $`u \in H^1(\Omega)` and a test function $`\varphi`.
* {forward}`TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_of_forall_integral_laplacian_smul_eq`:
  if $`u \in H^1(\Omega)` solves $`-\Delta u = f` in the sense of distributions on $`\Omega`, with
  $`f \in L^2(\Omega)`, then $`\int_{\Omega} \nabla v \cdot \nabla u = \int_{\Omega} f v` for every
  $`v \in H^1_0(\Omega)`.
* {forward (full := TauCeti.PDE.forall_energyFormH1_one_zero_zero_eq_setIntegral_iff_forall_neg_setIntegral_laplacian_mul_eq)}`forall_energyFormH1_one_zero_zero_eq_setIntegral_iff_forall_neg_setIntegral_laplacian_mul_eq`:
  $`u \in H^1(\Omega)` satisfies $`\int_{\Omega} \nabla v \cdot \nabla u = \int_{\Omega} f v` for
  every $`v \in H^1_0(\Omega)` exactly when $`-\Delta u = f` in the sense of distributions on
  $`\Omega`.
* {forward}`TauCeti.PDE.isWeakSolutionDirichlet_one_zero_zero_iff_forall_neg_setIntegral_laplacian_mul_eq`:
  $`u \in H^1_0(\Omega)` is a weak solution of $`-\Delta u = f` exactly when $`-\Delta u = f` in the
  sense of distributions on $`\Omega`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 6.1.2 (the weak formulation).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open InnerProductSpace Laplacian _root_.MeasureTheory TopologicalSpace
open scoped Distributions Gradient InnerProductSpace

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)} {w : EuclideanSpace ℝ ι → ℝ}

/-- *Green's identity against a test function.* Let $`u \in H^1(\Omega)` agree almost everywhere on
$`\Omega` with a function {lean}`w`. For a test function {lean}`φ` on $`\Omega`, the energy form of
$`-\Delta` is $`\int_{\Omega} \nabla \varphi \cdot \nabla u = -\int \Delta \varphi \, w`. No
boundary condition is imposed on {lean}`u`. -/
theorem energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_neg_integral_laplacian_smul [DecidableEq ι]
    {u : W1p mu Omega 2} (hu : W1p.value u =ᵐ[mu.restrict Omega] w) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 (fun _ => 1) 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      -∫ x, Δ (φ : EuclideanSpace ℝ ι → ℝ) x • w x ∂mu := by
  rw [((W1p.hasWeakFDerivOn u).congr_ae hu).integral_laplacian_smul_eq_neg_integral_inner φ,
    neg_neg, energyFormH1_one_zero_zero_apply]
  simp_rw [real_inner_comm (W1p.gradient u _)]
  rw [← φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx]
  exact (EuclideanSpace.inner_eq_star_dotProduct _ _).symm

/-- *Distributional solutions of Poisson's equation are weak solutions.* Let $`u \in H^1(\Omega)`
agree almost everywhere on $`\Omega` with a function {lean}`w`, and let $`f \in L^2(\Omega)`. If
$`-\Delta w = f` in the sense of distributions on $`\Omega`, that is
$`\int \Delta \varphi \, w = -\int \varphi f` for every test function $`\varphi` on $`\Omega`, then
$`\int_{\Omega} \nabla v \cdot \nabla u = \int_{\Omega} f v` for every $`v \in H^1_0(\Omega)`. No
boundary condition is imposed on {lean}`u`. -/
theorem energyFormH1_one_zero_zero_eq_setIntegral_of_forall_integral_laplacian_smul_eq
    [DecidableEq ι] {u : W1p mu Omega 2} (hu : W1p.value u =ᵐ[mu.restrict Omega] w)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f 2 (mu.restrict Omega))
    (hw : ∀ φ : 𝓓(Omega, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ ι → ℝ) x • w x ∂mu =
      -∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • f x ∂mu)
    (v : W1p0 mu Omega 2) :
    energyFormH1 (fun _ => 1) 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  have hF := hf.coeFn_toLp
  refine ((forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    (memLp_energyIntegrand_const_zero_zero 1) (hf.toLp f) u).2
    (fun φ => ?_) v).trans (integral_congr_ae ?_)
  · rw [energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_neg_integral_laplacian_smul hu, hw, neg_neg,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [φ.zero_on_compl hx]]
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    rw [hx, smul_eq_mul, mul_comm]
  · filter_upwards [hF] with x hx
    rw [hx]

/-- *Weak and distributional solutions of Poisson's equation agree.* For $`u \in H^1(\Omega)` and
$`f \in L^2(\Omega)`, the weak equation $`\int_{\Omega} \nabla v \cdot \nabla u = \int_{\Omega} f v`
holds for every $`v \in H^1_0(\Omega)` exactly when $`-\Delta u = f` in the sense of distributions
on $`\Omega`, that is $`-\int_{\Omega} \Delta \varphi \, u = \int_{\Omega} f \varphi` for every test
function $`\varphi` on $`\Omega`. No boundary condition is imposed on {lean}`u`. -/
theorem forall_energyFormH1_one_zero_zero_eq_setIntegral_iff_forall_neg_setIntegral_laplacian_mul_eq
    [DecidableEq ι] (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2) :
    (∀ v : W1p0 mu Omega 2, energyFormH1 (fun _ => 1) 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ↔
      ∀ φ : 𝓓(Omega, ℝ), -∫ x in Omega, Δ (φ : EuclideanSpace ℝ ι → ℝ) x * W1p.value u x ∂mu =
        ∫ x in Omega, f x * φ x ∂mu := by
  rw [forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    (memLp_energyIntegrand_const_zero_zero 1)]
  refine forall_congr' fun φ => ?_
  -- The integral of `Δφ • u` over the whole space only sees `Ω`, which carries `Δφ`.
  rw [energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_neg_integral_laplacian_smul
    Filter.EventuallyEq.rfl φ, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h' =>
        hx (φ.tsupport_subset (tsupport_laplacian_subset _ h')), zero_smul]]
  simp_rw [smul_eq_mul]

/-- *Weak and distributional solutions of Poisson's equation agree on $`H^1_0(\Omega)`.* For
$`u \in H^1_0(\Omega)` and $`f \in L^2(\Omega)`, {lean}`u` is a weak solution of $`-\Delta u = f`
with Dirichlet boundary condition exactly when $`-\Delta u = f` in the sense of distributions on
$`\Omega`, that is $`-\int_{\Omega} \Delta \varphi \, u = \int_{\Omega} f \varphi` for every test
function $`\varphi` on $`\Omega`. -/
theorem isWeakSolutionDirichlet_one_zero_zero_iff_forall_neg_setIntegral_laplacian_mul_eq
    [DecidableEq ι] (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u ↔
      ∀ φ : 𝓓(Omega, ℝ), -∫ x in Omega, Δ (φ : EuclideanSpace ℝ ι → ℝ) x *
        W1p.value (u : W1p mu Omega 2) x ∂mu = ∫ x in Omega, f x * φ x ∂mu :=
  (isWeakSolutionDirichlet_iff f u).trans
    (forall_energyFormH1_one_zero_zero_eq_setIntegral_iff_forall_neg_setIntegral_laplacian_mul_eq
      f u)

end PDE

end TauCeti
