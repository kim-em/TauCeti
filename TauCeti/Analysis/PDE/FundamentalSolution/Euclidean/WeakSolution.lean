/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.Convolution.CompactSupport
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Sobolev
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Convolution.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import scripts.DocRoles

set_option doc.verso true

/-!
# The Newtonian potential of square-integrable data

Let $`n = 1` or $`n \ge 3`, let $`G_n` (that is, {name}`TauCeti.newtonianKernel` $`n`) be the
Newtonian kernel of $`\mathbb{R}^n`, and let $`f` be integrable with compact support. The Newtonian
potential $`G_n \star f`, $`(G_n \star f)(x) = \int G_n(x - y) f(y)\, dy`, of a $`C^2` function $`f`
is a classical solution of Poisson's equation $`-\Delta u = f`
({name (scope := "TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential")}`TauCeti.laplacian_newtonianKernel_convolution`).
This file shows that for rough data it is a weak solution:

* $`G_n \star f` is weakly differentiable on every open set, with weak derivative
  $`\nabla G_n \star f`, the convolution of $`f` with the locally integrable derivative of the
  kernel ({forward}`TauCeti.hasWeakFDerivOn_newtonianKernel_convolution`);
* $`-\Delta(G_n \star f) = f` in the sense of distributions:
  $`\int \Delta\varphi \, (G_n \star f) = -\int \varphi f` for every $`C^2` function $`\varphi` with
  compact support ({forward}`TauCeti.integral_laplacian_mul_newtonianKernel_convolution`);
* if $`f \in L^2`, then on every bounded open set $`\Omega` the potential lies in $`H^1(\Omega)` and
  satisfies $`\int_{\Omega} \nabla v \cdot \nabla(G_n \star f) = \int_{\Omega} f v` for every
  $`v \in H^1_0(\Omega)`
  ({forward}`TauCeti.PDE.exists_value_ae_eq_newtonianKernel_convolution_and_energyFormH1_eq`).

The last statement gives the *Green representation of the weak Dirichlet solution for $`L^2` data*.
Let $`u \in H^1_0(\Omega)` be the weak solution of $`-\Delta u = f` in $`\Omega`, $`u = 0` on
$`\partial\Omega`, given by the Lax--Milgram theorem. The difference $`G_n \star f - u` lies in
$`H^1(\Omega)` and solves $`\Delta h = 0` weakly, so by Weyl's lemma it agrees almost everywhere
with a harmonic function $`h`, and

$`u = G_n \star f - h` almost everywhere on $`\Omega`

({forward}`TauCeti.PDE.IsWeakSolutionDirichlet.exists_harmonicOnNhd_value_ae_eq_of_memLp`). Since
$`u \in H^1_0(\Omega)`, the harmonic correction $`h` has the boundary values of the Newtonian
potential, as the theorem also states: $`h - G_n \star f \in H^1_0(\Omega)`, which is the trace
condition $`h = G_n \star f` on $`\partial\Omega` when $`\Omega` is a bounded Lipschitz domain
({name (scope := "TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier")}`TauCeti.W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero`).
So $`h` is the harmonic replacement of $`G_n \star f`, which is unique
({name}`TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq`). For $`C^2` data
with compact support and $`\Omega` a ball the same representation holds with $`h` continuous up to
the sphere and equal to $`G_n \star f` there
({name (scope := "TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DirichletBall")}`TauCeti.PDE.IsWeakSolutionDirichlet.exists_harmonicOnNhd_value_ae_eq`);
here neither smoothness of the data nor regularity of $`\partial\Omega` is used.

## The argument

The kernel is locally integrable with locally integrable derivative
({name}`TauCeti.locallyIntegrable_newtonianKernel`,
{name}`TauCeti.locallyIntegrable_fderiv_newtonianKernel`), and integration by parts against it holds
across the pole ({name}`TauCeti.integral_fderiv_mul_newtonianKernel_sub`). Pairing the potential
with a test function $`\psi` and exchanging the integrals
({name (scope := "TauCeti.Analysis.Convolution.Basic")}`MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_left_comp_sub`),

$`\int \psi \, (G_n \star f) = \int f(y) \left(\int \psi(x) G_n(x - y)\, dx\right) dy`,

moves every derivative from the potential onto the kernel with pole $`y`. With
$`\psi = \partial_v \varphi` this gives the weak derivative
({name}`TauCeti.hasWeakFDerivOn_convolution_of_forall_integral_fderiv_mul_sub`), and with
$`\psi = \Delta\varphi` the distributional identity $`-\Delta G_n = \delta`
({name}`TauCeti.integral_laplacian_mul_newtonianKernel_sub`) gives Poisson's equation. Square
integrability on bounded sets is Young's inequality applied to the kernel cut off to a ball
({name}`HasCompactSupport.memLp_convolution_right_of_isBounded`). Poisson's equation against the
test functions on $`\Omega` then gives the weak formulation against $`H^1_0(\Omega)`
({name}`TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_of_forall_integral_laplacian_smul_eq`).

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 2.2.1 (the Newtonian potential)
  and Section 6.2 (weak solutions).
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Lemma 4.1 (the gradient of the Newtonian potential is the potential of the kernel's gradient).
* E. H. Lieb and M. Loss, _Analysis_, 2nd ed., Theorem 6.21 (the Newtonian potential of locally
  integrable data solves Poisson's equation in the sense of distributions).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace ContinuousLinearMap
open scoped Convolution Distributions Gradient InnerProductSpace

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- *The Newtonian potential is weakly differentiable.* In every dimension, for {lean}`f` integrable
with compact support, the derivative of the Newtonian potential $`G_n \star f` on every open set is,
weakly, the convolution $`\nabla G_n \star f`, $`x \mapsto \int f(x - y) \cdot DG_n(y)\, dy`, of
{lean}`f` with the locally integrable derivative of the kernel. -/
theorem hasWeakFDerivOn_newtonianKernel_convolution (hf : Integrable f)
    (hfc : HasCompactSupport f) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    HasWeakFDerivOn volume Ω (newtonianKernel n ⋆ f)
      (fderiv ℝ (newtonianKernel n) ⋆[(lsmul ℝ ℝ).flip] f) :=
  hasWeakFDerivOn_convolution_of_forall_integral_fderiv_mul_sub
    (locallyIntegrable_newtonianKernel n) (locallyIntegrable_fderiv_newtonianKernel n)
    (fun _ hg hgc v t ↦ integral_fderiv_mul_newtonianKernel_sub (hg.of_le (by simp)) hgc v t)
    hf hfc Ω

/-- *The Newtonian potential solves Poisson's equation in the sense of distributions.* For $`n = 1`
or $`n \ge 3` and {lean}`f` integrable with compact support, $`-\Delta(G_n \star f) = f` weakly: for
every $`C^2` function {lean}`φ` with compact support,
$`\int \Delta\varphi \, (G_n \star f) = -\int \varphi f`. -/
theorem integral_laplacian_mul_newtonianKernel_convolution (hn : n ≠ 2) (hn0 : n ≠ 0)
    (hf : Integrable f) (hfc : HasCompactSupport f) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, Δ φ x * (newtonianKernel n ⋆ f) x = -∫ x, φ x * f x :=
  integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub
    (locallyIntegrable_newtonianKernel n) hφ hφc
    (integral_laplacian_mul_newtonianKernel_sub hn hn0 hφ hφc) hf hfc

namespace PDE

/-- *The Newtonian potential of $`L^2` data is a weak solution of Poisson's equation in $`H^1`.* Let
$`n = 1` or $`n \ge 3`, let $`\Omega \subseteq \mathbb{R}^n` be a bounded open set and let
$`f \in L^2(\mathbb{R}^n)` have compact support. Then the Newtonian potential $`G_n \star f` is
represented on $`\Omega` by an element $`w` of $`H^1(\Omega)`, whose weak gradient is the
convolution $`\nabla G_n \star f`, and $`w` solves $`-\Delta w = f` weakly in $`\Omega`:
$`\int_{\Omega} \nabla v \cdot \nabla w = \int_{\Omega} f v` for every $`v \in H^1_0(\Omega)`. No
boundary condition is imposed on $`w`. -/
theorem exists_value_ae_eq_newtonianKernel_convolution_and_energyFormH1_eq (hn : n ≠ 2)
    (hn0 : n ≠ 0) {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hf : MemLp f 2) (hfc : HasCompactSupport f) :
    ∃ w : W1p volume Omega 2,
      W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
        newtonianKernel n ⋆ f ∧
      W1p.gradient w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x ↦ (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          ((fderiv ℝ (newtonianKernel n) ⋆[(lsmul ℝ ℝ).flip] f) x)) ∧
      ∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ => 1) 0 0 w (v : W1p volume Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x := by
  -- `f` is integrable, being square integrable on the compact set carrying it.
  have hfi : Integrable f := hf.integrable_of_ae_notMem_eq_zero one_le_two
    hfc.isCompact.measure_lt_top.ne (ae_of_all _ fun _ ↦ image_eq_zero_of_notMem_tsupport)
  obtain ⟨w, hwv, hwg⟩ := exists_w1p_value_gradient_ae_eq_newtonianKernel_convolution hf hfc hOmega
  refine ⟨w, hwv, hwg,
    energyFormH1_one_zero_zero_eq_setIntegral_of_forall_integral_laplacian_smul_eq hwv
      (hf.restrict _) fun φ ↦ ?_⟩
  simpa only [smul_eq_mul] using integral_laplacian_mul_newtonianKernel_convolution hn hn0 hfi hfc
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport

/-- *The Green representation of the weak Dirichlet solution for $`L^2` data.* Let $`n = 1` or
$`n \ge 3`, let $`\Omega \subseteq \mathbb{R}^n` be a bounded open set, let
$`f \in L^2(\mathbb{R}^n)` have compact support and let $`g \in L^2(\Omega)` agree with {lean}`f` on
$`\Omega`. If $`u \in H^1_0(\Omega)` is the weak solution of $`-\Delta u = g` in $`\Omega`, $`u = 0`
on $`\partial\Omega`, then {lean}`u` is the Newtonian potential corrected by a harmonic function:
there is $`h`, harmonic on $`\Omega`, with $`u = G_n \star f - h` almost everywhere on $`\Omega`,
and $`h` has the boundary values of $`G_n \star f` in the Sobolev sense: both lie in $`H^1(\Omega)`,
represented by some $`w` and $`H`, with $`w - H \in H^1_0(\Omega)`. -/
theorem IsWeakSolutionDirichlet.exists_harmonicOnNhd_value_ae_eq_of_memLp (hn : n ≠ 2)
    (hn0 : n ≠ 0) {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hf : MemLp f 2) (hfc : HasCompactSupport f)
    {g : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))}
    (hg : g =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] f)
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ => 1) 0 0 g u) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ, HarmonicOnNhd h Omega ∧
      (∃ w H : W1p volume Omega 2,
        W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
          newtonianKernel n ⋆ f ∧
        W1p.value H =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] h ∧
        w - H ∈ w1p0Submodule volume Omega 2) ∧
      W1p.value (u : W1p volume Omega 2)
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
          newtonianKernel n ⋆ f - h := by
  obtain ⟨w, hwv, -, hw⟩ :=
    exists_value_ae_eq_newtonianKernel_convolution_and_energyFormH1_eq hn hn0 hOmega hf hfc
  -- The difference `w - u` of the potential and the solution is weakly harmonic.
  have hH : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ => 1) 0 0 (w - (u : W1p volume Omega 2)) (v : W1p volume Omega 2) = 0 :=
        fun v ↦ by
    rw [energyFormH1_sub_left (memLp_energyIntegrand_const_zero_zero 1), hw v,
      (isWeakSolutionDirichlet_iff g u).1 hu v, sub_eq_zero]
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  obtain ⟨h, hh, hHh⟩ := exists_harmonicOnNhd_ae_eq_of_forall_energyFormH1_eq_zero fun φ ↦
    hH ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  refine ⟨h, hh, ⟨w, w - u, hwv, hHh, by rw [sub_sub_cancel]; exact u.property⟩, ?_⟩
  filter_upwards [W1p.value_sub_ae w (u : W1p volume Omega 2), hwv, hHh] with x h₁ h₂ h₃
  rw [Pi.sub_apply, ← h₂, ← h₃, h₁, Pi.sub_apply, sub_sub_cancel]

end PDE

end TauCeti
