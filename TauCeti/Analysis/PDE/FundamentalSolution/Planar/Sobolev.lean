/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Sobolev
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import scripts.DocRoles

set_option doc.verso true

/-!
# The planar Newtonian potential of $`L^p` data lies in $`W^{2,p}_{\mathrm{loc}}`

Let {forward_lean}`G = TauCeti.planarNewtonianKernel`, $`G(z) = -(2\pi)^{-1} \log \|z\|`, be the
Newtonian kernel of the plane $`\mathbb{C}`, let $`1 < p < \infty` and let $`f \in L^p(\mathbb{C})`
have compact support. This file proves that the Newtonian potential $`G \star f` has second weak
derivatives in $`L^p` on every bounded open set $`U`: it is the value of an element $`w` of
$`W^{2,p}(U)`, and $`w` solves Poisson's equation $`-\Delta w = f` strongly, the trace of its weak
Hessian being $`-f` almost everywhere in $`U`
({forward}`TauCeti.exists_wkp_two_value_ae_eq_planarNewtonianKernel_convolution`). No continuity of
$`f` is assumed.

This is dimension two of the regularity half of the constant-coefficient Calderón–Zygmund theory of
the Laplacian. The power-law kernel {forward_lean}`TauCeti.newtonianKernel n` covers $`n = 1` and
$`n \ge 3`
({name (scope := "TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Sobolev")}`TauCeti.exists_wkp_two_value_ae_eq_newtonianKernel_convolution`);
in the plane the fundamental solution is logarithmic. Both are cases of
{name}`TauCeti.exists_wkp_two_value_ae_eq_convolution`: the logarithmic kernel and its derivative
are locally integrable ({name}`TauCeti.locallyIntegrable_planarNewtonianKernel`,
{name}`TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel`), integration by parts against it
holds across the pole
({name}`TauCeti.integral_planarNewtonianKernel_sub_mul_fderiv_eq_neg_fderiv_mul`), and
$`-\Delta G = \delta` ({name}`TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub`).

On a two-dimensional inner product space $`E` identified with $`\mathbb{C}` by a linear isometry
$`e`, such as $`\mathbb{R}^2`, the kernel $`G \circ e` has the same properties: its derivative is
locally integrable ({forward}`TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel_comp`) and
integration by parts against it holds across the pole
({forward}`TauCeti.integral_fderiv_mul_planarNewtonianKernel_comp_sub`), by the change of variables
$`e`. So for $`1 \le p` and $`f \in L^p(E)` with compact support the potential
$`(G \circ e) \star f` lies in $`W^{1,p}(U)` on every bounded open set $`U`, with weak gradient
$`D(G \circ e) \star f`
({forward}`TauCeti.exists_w1p_value_gradient_ae_eq_planarNewtonianKernel_comp_convolution`); this is
the regularity in which its trace on the boundary of a Lipschitz domain is defined.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 9.9.
* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter III,
  §1.3.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped Convolution

/-- *The planar Newtonian potential of $`L^p` data lies in $`W^{2,p}_{\mathrm{loc}}`.* Let
$`1 < p < \infty` and let $`f \in L^p(\mathbb{C})` have compact support. On every bounded open set
$`U \subseteq \mathbb{C}`, the Newtonian potential $`G \star f` of the logarithmic kernel
$`G(z) = -(2\pi)^{-1} \log \|z\|` is the value of an element $`w` of $`W^{2,p}(U)`, and $`w` solves
Poisson's equation $`-\Delta w = f` strongly: the trace of its weak Hessian is $`-f` almost
everywhere in {lean}`U`. -/
theorem exists_wkp_two_value_ae_eq_planarNewtonianKernel_convolution {p : ENNReal}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {f : ℂ → ℝ} (hf : MemLp f p)
    (hfc : HasCompactSupport f) {U : Opens ℂ} (hU : Bornology.IsBounded (U : Set ℂ)) :
    ∃ w : Wkp volume U p 2,
      (Wkp.value 2 w : ℂ → ℝ) =ᵐ[volume.restrict U] planarNewtonianKernel ⋆ f ∧
      (fun x ↦ LinearMap.trace ℝ ℂ (Wkp.iteratedGradient 1 w x)) =ᵐ[volume.restrict U] -f :=
  exists_wkp_two_value_ae_eq_convolution locallyIntegrable_planarNewtonianKernel
    locallyIntegrable_fderiv_planarNewtonianKernel
    (fun _ hg hgc v t ↦ by
      simpa only [mul_comm] using
        integral_planarNewtonianKernel_sub_mul_fderiv_eq_neg_fderiv_mul (hg.of_le (by simp)) hgc
          v t)
    (fun _ hφ hφc t ↦ integral_laplacian_mul_planarNewtonianKernel_sub (hφ.of_le (by simp)) hφc t)
    hp hp_top hf hfc hU

/-! ### In the coordinates of a linear isometry -/

section LinearIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗᵢ[ℝ] ℂ)

/-- The derivative of the planar Newtonian kernel in the coordinates of a linear isometry
$`e : E \simeq \mathbb{C}` is locally integrable. -/
theorem locallyIntegrable_fderiv_planarNewtonianKernel_comp :
    LocallyIntegrable (fderiv ℝ (planarNewtonianKernel ∘ e)) := by
  have h := locallyIntegrable_fderiv_planarNewtonianKernel
  rw [← e.measurePreserving.map_eq] at h
  refine ((locallyIntegrable_map_homeomorph e.toHomeomorph).1 h).mono
    (measurable_fderiv ℝ _).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [LinearIsometryEquiv.comp_right_fderiv_apply, ← e.norm_map v]
  exact (fderiv ℝ planarNewtonianKernel (e x)).le_opNorm (e v)

/-- *Integration by parts against the planar Newtonian kernel in isometric coordinates.* For a
linear isometry $`e : E \simeq \mathbb{C}` and a $`C^1` function {lean}`g` with compact support on
{lean}`E`,
$`\int \partial_v g(x) \, (G \circ e)(x - t) \, dx = -\int g(x) \, \partial_v (G \circ e)(x - t) \, dx`,
although $`G \circ e` is singular at the origin. -/
theorem integral_fderiv_mul_planarNewtonianKernel_comp_sub {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v t : E) :
    ∫ x, fderiv ℝ g x v * (planarNewtonianKernel ∘ e) (x - t) =
      -∫ x, g x * fderiv ℝ (planarNewtonianKernel ∘ e) (x - t) v := by
  have h := integral_planarNewtonianKernel_sub_mul_fderiv_eq_neg_fderiv_mul
    (hg.comp e.symm.contDiff) (hc.comp_homeomorph e.symm.toHomeomorph) (e v) (e t)
  rw [← integral_comp e, ← integral_comp e] at h
  have hd (x : E) : fderiv ℝ (g ∘ e.symm) (e x) (e v) = fderiv ℝ g x v := by
    rw [LinearIsometryEquiv.comp_right_fderiv_apply, e.symm_apply_apply, e.symm_apply_apply]
  simp only [hd, Function.comp_apply, e.symm_apply_apply, ← map_sub] at h
  simp only [Function.comp_apply, LinearIsometryEquiv.comp_right_fderiv_apply]
  simpa only [mul_comm] using h

/-- *The planar Newtonian potential of $`L^p` data in isometric coordinates lies in
$`W^{1,p}_{\mathrm{loc}}`.* Let $`e : E \simeq \mathbb{C}` be a linear isometry, let $`1 \le p` and
let $`f \in L^p(E)` have compact support. On every bounded open set $`U \subseteq E`, the Newtonian
potential $`(G \circ e) \star f` is the value of an element $`u` of $`W^{1,p}(U)` whose weak
gradient is the potential $`D(G \circ e) \star f` of the derivative of the kernel. -/
theorem exists_w1p_value_gradient_ae_eq_planarNewtonianKernel_comp_convolution {p : ENNReal}
    [Fact (1 ≤ p)] {f : E → ℝ} (hf : MemLp f p) (hfc : HasCompactSupport f) {U : Opens E}
    (hU : Bornology.IsBounded (U : Set E)) :
    ∃ u : W1p volume U p, W1p.value u =ᵐ[volume.restrict U] (planarNewtonianKernel ∘ e) ⋆ f ∧
      W1p.gradient u =ᵐ[volume.restrict U] fun x ↦ (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ (planarNewtonianKernel ∘ e) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] f)
          x) :=
  exists_w1p_value_gradient_ae_eq_convolution (locallyIntegrable_planarNewtonianKernel_comp e)
    (locallyIntegrable_fderiv_planarNewtonianKernel_comp e)
    (fun _ hg hgc v t ↦
      integral_fderiv_mul_planarNewtonianKernel_comp_sub e (hg.of_le (by simp)) hgc v t)
    hf hfc hU

end LinearIsometryEquiv

end TauCeti
