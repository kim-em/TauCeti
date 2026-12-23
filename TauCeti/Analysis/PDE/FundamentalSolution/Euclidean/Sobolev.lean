/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Sobolev
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import scripts.DocRoles

set_option doc.verso true

/-!
# The Newtonian potential of $`L^p` data lies in $`W^{2,p}_{\mathrm{loc}}`

Let $`n = 1` or $`n \ge 3`, let $`G_n`, given by {name}`TauCeti.newtonianKernel` at $`n`, be the
Newtonian kernel of $`\mathbb{R}^n`, let $`1 < p < \infty` and let $`f \in L^p(\mathbb{R}^n)` have
compact support. This file proves that the Newtonian potential $`G_n \star f` has second weak
derivatives in $`L^p` on every bounded open set $`U`: it is the value of an element $`w` of
$`W^{2,p}(U)`, and $`w` solves Poisson's equation $`-\Delta w = f` strongly, the trace of its weak
Hessian being $`-f` almost everywhere in $`U`
({forward}`TauCeti.exists_wkp_two_value_ae_eq_newtonianKernel_convolution`). This is the regularity
half of the constant-coefficient Calderón–Zygmund theory of the Laplacian. The first derivatives
need no singular integrals: for every $`1 \le p`, including $`p = 1`, $`G_n \star f` lies in
$`W^{1,p}(U)` with weak gradient $`DG_n \star f`
({forward}`TauCeti.exists_w1p_value_gradient_ae_eq_newtonianKernel_convolution`).

This is the case $`K = G_n` of {name}`TauCeti.exists_wkp_two_value_ae_eq_convolution`, which applies
to every locally integrable fundamental solution of $`-\Delta` with a locally integrable weak
derivative. The kernel $`G_n` and its derivative are locally integrable
({name}`TauCeti.locallyIntegrable_newtonianKernel`,
{name}`TauCeti.locallyIntegrable_fderiv_newtonianKernel`), integration by parts against it holds
across the pole ({name}`TauCeti.integral_fderiv_mul_newtonianKernel_sub`), and
$`-\Delta G_n = \delta` ({name}`TauCeti.integral_laplacian_mul_newtonianKernel_sub`). The planar
counterpart, with the logarithmic kernel on $`\mathbb{C}`, is
{name (scope := "TauCeti.Analysis.PDE.FundamentalSolution.Planar.Sobolev")}`TauCeti.exists_wkp_two_value_ae_eq_planarNewtonianKernel_convolution`.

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

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- *The Newtonian potential of $`L^p` data lies in $`W^{1,p}_{\mathrm{loc}}`.* Let $`1 \le p` and
let $`f \in L^p(\mathbb{R}^n)` have compact support. On every bounded open set {lean}`U`, the
Newtonian potential $`G_n \star f` is the value of an element $`u` of $`W^{1,p}(U)` whose weak
gradient is the potential $`DG_n \star f` of the derivative of the kernel. Unlike the $`W^{2,p}`
regularity {forward}`TauCeti.exists_wkp_two_value_ae_eq_newtonianKernel_convolution`, this holds
also at $`p = 1`. -/
theorem exists_w1p_value_gradient_ae_eq_newtonianKernel_convolution {p : ENNReal} [Fact (1 ≤ p)]
    (hf : MemLp f p) (hfc : HasCompactSupport f) {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hU : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ u : W1p volume U p, W1p.value u =ᵐ[volume.restrict U] newtonianKernel n ⋆ f ∧
      W1p.gradient u =ᵐ[volume.restrict U] fun x ↦ (InnerProductSpace.toDual ℝ _).symm
        ((fderiv ℝ (newtonianKernel n) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] f) x) :=
  exists_w1p_value_gradient_ae_eq_convolution (locallyIntegrable_newtonianKernel n)
    (locallyIntegrable_fderiv_newtonianKernel n)
    (fun _ hg hgc v t ↦ integral_fderiv_mul_newtonianKernel_sub (hg.of_le (by simp)) hgc v t)
    hf hfc hU

/-- *The Newtonian potential of $`L^p` data lies in $`W^{2,p}_{\mathrm{loc}}`.* Let $`n = 1` or
$`n \ge 3`, let $`1 < p < \infty`, and let $`f \in L^p(\mathbb{R}^n)` have compact support. On every
bounded open set {lean}`U`, the Newtonian potential $`G_n \star f` is the value of an element $`w`
of $`W^{2,p}(U)`, and $`w` solves Poisson's equation $`-\Delta w = f` strongly: the trace of its
weak Hessian is $`-f` almost everywhere in {lean}`U`. -/
theorem exists_wkp_two_value_ae_eq_newtonianKernel_convolution (hn : n ≠ 2) (hn0 : n ≠ 0)
    {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (hf : MemLp f p)
    (hfc : HasCompactSupport f) {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hU : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ w : Wkp volume U p 2,
      (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
        newtonianKernel n ⋆ f ∧
      (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Wkp.iteratedGradient 1 w x))
        =ᵐ[volume.restrict U] -f :=
  exists_wkp_two_value_ae_eq_convolution (locallyIntegrable_newtonianKernel n)
    (locallyIntegrable_fderiv_newtonianKernel n)
    (fun _ hg hgc v t ↦ integral_fderiv_mul_newtonianKernel_sub (hg.of_le (by simp)) hgc v t)
    (fun _ hφ hφc t ↦ integral_laplacian_mul_newtonianKernel_sub hn hn0 (hφ.of_le (by simp)) hφc t)
    hp hp_top hf hfc hU

end TauCeti
