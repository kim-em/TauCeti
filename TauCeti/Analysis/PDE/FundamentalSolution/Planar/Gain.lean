/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Convolution.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The planar Newtonian potential of a continuous source gains one derivative

For a real function $`g` on $`\mathbb{C}` with compact support, the Newtonian potential
$`u = G \star g` with the logarithmic kernel {forward_lean}`G = TauCeti.planarNewtonianKernel` is
$`C^k` when $`g` is $`C^k` ({name}`TauCeti.contDiff_planarNewtonianKernel_convolution`). This file
shows that it is one derivative smoother, already for continuous $`g`, and that it solves Poisson's
equation $`-\Delta u = g` in the sense of distributions without any differentiability of $`g`.

* The weak derivative of $`u` is the convolution of $`g` with the locally integrable derivative of
  the kernel, $`\partial_v u = (\partial_v G) \star g`
  ({forward}`TauCeti.hasWeakFDerivOn_planarNewtonianKernel_convolution`). For $`g` of class $`C^k`
  this convolution is again $`C^k`, so $`u` is $`C^{k+1}`
  ({forward}`TauCeti.contDiff_succ_planarNewtonianKernel_convolution`). For $`k = 0` this is the
  classical fact that the Newtonian potential of a continuous function is $`C^1`.
* For a $`C^2` test function $`\varphi` with compact support,
  $`\int \Delta\varphi \cdot u = -\int \varphi g`
  ({forward}`TauCeti.integral_laplacian_mul_planarNewtonianKernel_convolution`).

Both statements come from Fubini's theorem, which moves the pairing with a test function onto the
kernel, where the distributional identities $`-\Delta G = \delta`
({name}`TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub`) and the integration by parts
formula {name}`TauCeti.integral_planarNewtonianKernel_sub_mul_fderiv_eq_neg_fderiv_mul` apply. The
gain of one derivative is what drives the interior regularity bootstrap for semilinear Poisson
equations in the plane.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Lemma 4.1.
* L. C. Evans, _Partial Differential Equations_, Section 2.2.1.
-/

public section

namespace TauCeti

open ContinuousLinearMap InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped Convolution ContDiff

variable {g : ℂ → ℝ}

/-- *The Newtonian potential solves Poisson's equation weakly.* For {lean}`g` integrable with
compact support on $`\mathbb{C}` and every $`C^2` function {lean}`φ` with compact support,
$`\int \Delta\varphi \cdot (G \star g) = -\int \varphi g`; that is, $`-\Delta (G \star g) = g` in
the sense of distributions. -/
theorem integral_laplacian_mul_planarNewtonianKernel_convolution (hg : Integrable g)
    (hgc : HasCompactSupport g) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, Δ φ x * (planarNewtonianKernel ⋆ g) x = -∫ x, φ x * g x :=
  integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub
    locallyIntegrable_planarNewtonianKernel hφ hφc
    (integral_laplacian_mul_planarNewtonianKernel_sub hφ hφc) hg hgc

/-- *The weak derivative of the Newtonian potential of a continuous source.* For {lean}`g`
continuous with compact support on $`\mathbb{C}`, the potential $`G \star g` has weak derivative
$`(\partial G) \star g`, the convolution of {lean}`g` with the locally integrable derivative of the
kernel, on every open set. -/
theorem hasWeakFDerivOn_planarNewtonianKernel_convolution (hg : Continuous g)
    (hgc : HasCompactSupport g) (Ω : Opens ℂ) :
    HasWeakFDerivOn volume Ω (planarNewtonianKernel ⋆ g)
      (fderiv ℝ planarNewtonianKernel ⋆[(lsmul ℝ ℝ).flip] g) :=
  hasWeakFDerivOn_convolution_of_forall_integral_fderiv_mul_sub
    locallyIntegrable_planarNewtonianKernel locallyIntegrable_fderiv_planarNewtonianKernel
    (fun φ hφ hφc v t ↦ by
      simpa only [mul_comm] using
        integral_planarNewtonianKernel_sub_mul_fderiv_eq_neg_fderiv_mul
          (hφ.of_le (by simp)) hφc v t)
    (hg.integrable_of_hasCompactSupport hgc) hgc Ω

/-- *The Newtonian potential gains one derivative.* For {lean}`g` of class $`C^k` with compact
support on $`\mathbb{C}`, the potential $`G \star g` is of class $`C^{k+1}`. For $`k = 0`: the
Newtonian potential of a continuous function with compact support is $`C^1`. -/
theorem contDiff_succ_planarNewtonianKernel_convolution {k : ℕ∞} (hg : ContDiff ℝ k g)
    (hgc : HasCompactSupport g) :
    ContDiff ℝ ((k : ℕ∞ω) + 1) (planarNewtonianKernel ⋆ g) := by
  have hc : Continuous g := hg.continuous
  have h := (hasWeakFDerivOn_planarNewtonianKernel_convolution hc hgc ⊤).contDiffOn_succ
    (hgc.continuous_convolution_right _ locallyIntegrable_planarNewtonianKernel hc).continuousOn
    (hgc.contDiff_convolution_right _ locallyIntegrable_fderiv_planarNewtonianKernel hg).contDiffOn
  rwa [Opens.coe_top, contDiffOn_univ] at h

end TauCeti
