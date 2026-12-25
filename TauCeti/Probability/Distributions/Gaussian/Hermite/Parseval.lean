/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Parseval and expansions for the Gaussian Hermite basis

{name}`TauCeti.gaussianHermiteHilbertBasis` exhibits the normalized probabilists' Hermite
polynomials $`H_n / \sqrt{n!}` as a Hilbert basis of $`L^2(N(0, 1); \mathbb{K})`. This file supplies
the coefficient, Parseval, and reconstruction API for that basis. In particular, its coordinate
theorem writes the abstract {name}`HilbertBasis.repr` coordinate as the Gaussian integral against
$`H_n / \sqrt{n!}`.

## Main statements

* {forward}`TauCeti.gaussianHermiteHilbertBasis_repr_apply` identifies each coordinate with its
  integral.
* {forward}`TauCeti.tsum_norm_sq_integral_hermite_mul_gaussianReal` is Parseval's identity for those
  coefficients.
* {forward}`TauCeti.summable_norm_sq_integral_hermite_mul_gaussianReal` gives square-summability of
  the coefficients.
* {forward}`TauCeti.hasSum_gaussianHermite_expansion` reconstructs every $`L^2` vector from its
  Gaussian Hermite series.

The coefficient itself has no name of its own: it is spelled out as the integral against
$`H_n / \sqrt{n!}`, so the two Parseval-side lemmas are named after that integral, as
{name (scope := "TauCeti.Probability.Distributions.Gaussian.Hermite.MemLp")}`TauCeti.memLp_hermite_gaussianReal`
names the same normalized integrand.

All statements hold for an arbitrary {name}`RCLike` scalar field, simultaneously covering real and
complex-valued $`L^2` functions.
-/

public section

namespace TauCeti

open MeasureTheory Polynomial ProbabilityTheory

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The {lean}`n`-th Gaussian Hermite coordinate is the integral of {lean}`f` against the normalized
probabilists' Hermite polynomial $`H_n / \sqrt{n!}`. -/
@[simp]
theorem gaussianHermiteHilbertBasis_repr_apply
    (f : Lp 𝕜 2 (gaussianReal 0 1)) (n : ℕ) :
    (gaussianHermiteHilbertBasis 𝕜).repr f n =
      ∫ x : ℝ, (algebraMap ℝ 𝕜)
        (aeval x (hermite n) / Real.sqrt (n.factorial : ℝ)) * f x ∂(gaussianReal 0 1) := by
  rw [(gaussianHermiteHilbertBasis 𝕜).repr_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gaussianHermiteHilbertBasis 𝕜 n] with x hx
  rw [hx]
  simp [RCLike.inner_apply, RCLike.conj_ofReal, mul_comm]

/-- *Parseval's identity for the Gaussian Hermite basis.* The squared norms of the Gaussian
Hermite coefficients of {lean}`f` sum to $`\|f\|^2`. -/
theorem tsum_norm_sq_integral_hermite_mul_gaussianReal (f : Lp 𝕜 2 (gaussianReal 0 1)) :
    ∑' n : ℕ, ‖∫ x : ℝ, (algebraMap ℝ 𝕜)
      (aeval x (hermite n) / Real.sqrt (n.factorial : ℝ)) * f x ∂(gaussianReal 0 1)‖ ^ 2 =
        ‖f‖ ^ 2 := by
  simpa only [← HilbertBasis.repr_apply_apply, gaussianHermiteHilbertBasis_repr_apply] using
    (gaussianHermiteHilbertBasis 𝕜).tsum_norm_inner_sq f

/-- The squared norms of the Gaussian Hermite coefficients of an $`L^2` function are summable. -/
theorem summable_norm_sq_integral_hermite_mul_gaussianReal (f : Lp 𝕜 2 (gaussianReal 0 1)) :
    Summable fun n : ℕ => ‖∫ x : ℝ, (algebraMap ℝ 𝕜)
      (aeval x (hermite n) / Real.sqrt (n.factorial : ℝ)) * f x ∂(gaussianReal 0 1)‖ ^ 2 := by
  simpa only [← HilbertBasis.repr_apply_apply, gaussianHermiteHilbertBasis_repr_apply] using
    (gaussianHermiteHilbertBasis 𝕜).summable_norm_inner_sq f

/-- *The Gaussian Hermite expansion.* Every $`f \in L^2(N(0, 1); \mathbb{K})` is the sum of its
normalized Hermite-polynomial series. -/
theorem hasSum_gaussianHermite_expansion (f : Lp 𝕜 2 (gaussianReal 0 1)) :
    HasSum (fun n : ℕ =>
      (∫ x : ℝ, (algebraMap ℝ 𝕜)
        (aeval x (hermite n) / Real.sqrt (n.factorial : ℝ)) * f x ∂(gaussianReal 0 1)) •
          gaussianHermiteHilbertBasis 𝕜 n) f := by
  simpa only [gaussianHermiteHilbertBasis_repr_apply] using
    (gaussianHermiteHilbertBasis 𝕜).hasSum_repr f

end TauCeti
