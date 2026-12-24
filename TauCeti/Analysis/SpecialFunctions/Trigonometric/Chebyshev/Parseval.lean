/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.HilbertBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Parseval and expansions for the Chebyshev $`T` basis

{name}`TauCeti.chebyshevTHilbertBasis` exhibits the normalized Chebyshev polynomials
$`T_n / \sqrt{c}_n`, where $`c_0 = \pi` and $`c_n = \pi / 2` for $`n \ne 0`, as a Hilbert basis of
$`L^2` with respect to {name}`Polynomial.Chebyshev.measureT`. This file supplies the coefficient,
Parseval, and reconstruction API for that basis. Its coordinate theorem identifies the abstract
{name}`HilbertBasis.repr` coordinate with the Chebyshev-weighted integral against the normalized
polynomial.

The API and proof structure are adapted from
{module -checked}`TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval`.

## Main statements

* {forward}`TauCeti.chebyshevTHilbertBasis_repr_apply` identifies each coordinate with its weighted
  integral.
* {forward}`TauCeti.tsum_norm_sq_integral_normalizedChebyshevT_mul_measureT` is the norm-square
  Parseval identity for the explicit integral coefficients.
* {forward}`TauCeti.summable_norm_sq_integral_normalizedChebyshevT_mul_measureT` gives their
  square-summability.
* {forward}`TauCeti.hasSum_chebyshevT_expansion` reconstructs every $`L^2` vector from its Chebyshev
  series.

All statements hold over an arbitrary {name}`RCLike` scalar field, simultaneously covering real- and
complex-valued functions.
-/

public section

namespace TauCeti

open MeasureTheory Polynomial.Chebyshev

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The {lean}`n`-th Chebyshev coordinate is the integral of {lean}`f` against the normalized
polynomial $`T_n / \sqrt{c}_n` with respect to the Chebyshev measure. -/
@[simp]
theorem chebyshevTHilbertBasis_repr_apply (f : Lp 𝕜 2 measureT) (n : ℕ) :
    (chebyshevTHilbertBasis 𝕜).repr f n =
      ∫ x : ℝ, (algebraMap ℝ 𝕜) (normalizedChebyshevT n x) * f x ∂measureT := by
  rw [(chebyshevTHilbertBasis 𝕜).repr_apply_apply, coe_chebyshevTHilbertBasis,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_normalizedChebyshevTLp (𝕜 := 𝕜) n] with x hx
  rw [hx]
  simp only [RCLike.inner_apply, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, mul_comm]

/-- *Parseval's identity for the Chebyshev basis.* The squared norms of the explicit
Chebyshev integral coefficients of {lean}`f` sum to $`\|f\|^2`. -/
theorem tsum_norm_sq_integral_normalizedChebyshevT_mul_measureT (f : Lp 𝕜 2 measureT) :
    ∑' n : ℕ, ‖∫ x : ℝ, (algebraMap ℝ 𝕜) (normalizedChebyshevT n x) * f x ∂measureT‖ ^ 2 =
      ‖f‖ ^ 2 := by
  simpa only [← HilbertBasis.repr_apply_apply, chebyshevTHilbertBasis_repr_apply] using
    (chebyshevTHilbertBasis 𝕜).tsum_norm_inner_sq f

/-- The squared norms of the Chebyshev integral coefficients of an $`L^2` function are summable. -/
theorem summable_norm_sq_integral_normalizedChebyshevT_mul_measureT (f : Lp 𝕜 2 measureT) :
    Summable fun n : ℕ =>
      ‖∫ x : ℝ, (algebraMap ℝ 𝕜) (normalizedChebyshevT n x) * f x ∂measureT‖ ^ 2 := by
  simpa only [← HilbertBasis.repr_apply_apply, chebyshevTHilbertBasis_repr_apply] using
    (chebyshevTHilbertBasis 𝕜).summable_norm_inner_sq f

/-- *The Chebyshev expansion.* Every $`f \in L^2(\operatorname{measureT})` is the sum of its
normalized Chebyshev-polynomial series. -/
theorem hasSum_chebyshevT_expansion (f : Lp 𝕜 2 measureT) :
    HasSum (fun n : ℕ =>
      (∫ x : ℝ, (algebraMap ℝ 𝕜) (normalizedChebyshevT n x) * f x ∂measureT) •
        normalizedChebyshevTLp 𝕜 n) f := by
  simpa only [chebyshevTHilbertBasis_repr_apply, coe_chebyshevTHilbertBasis,
    Function.comp_apply] using (chebyshevTHilbertBasis 𝕜).hasSum_repr f

end TauCeti
