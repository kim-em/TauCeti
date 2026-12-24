/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial moments for the Chebyshev $`T` measure

This file records bare-polynomial moment, $`L^1`, and $`L^2` consequences of compact support for
Mathlib's Chebyshev orthogonality measure {name}`Polynomial.Chebyshev.measureT`.

The normalized Chebyshev modes and their orthonormality live in
{module -checked}`TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure`. The lemmas
here are the un-normalized consumer forms used by the Chebyshev Hilbert basis
({module -checked}`TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.HilbertBasis`): every
real polynomial moment is finite, every real polynomial evaluation is integrable and square
integrable, integrability is also stated after casting to any {forward_lean}`[RCLike 𝕜]` scalar
field, and the cast evaluations are packaged as elements of $`L^2`
({forward}`TauCeti.polynomialEvalChebyshevLp`).
-/

public section

namespace TauCeti

open MeasureTheory Polynomial.Chebyshev

/-- Every real monomial has finite $`L^1` moment with respect to the Chebyshev {name}`T` measure. -/
lemma integrable_pow_measureT (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) Polynomial.Chebyshev.measureT :=
  integrable_measureT (by fun_prop)

/-- A real polynomial evaluation is integrable with respect to the Chebyshev {name}`T` measure. -/
lemma integrable_eval_measureT (q : Polynomial ℝ) :
    Integrable (fun x : ℝ => q.eval x) Polynomial.Chebyshev.measureT :=
  integrable_eval_of_forall_integrable_pow integrable_pow_measureT q

/-- A real polynomial evaluation, cast to any {name}`RCLike` scalar field, is integrable with
respect to the Chebyshev {name}`T` measure. -/
lemma integrable_algebraMap_eval_measureT {𝕜 : Type*} [RCLike 𝕜] (q : Polynomial ℝ) :
    Integrable (fun x : ℝ => (algebraMap ℝ 𝕜) (q.eval x))
      Polynomial.Chebyshev.measureT := by
  simpa only [RCLike.algebraMap_eq_ofReal] using
    (integrable_eval_measureT q).ofReal (𝕜 := 𝕜)

/-- A real polynomial evaluation lies in $`L^2` with respect to the Chebyshev {name}`T` measure. -/
lemma memLp_two_eval_measureT (q : Polynomial ℝ) :
    MemLp (fun x : ℝ => q.eval x) 2 Polynomial.Chebyshev.measureT :=
  memLp_eval_of_forall_integrable_pow (fun x _ _ => norm_pow x _) ENNReal.ofNat_ne_top
    integrable_pow_measureT q

/-- Evaluate a real polynomial and, casting into any {lean}`[RCLike 𝕜]` scalar field, regard the
result as an element of $`L^2(\operatorname{measureT})`.

The map is well-defined because every polynomial has finite second moment for the Chebyshev
measure. -/
noncomputable def polynomialEvalChebyshevLp (𝕜 : Type*) [RCLike 𝕜] :
    Polynomial ℝ →ₗ[ℝ] Lp 𝕜 2 Polynomial.Chebyshev.measureT :=
  polynomialEvalLp 𝕜 <|
    memLp_pow_of_forall_integrable_pow (fun x _ _ => norm_pow x _) ENNReal.ofNat_ne_top
      integrable_pow_measureT

/-- The $`L^2` representative of a polynomial evaluation is the expected scalar-cast pointwise
evaluation. -/
lemma coeFn_polynomialEvalChebyshevLp (𝕜 : Type*) [RCLike 𝕜] (q : Polynomial ℝ) :
    ⇑(polynomialEvalChebyshevLp 𝕜 q) =ᵐ[Polynomial.Chebyshev.measureT]
      fun x => (algebraMap ℝ 𝕜) (q.eval x) :=
  coeFn_polynomialEvalLp 𝕜 _ q

end TauCeti
