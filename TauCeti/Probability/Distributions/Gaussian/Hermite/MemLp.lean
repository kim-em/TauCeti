/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
public import TauCeti.RingTheory.Polynomial.Hermite.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^2` membership of the Hermite polynomials against a Gaussian measure

This file specializes the generic Gaussian/polynomial $`L^2` membership of
{module}`TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp` to the probabilists' Hermite
polynomials {forward_lean}`Polynomial.hermite n`. The Hermite statement
{forward (full := TauCeti.memLp_hermite_gaussianReal)}`memLp_hermite_gaussianReal` is the
variance-general $`L^2` membership of the normalized Hermite polynomials $`H_n / \sqrt{n!}` under
$`\operatorname{gaussianReal}(0, v)`.

The scalar-generic cast to {forward_lean}`[RCLike 𝕜]` (so that the statement serves
$`L^2(\mu; \mathbb{k})` uniformly for $`\mathbb{k} = \mathbb{R}` and $`\mathbb{k} = \mathbb{C}`)
reuses Mathlib's {name (full := MeasureTheory.MemLp.ofReal)}`MemLp.ofReal`, rewriting the
$`\operatorname{algebraMap}(\mathbb{R}, \mathbb{k})` cast to {name}`RCLike.ofReal`.

The {name}`Polynomial` evaluation API and {name (full := MeasureTheory.MemLp.ofReal)}`MemLp.ofReal`
are consumed, not re-derived.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory Polynomial

open scoped NNReal ENNReal

/-! ## Scalar-generic cast and the Hermite instance -/

variable {𝕜 : Type*} [RCLike 𝕜]

/-- *Variance-general $`L^2` membership.* The normalized probabilists' Hermite polynomial
$`H_n / \sqrt{n!}`, cast into {lean}`𝕜`, is square-integrable against every centred real Gaussian
{lean}`gaussianReal 0 v`. Immediate from {name}`memLp_eval_gaussianReal` (Hermite is a polynomial)
and the scalar cast {name}`MemLp.ofReal`. -/
theorem memLp_hermite_gaussianReal (n : ℕ) (v : ℝ≥0) :
    MemLp (fun x => (algebraMap ℝ 𝕜) (aeval x (hermite n) / Real.sqrt (n.factorial))) 2
      (gaussianReal 0 v) := by
  have key : ∀ x : ℝ, aeval x (hermite n) / Real.sqrt (n.factorial)
      = (hermiteℝ n).eval x * (Real.sqrt (n.factorial))⁻¹ := by
    intro x
    rw [div_eq_mul_inv, eval_hermiteℝ]
  simp only [key]
  simpa only [← RCLike.algebraMap_eq_ofReal] using
    ((memLp_eval_gaussianReal 0 v _ ENNReal.ofNat_ne_top (p := 2)).mul_const _).ofReal
      (K := 𝕜)

end TauCeti
