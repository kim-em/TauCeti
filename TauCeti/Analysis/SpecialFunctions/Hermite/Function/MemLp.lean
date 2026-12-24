/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import TauCeti.RingTheory.Polynomial.Hermite.Real
public import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrability, $`L^2` membership, and normalization of the Hermite functions

This file continues the object API for the Hermite functions
$`\psi_n(x) = H_n(x\sqrt{2}) \exp(-x^2/2) / \sqrt{n!\sqrt{\pi}}` ({name}`TauCeti.hermiteFunction`),
adding its regularity facts:

* {forward}`TauCeti.integrable_hermiteFunction` — every $`\psi_n` is integrable against Lebesgue
  measure;
* {forward}`TauCeti.memLp_two_hermiteFunction` — every $`\psi_n` is in
  $`L^2(\operatorname{volume})`, the membership the
  {forward}`TauCeti.hermiteFunctionLp`/{forward}`TauCeti.hermiteHilbertBasis` layer needs to package
  $`\psi_n` as an {name (full := MeasureTheory.Lp)}`Lp` element.
* {forward}`TauCeti.integral_hermiteFunction_zero_mul_self` — the zeroth Hermite function has square
  integral one.

The membership results use the reusable engine {name}`TauCeti.integrable_eval_mul_gaussianEnvelope`:
a real polynomial evaluated pointwise, times a Gaussian envelope $`\exp(-(x - \mu)^2/(2v))` of any
center $`\mu` and positive variance $`v`, is Lebesgue-integrable. It is obtained by transporting the
polynomial's integrability against the Gaussian _measure_ $`\operatorname{gaussianReal}(\mu, v)`
(all of whose moments are finite, {name}`TauCeti.integrable_pow_gaussianReal`, so
{name}`TauCeti.integrable_eval_of_forall_integrable_pow` applies) across the change of variables
{lean}`∀ (μ : ℝ) (v : NNReal), ProbabilityTheory.gaussianReal μ v = MeasureTheory.volume.withDensity (ProbabilityTheory.gaussianPDF μ v)`
with {name (full := MeasureTheory.integrable_withDensity_iff)}`integrable_withDensity_iff`. Applied
to the polynomial $`H_n(\cdot\sqrt{2})` with $`v = 1` this gives the $`L^1` membership, and to its
square with $`v = \tfrac{1}{2}` (whose envelope $`\exp(-x^2)` is $`\psi_n^2` up to the constant) the
$`L^2` membership. The zeroth-mode normalization additionally uses Mathlib's Gaussian density
normalization
{name (full := ProbabilityTheory.integral_gaussianPDFReal_eq_one)}`integral_gaussianPDFReal_eq_one`.

Mathlib's Gaussian density API
({name (full := ProbabilityTheory.gaussianReal_of_var_ne_zero)}`gaussianReal_of_var_ne_zero`,
{name (full := ProbabilityTheory.measurable_gaussianPDF)}`measurable_gaussianPDF`,
{name (full := ProbabilityTheory.gaussianPDFReal_def)}`gaussianPDFReal_def`),
{name (full := MeasureTheory.integrable_withDensity_iff)}`integrable_withDensity_iff`,
{name (full := MeasureTheory.memLp_two_iff_integrable_sq)}`memLp_two_iff_integrable_sq`, and the
{name}`Polynomial` evaluation API are consumed, not re-derived.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory Polynomial

open scoped NNReal ENNReal

/-! ## $`L^1` and $`L^2` membership of the Hermite functions -/

/-- The dilated Hermite polynomial $`H_n(\sqrt{2} \cdot X)`, the polynomial whose Gaussian envelope
is the Hermite function $`\psi_n`.

It is defined at this layer rather than at the basis layer because every {name}`MemLp` result below
is already about it: $`\psi_n` _is_ this polynomial times $`\exp(-x^2/2)`, up to normalization. -/
noncomputable def hermiteDilated (n : ℕ) : Polynomial ℝ :=
  (hermiteℝ n).comp (Polynomial.C (Real.sqrt 2) * X)

/-- The defining equation of {name}`TauCeti.hermiteDilated`, exported so that consumers in other
modules can rewrite with it. -/
theorem hermiteDilated_def (n : ℕ) :
    hermiteDilated n
      = (hermiteℝ n).comp (Polynomial.C (Real.sqrt 2) * Polynomial.X) := by
  rw [hermiteDilated]

/-- Evaluating the dilated Hermite polynomial is $`\operatorname{aeval}(\cdot\sqrt{2})`. -/
theorem eval_hermiteDilated (n : ℕ) (x : ℝ) :
    (hermiteDilated n).eval x = aeval (x * Real.sqrt 2) (hermite n) := by
  rw [hermiteDilated_def, eval_comp, eval_mul, eval_X, eval_C, eval_hermiteℝ, mul_comm]

/-- *Integrability ($`L^1`).* Each Hermite function is integrable against Lebesgue measure: it is a
polynomial in $`x` times the Gaussian envelope $`\exp(-x^2/2)`, the $`v = 1` case of
{name}`integrable_eval_mul_gaussianEnvelope`. -/
theorem integrable_hermiteFunction (n : ℕ) : Integrable (hermiteFunction n) volume := by
  have h := integrable_eval_mul_gaussianEnvelope 0
    (hermiteDilated n) (w := 1)
    one_ne_zero
  have exponent_one :
      ∀ x : ℝ, (-(x ^ 2 / 2) : ℝ) = -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) := by
    intro x
    push_cast
    ring
  have hfun : hermiteFunction n = fun x =>
      (hermiteDilated n).eval x
        * Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
        / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
    funext x
    rw [hermiteFunction_def, ← eval_hermiteDilated, exponent_one x]
  rw [hfun]
  exact h.div_const _

/-- *$`L^2` membership.* Each Hermite function lies in $`L^2(\operatorname{volume})`. Its square is
$`(H_n(x\sqrt{2}))^2 \exp(-x^2)` up to the constant $`(n!\sqrt{\pi})`, integrable by
{name}`integrable_eval_mul_exp_neg_sq`, and $`L^2` membership is integrability of the square
({name}`memLp_two_iff_integrable_sq`). This is the membership {forward}`TauCeti.hermiteFunctionLp`
needs to realize $`\psi_n` as an element of {lean}`Lp ℝ 2 (volume : Measure ℝ)`. -/
theorem memLp_two_hermiteFunction (n : ℕ) : MemLp (hermiteFunction n) 2 volume := by
  rw [memLp_two_iff_integrable_sq (continuous_hermiteFunction n).aestronglyMeasurable]
  have hfun : (fun x => hermiteFunction n x ^ 2) = fun x =>
      ((hermiteDilated n) ^ 2).eval x
        * Real.exp (-x ^ 2)
        / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ^ 2 := by
    funext x
    have henv : Real.exp (-(x ^ 2 / 2)) ^ 2 = Real.exp (-x ^ 2) := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    rw [hermiteFunction_def, div_pow, mul_pow, henv, eval_pow, eval_hermiteDilated]
  rw [hfun]
  exact (integrable_eval_mul_exp_neg_sq _).div_const _

/-! ## Zeroth-mode normalization -/

private lemma integral_hermiteFunction_zero_mul_self_expanded :
    ∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) *
      (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi)) = 1 := by
  -- The integrand is the normalized Gaussian density `gaussianPDFReal 0 (1/2)`, so this is the
  -- `μ = 0`, `v = 1/2` case of Mathlib's `integral_gaussianPDFReal_eq_one`.
  rw [← integral_gaussianPDFReal_eq_one 0 (v := (1 / 2 : ℝ≥0)) (by norm_num)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hden : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi) =
      Real.sqrt Real.pi := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) = Real.exp (-x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hv : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by push_cast; ring
  have hpi : (2 : ℝ) * Real.pi * (1 / 2) = Real.pi := by ring
  have htwo : (2 : ℝ) * (1 / 2) = 1 := by ring
  simp only [gaussianPDFReal]
  rw [div_mul_div_comm, hexp, hden, hv, sub_zero, hpi, htwo, div_one, div_eq_inv_mul]

/-- The zeroth Hermite function has square integral one. This is the $`n = 0` case of the
orthonormality of the Hermite functions. -/
lemma integral_hermiteFunction_zero_mul_self :
    ∫ x : ℝ, hermiteFunction 0 x * hermiteFunction 0 x = 1 := by
  simpa only [hermiteFunction_zero] using integral_hermiteFunction_zero_mul_self_expanded

end TauCeti
