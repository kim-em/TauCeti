/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian
public import TauCeti.NumberTheory.LFunctions.Theta.Surface.Haar
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The gamma integral of the archimedean Gaussian

For a point $`x` of the mixed space of a number field $`K` with nonzero norm, the archimedean
Gaussian $`y \mapsto \exp(-\pi \sum_w y_w |x_w|^2)`, integrated against $`N(y)^{s/2}` and the
multiplicative Haar measure $`dy / y` of the positive parameters, is a product of one gamma integral
per infinite place:

$`\int \exp(-\pi \sum_w y_w |x_w|^2) N(y)^{s/2} dy / y = \Gamma_{\mathbb{R}}(s)^{r_1} \Gamma_{\mathbb{R}}(2s)^{r_2} |N(x)|^{-s}`

for $`0 < \operatorname{Re} s`
({forward}`TauCeti.LFunctions.integral_archGaussian_mul_archNorm_cpow`), with
$`N(y) = \prod_w y_w^{\operatorname{mult}(w)}` and
$`|N(x)| = \prod_w |x_w|^{\operatorname{mult}(w)}` (Mathlib's
{name (full := NumberField.mixedEmbedding.norm)}`mixedEmbedding.norm`). At a real place the factor
is $`\int_0^{\infty} e^{-\pi t x^2} t^{s/2} dt / t = \Gamma_{\mathbb{R}}(s) |x|^{-s}`; at a complex
place it is
$`\int_0^{\infty} e^{-\pi t |z|^2} t^s dt / t = \pi^{-s} \Gamma(s) |z|^{-2s} = \Gamma_{\mathbb{R}}(2s) |z|^{-2s}`.
In terms of Deligne's $`\Gamma_{\mathbb{C}}(s) = 2 (2\pi)^{-s} \Gamma(s)` the complex factor is
$`2^{s-1} \Gamma_{\mathbb{C}}(s)`: a complex coordinate counts once in the Gaussian, in accordance
with the Euclidean pairing {name}`TauCeti.NumberField.mixedEmbedding.mixedInner`, and $`dy / y` is
the product over places, so the complex places contribute $`2^{r_2(s-1)}` against the gamma factor
$`\Gamma_{\mathbb{R}}(s)^r_1 \Gamma_{\mathbb{C}}(s)^r_2` of the completed Dedekind zeta function.

This is the gamma integral contributed by one unit orbit of lattice points when the theta series of
an ideal lattice is integrated over the cone above a fundamental domain for the units (Hecke's
integral representation of a partial zeta function). The integrand is integrable
({forward}`TauCeti.LFunctions.integrable_archGaussian_mul_archNorm_cpow`), as the interchange of the
lattice sum with the integral requires. At positive parameters its norm is its value at
$`\operatorname{Re} s` ({forward}`TauCeti.LFunctions.ofReal_norm_archGaussian_mul_archNorm_cpow`),
so its integral over any set of parameters is the real part of the integral at
$`\operatorname{Re} s`
({forward}`TauCeti.LFunctions.setIntegral_norm_archGaussian_mul_archNorm_cpow`).

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §§4–5.
-/

public section

noncomputable section

open Complex MeasureTheory Set NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Real

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### The product over the places -/

/-- The coordinates of a point of nonzero norm are positive at every place. -/
private theorem normAtPlace_pos_of_norm_ne_zero {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) (w : InfinitePlace K) : 0 < normAtPlace w x :=
  (normAtPlace_nonneg w x).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)

omit [NumberField K] in
/-- The exponent {lean}`mult w * s` at a place of multiplicity {lean}`mult w` has positive real
part. -/
private theorem re_mult_mul_pos (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    0 < ((mult w : ℂ) * s).re := by
  simpa using mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mult_ne_zero (w := w)))) hs

/-- A principal power of $`\prod_w b_w^{\operatorname{mult}(w)}`, for nonnegative {lean}`b`, is
$`\prod_w b_w^{\operatorname{mult}(w) \cdot z}`.
-/
private theorem ofReal_prod_pow_mult_cpow {b : InfinitePlace K → ℝ} (hb : ∀ w, 0 ≤ b w)
    (z : ℂ) : ((∏ w, b w ^ mult w : ℝ) : ℂ) ^ z = ∏ w, (b w : ℂ) ^ (mult w * z) := by
  rw [ofReal_prod_cpow _ fun w _ ↦ pow_nonneg (hb w) _]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [ofReal_pow, ofReal_pow_cpow (hb w)]

/-- On the positive orthant the integrand splits into one factor per infinite place. -/
private theorem archGaussian_mul_archNorm_cpow_eq_prod {y : realSpace K} (hy : ∀ w, 0 < y w)
    (x : mixedSpace K) (s : ℂ) :
    archGaussian y x * (archNorm y : ℂ) ^ (s / 2) =
      ∏ w, (y w : ℂ) ^ (mult w * s / 2) *
        (Real.exp (-(π * normAtPlace w x ^ 2 * y w)) : ℂ) := by
  rw [Finset.prod_mul_distrib, mul_comm, archGaussian_apply, archNorm_apply,
    ofReal_prod_pow_mult_cpow fun w ↦ (hy w).le, Finset.mul_sum, Real.exp_sum, ofReal_prod]
  simp_rw [mul_div_assoc]
  congr 1
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  ring_nf

/-- The product over the places of $`\Gamma_{\mathbb{R}}(\operatorname{mult}(w) \cdot s)` is
$`\Gamma_{\mathbb{R}}(s)^r_1 \Gamma_{\mathbb{R}}(2s)^r_2`. -/
private theorem prod_Gammaℝ_mult_mul (s : ℂ) :
    ∏ w : InfinitePlace K, Gammaℝ (mult w * s) =
      Gammaℝ s ^ nrRealPlaces K * Gammaℝ (2 * s) ^ nrComplexPlaces K := by
  classical
  rw [prod_eq_prod_mul_prod]
  simp_rw [mult_isReal, mult_isComplex, Finset.prod_const, Finset.card_univ]
  push_cast
  rw [one_mul]

variable {x : mixedSpace K} {s : ℂ}

/-- For {lean}`x` of nonzero norm and $`0 < \operatorname{Re} s`, the archimedean Gaussian against
$`N(y)^{s/2}` is integrable for the multiplicative Haar measure $`dy / y` of the parameters. -/
theorem integrable_archGaussian_mul_archNorm_cpow (hx : mixedEmbedding.norm x ≠ 0)
    (hs : 0 < s.re) :
    Integrable (fun y ↦ archGaussian y x * (archNorm y : ℂ) ^ (s / 2)) (archHaar K) := by
  have ha := normAtPlace_pos_of_norm_ne_zero hx
  have hint := Integrable.fintype_prod (μ := fun _ : InfinitePlace K ↦ multHaar)
    fun w ↦ integrable_multHaar_cpow_div_two_mul_exp_neg_pi_mul_sq (ha w).ne'
      (re_mult_mul_pos w hs)
  rw [← archHaar_def] at hint
  refine hint.congr ?_
  filter_upwards [ae_archHaar_pos] with y hy
  exact (archGaussian_mul_archNorm_cpow_eq_prod hy x s).symm

/-- *The gamma integral of the archimedean Gaussian.* For {lean}`x` of nonzero norm and
$`0 < \operatorname{Re} s`,
$`\int \exp(-\pi \sum_w y_w |x_w|^2) N(y)^{s/2} dy / y = \Gamma_{\mathbb{R}}(s)^{r_1} \Gamma_{\mathbb{R}}(2s)^{r_2} |N(x)|^{-s}`.
The factor $`\Gamma_{\mathbb{R}}(2s) = \pi^{-s} \Gamma(s)` of a complex place is
$`2^{s-1} \Gamma_{\mathbb{C}}(s)`. -/
theorem integral_archGaussian_mul_archNorm_cpow (hx : mixedEmbedding.norm x ≠ 0)
    (hs : 0 < s.re) :
    ∫ y, archGaussian y x * (archNorm y : ℂ) ^ (s / 2) ∂archHaar K =
      Gammaℝ s ^ nrRealPlaces K * Gammaℝ (2 * s) ^ nrComplexPlaces K *
        (mixedEmbedding.norm x : ℂ) ^ (-s) := by
  have ha := normAtPlace_pos_of_norm_ne_zero hx
  calc ∫ y, archGaussian y x * (archNorm y : ℂ) ^ (s / 2) ∂archHaar K
      = ∫ y, ∏ w, (y w : ℂ) ^ (mult w * s / 2) *
          (Real.exp (-(π * normAtPlace w x ^ 2 * y w)) : ℂ) ∂archHaar K := by
        refine integral_congr_ae ?_
        filter_upwards [ae_archHaar_pos] with y hy
        exact archGaussian_mul_archNorm_cpow_eq_prod hy x s
    _ = ∏ w, ∫ t, (t : ℂ) ^ (mult w * s / 2) *
          (Real.exp (-(π * normAtPlace w x ^ 2 * t)) : ℂ) ∂multHaar := by
        rw [archHaar_def]
        exact integral_fintype_prod_eq_prod (fun w (t : ℝ) ↦ (t : ℂ) ^ (mult w * s / 2) *
          (Real.exp (-(π * normAtPlace w x ^ 2 * t)) : ℂ))
    _ = ∏ w, Gammaℝ (mult w * s) * (normAtPlace w x : ℂ) ^ (mult w * -s) := by
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [integral_multHaar_cpow_div_two_mul_exp_neg_pi_mul_sq _ (re_mult_mul_pos w hs),
          abs_of_pos (ha w), ← mul_neg]
    _ = _ := by
        rw [Finset.prod_mul_distrib, prod_Gammaℝ_mult_mul, mixedEmbedding.norm_apply,
          ofReal_prod_pow_mult_cpow fun w ↦ (ha w).le]

/-- At a positive parameter {lean}`y`, the norm of the Gaussian against $`N(y)^{s/2}` is its value
at $`\operatorname{Re} s`; this dominates the integrand at {lean}`s` by the one at
$`\operatorname{Re} s`. -/
theorem ofReal_norm_archGaussian_mul_archNorm_cpow {y : realSpace K} (hy : ∀ w, 0 < y w) :
    (‖archGaussian y x * (archNorm y : ℂ) ^ (s / 2)‖ : ℂ) =
      archGaussian y x * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2) := by
  have hN := archNorm_pos hy
  have hσ : (s.re : ℂ) / 2 = ((s.re / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hN, hσ, ← ofReal_cpow hN.le, archGaussian_apply,
    ← ofReal_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, div_ofNat_re]

/-- The integral of the norm of the Gaussian against $`N(y)^{s/2}` over a set {lean}`S` of
parameters is the real part of the integral over {lean}`S` at $`\operatorname{Re} s`, since
$`dy / y` is concentrated on the positive orthant. -/
theorem setIntegral_norm_archGaussian_mul_archNorm_cpow (S : Set (realSpace K)) :
    ∫ y in S, ‖archGaussian y x * (archNorm y : ℂ) ^ (s / 2)‖ ∂archHaar K =
      (∫ y in S, archGaussian y x * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2) ∂archHaar K).re := by
  have h : ∫ y in S, archGaussian y x * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2) ∂archHaar K =
      ∫ y in S, (‖archGaussian y x * (archNorm y : ℂ) ^ (s / 2)‖ : ℂ) ∂archHaar K := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ae_archHaar_pos] with y hy
    exact (ofReal_norm_archGaussian_mul_archNorm_cpow hy).symm
  rw [h, integral_complex_ofReal, ofReal_re]

end TauCeti.LFunctions
