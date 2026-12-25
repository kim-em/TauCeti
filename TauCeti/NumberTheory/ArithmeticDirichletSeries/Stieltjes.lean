/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Northcott.Stieltjes
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation
import scripts.DocRoles

set_option doc.verso true

/-!
# Stieltjes integration by parts and prime counting

The generic Northcott–Stieltjes construction and its measure and integral identities are in
{module}`TauCeti.Order.Northcott.Stieltjes`. This module combines them with Abel summation to obtain
Stieltjes integration by parts. For prime counts of a number field it gives the identities
$`\pi_S(x) = \int_{(1, x]} \frac{d\vartheta_S(t)}{\log t}` and
$`\vartheta_S(x) = \int_{(1, x]} \log t \, d\pi_S(t)` for every real $`x`.

## Main definitions

* {forward}`TauCeti.primeThetaStieltjes` and {forward}`TauCeti.primeCountStieltjes`: the weighted
  and unweighted prime counts of a set of primes, as Stieltjes functions.

## Main results

* {forward}`TauCeti.setIntegral_Ioc_summatoryStieltjes_eq_sub_sub_integral`: Abel summation as
  Stieltjes integration by parts.
* {forward}`TauCeti.primeCount_eq_integral_primeThetaStieltjes` and
  {forward}`TauCeti.primeTheta_eq_integral_primeCountStieltjes`: $`d\pi_S = d\vartheta_S / \log t`
  and $`d\vartheta_S = \log t \, d\pi_S` in integrated form.

## References

* G. Tenenbaum, _Introduction to Analytic and Probabilistic Number Theory_, Chapter I.0.
-/

public section

namespace TauCeti

open MeasureTheory Set Filter
open scoped Topology NumberField
open IsDedekindDomain

section Summatory

variable {ι : Type*} (N : ι → ℕ) [Northcott N]

/-- *Abel summation as Stieltjes integration by parts.* For real cutoffs $`a \le b` and a function
{lean}`g` with values in $`\mathbb{R}` or $`\mathbb{C}`, differentiable on $`[a, b]` with integrable
derivative, $`\int_{(a, b]} g \, dA = g(b) A(b) - g(a) A(a) - \int_a^b g'(t) A(t) \, dt`, where
$`A = \operatorname{summatory}(N, w)`. -/
theorem setIntegral_Ioc_summatoryStieltjes_eq_sub_sub_integral {𝕜 : Type*} [RCLike 𝕜]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {g : ℝ → 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hg_diff : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t) (hg_int : IntegrableOn (deriv g) (Icc a b)) :
    ∫ t in Ioc a b, g t ∂(summatoryStieltjes N hw).measure =
      g b * summatory N w b - g a * summatory N w a -
        ∫ t in Ioc a b, deriv g t * summatory N w t := by
  have hcast (x : ℝ) : ((summatory N w x : ℝ) : 𝕜) = summatory N (fun i ↦ (w i : 𝕜)) x := by
    simp only [summatory_apply, RCLike.ofReal_sum]
  simp only [setIntegral_Ioc_summatoryStieltjes N hw g hab, RCLike.real_smul_eq_coe_mul, hcast]
  exact summatory_mul_eq_sub_sub_integral_mul N _ hab hg_diff hg_int

end Summatory

/-! ### The prime counts of a number field -/

section NumberField

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- The logarithmically weighted prime count $`\vartheta_S` of a set {lean}`S` of primes, as a
Stieltjes function. -/
noncomputable def primeThetaStieltjes (S : Set (HeightOneSpectrum (𝓞 K))) :
    StieltjesFunction ℝ :=
  summatoryStieltjes (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal)
    (w := S.indicator fun v ↦ Real.log (Ideal.absNorm v.asIdeal : ℝ))
    (indicator_nonneg fun v _ ↦ log_absNorm_asIdeal_nonneg v)

variable (K) in
/-- The prime count $`\pi_S` of a set {lean}`S` of primes, as a Stieltjes function. -/
noncomputable def primeCountStieltjes (S : Set (HeightOneSpectrum (𝓞 K))) :
    StieltjesFunction ℝ :=
  summatoryStieltjes (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal)
    (w := S.indicator 1) (indicator_nonneg fun _ _ ↦ zero_le_one)

/-- The Stieltjes function {lean}`primeThetaStieltjes K S` evaluates to $`\vartheta_S`. -/
@[simp]
theorem primeThetaStieltjes_apply (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primeThetaStieltjes K S x = primeTheta K S x := by
  rw [primeThetaStieltjes, summatoryStieltjes_apply, primeTheta_apply, summatory_apply]

/-- The Stieltjes function {lean}`primeCountStieltjes K S` evaluates to $`\pi_S`. -/
@[simp]
theorem primeCountStieltjes_apply (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primeCountStieltjes K S x = primeCount K S x := by
  rw [primeCountStieltjes, summatoryStieltjes_apply, primeCount_apply, summatory_apply]

/-- *$`\pi_S` from $`\vartheta_S` as a Stieltjes integral:*
$`\pi_S(x) = \int_{(1, x]} \frac{d\vartheta_S(t)}{\log t}` for every real cutoff {lean}`x`. -/
theorem primeCount_eq_integral_primeThetaStieltjes (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primeCount K S x = ∫ t in Ioc 1 x, (Real.log t)⁻¹ ∂(primeThetaStieltjes K S).measure := by
  rw [← primeCountStieltjes_apply, primeCountStieltjes, summatoryStieltjes_apply,
    primeThetaStieltjes,
    setIntegral_Ioc_summatoryStieltjes_of_lt _ _ _ (fun v ↦ by exact_mod_cast v.one_lt_absNorm)]
  refine congrArg (summatory _ · x) (funext fun v ↦ ?_)
  by_cases hv : v ∈ S
  · rw [indicator_of_mem hv, indicator_of_mem hv, Pi.one_apply, smul_eq_mul,
      mul_inv_cancel₀ (log_absNorm_asIdeal_pos v).ne']
  · rw [indicator_of_notMem hv, indicator_of_notMem hv, zero_smul]

/-- *$`\vartheta_S` from $`\pi_S` as a Stieltjes integral:*
$`\vartheta_S(x) = \int_{(1, x]} \log t \, d\pi_S(t)` for every real cutoff {lean}`x`. -/
theorem primeTheta_eq_integral_primeCountStieltjes (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primeTheta K S x = ∫ t in Ioc 1 x, Real.log t ∂(primeCountStieltjes K S).measure := by
  rw [← primeThetaStieltjes_apply, primeThetaStieltjes, summatoryStieltjes_apply,
    primeCountStieltjes,
    setIntegral_Ioc_summatoryStieltjes_of_lt _ _ _ (fun v ↦ by exact_mod_cast v.one_lt_absNorm)]
  refine congrArg (summatory _ · x) (funext fun v ↦ ?_)
  by_cases hv : v ∈ S
  · rw [indicator_of_mem hv, indicator_of_mem hv, Pi.one_apply, one_smul]
  · rw [indicator_of_notMem hv, indicator_of_notMem hv, zero_smul]

end NumberField

end TauCeti
