/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import scripts.DocRoles

set_option doc.verso true

/-!
# From the weighted prime count to the unweighted one

A prime-number-theorem argument delivers its conclusion for a _logarithmically weighted_ count: a
Tauberian theorem applied to a logarithmic derivative sees the von Mangoldt coefficients, hence the
count $`\psi` weighted by $`\log p` and taken over prime powers, and a separate elementary estimate
for the prime-power contribution passes from $`\psi` to the count $`\vartheta` over primes alone.
The statement one wants is about the _unweighted_ count $`\pi`. This file carries out that last
passage for the primes of a number field, taking the asymptotic for $`\vartheta` as given: if
$`\vartheta(x) = \delta x + o(x)`, then $`\pi(x) = \delta \operatorname{Li}(x) + o(x/\log x)`, where
$`\operatorname{Li}` is the offset logarithmic integral of
{module}`TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic`.

The bridge is the exact Abel-summation identity
{name}`TauCeti.primeCount_eq_primeTheta_div_log_add_integral` together with the antiderivative
identity {name}`TauCeti.Real.logIntegral_eq_div_log_sub_add` for $`\operatorname{Li}`. Subtracting
the two cancels the main terms and leaves {forward}`TauCeti.primeCount_sub_mul_logIntegral_eq`, an
identity valid for every $`x \ge 2` and every $`\delta`, whose three remaining summands are each
$`o(x / \log x)`.

Nothing here uses an analytic continuation or a nonvanishing statement: the hypothesis on
$`\vartheta` is taken as given, and the transfer covers the zero-density case $`\delta = 0` as well.

## Main results

* {forward}`TauCeti.primeCount_sub_mul_logIntegral_eq`: the exact identity
  $`\pi(x) - \delta \operatorname{Li}(x) = \frac{\vartheta(x) - \delta x}{\log x} + \int_2^x \frac{\vartheta(t) - \delta t}{t \log^2 t}\,dt + \frac{2\delta}{\log 2}`.
* {forward}`TauCeti.primeCount_sub_mul_logIntegral_isLittleO`: the transfer itself, stated so that
  it covers the density $`\delta = 0` as well.
* {forward}`TauCeti.primeCount_asymptotic_of_primeTheta`: the quotient form
  $`\vartheta(x) \sim \delta x \implies \pi(x) \sim \delta \operatorname{Li}(x)` for every
  $`\delta`, and {forward}`TauCeti.primeCount_isLittleO_logIntegral` for the zero-density case,
  where $`\pi(x) = o(\operatorname{Li}(x))` is the meaningful statement.

## References

* H. Davenport, _Multiplicative Number Theory_, Chapter 1.
* G. Tenenbaum, _Introduction to Analytic and Probabilistic Number Theory_, Chapter I.2.

Mathlib's
{name (scope := "Mathlib.NumberTheory.Chebyshev")}`Chebyshev.primeCounting_sub_theta_div_log_isBigO`
performs the same partial-summation step for the rational primes; the argument below follows it, and
replaces its explicit Chebyshev bound by the hypothesis on $`\vartheta`.
-/

public section

namespace TauCeti

open Asymptotics Filter MeasureTheory
open scoped nonZeroDivisors NumberField
open IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}

/-- The error term $`\vartheta(t) - \delta t` is interval integrable: $`\vartheta` is monotone and
$`t \mapsto \delta t` is continuous. -/
theorem intervalIntegrable_primeTheta_sub_const_mul (S : Set (HeightOneSpectrum (𝓞 K)))
    (δ a b : ℝ) :
    IntervalIntegrable (fun t ↦ primeTheta K S t - δ * t) volume a b :=
  (primeTheta_mono S).intervalIntegrable.sub
    (Continuous.intervalIntegrable (by fun_prop) a b)

/-- *The exact remainder identity.* Subtracting $`\delta \operatorname{Li}(x)` from the
Abel-summation formula for $`\pi(x)` cancels the two $`x / \log x` main terms and leaves a boundary
quotient, an integral against $`(t \log^2 t)^{-1}` of the same error term, and the constant coming
from the base point $`2` of $`\operatorname{Li}`.

The identity holds for every real {lean}`δ`; no hypothesis relating $`\vartheta` and {lean}`δ` is
used. -/
theorem primeCount_sub_mul_logIntegral_eq (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) {x : ℝ}
    (hx : 2 ≤ x) :
    primeCount K S x - δ * Real.logIntegral x =
      (primeTheta K S x - δ * x) / Real.log x +
        (∫ t in (2 : ℝ)..x, (primeTheta K S t - δ * t) / (t * Real.log t ^ 2)) +
        2 * δ / Real.log 2 := by
  have hsplit := Real.integral_div_mul_log_sq_eq_sub_add δ one_lt_two (by linarith)
    (primeTheta_mono S).intervalIntegrable
  rw [primeCount_eq_primeTheta_div_log_add_integral, ← intervalIntegral.integral_of_le hx, hsplit,
    Real.logIntegral_eq_div_log_sub_add hx, sub_div]
  ring

/-- *The transfer from $`\vartheta` to $`\pi`.* If the logarithmically weighted count of the primes
of {lean}`S` satisfies $`\vartheta(x) = \delta x + o(x)`, then the unweighted count satisfies
$`\pi(x) = \delta \operatorname{Li}(x) + o(x/\log x)`.

Stated with an error term rather than as an equivalence, this covers $`\delta = 0` as well; the two
quotient forms are {forward}`TauCeti.primeCount_asymptotic_of_primeTheta` and
{forward}`TauCeti.primeCount_isLittleO_logIntegral`. -/
theorem primeCount_sub_mul_logIntegral_isLittleO
    (h : (fun x ↦ primeTheta K S x - δ * x) =o[atTop] id) :
    (fun x ↦ primeCount K S x - δ * Real.logIntegral x) =o[atTop] fun x : ℝ ↦ x / Real.log x := by
  have hboundary : (fun x ↦ (primeTheta K S x - δ * x) / Real.log x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
    simpa [div_eq_mul_inv] using
      h.mul_isBigO (isBigO_refl (fun x : ℝ ↦ (Real.log x)⁻¹) atTop)
  have hintegral :
      (fun x ↦ ∫ t in (2 : ℝ)..x, (primeTheta K S t - δ * t) / (t * Real.log t ^ 2)) =o[atTop]
        fun x : ℝ ↦ x / Real.log x :=
    Real.isLittleO_integral_div_mul_log_sq h.isBigO
  have hconst := Real.isLittleO_const_div_log (2 * δ / Real.log 2)
  refine ((hboundary.add hintegral).add hconst).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  exact (primeCount_sub_mul_logIntegral_eq S δ hx).symm

/-- *The zero-density case.* If the logarithmically weighted count of {lean}`S` is $`o(x)`, then
{lean}`S` contains $`o(\operatorname{Li}(x))` primes up to $`x`. An asymptotic equivalence is _not_
the right statement here: $`\pi \sim 0` would force $`\pi` to vanish eventually. -/
theorem primeCount_isLittleO_logIntegral (h : primeTheta K S =o[atTop] id) :
    primeCount K S =o[atTop] Real.logIntegral := by
  have h0 : (fun x ↦ primeCount K S x - (0 : ℝ) * Real.logIntegral x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x :=
    primeCount_sub_mul_logIntegral_isLittleO (by simpa using h)
  simpa using h0.trans_isBigO Real.logIntegral_isEquivalent_div_log.isBigO_symm

/-- *$`\vartheta(x) \sim \delta x` implies $`\pi(x) \sim \delta \operatorname{Li}(x)`.* This is the
transfer the prime-number-theorem chain consumes: it turns an asymptotic for $`\vartheta`, as
produced by a Tauberian theorem, into one for $`\pi`. For $`\delta = 0` both asymptotic equivalences
say that the counts vanish eventually. -/
theorem primeCount_asymptotic_of_primeTheta
    (h : primeTheta K S ~[atTop] fun x ↦ δ * x) :
    primeCount K S ~[atTop] fun x ↦ δ * Real.logIntegral x := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp only [zero_mul] at h ⊢
    exact isEquivalent_zero_iff_eventually_zero.2
      ((isEquivalent_zero_iff_eventually_zero.1 h).mono
        fun x hx ↦ primeCount_eq_zero_of_primeTheta_eq_zero hx)
  have hlin : (fun x : ℝ ↦ δ * x) =O[atTop] (id : ℝ → ℝ) :=
    (isBigO_refl (id : ℝ → ℝ) atTop).const_mul_left δ
  have h' : (fun x ↦ primeTheta K S x - δ * x) =o[atTop] id :=
    h.isLittleO.trans_isBigO hlin
  exact (primeCount_sub_mul_logIntegral_isLittleO h').trans_isBigO
    (Real.logIntegral_isEquivalent_div_log.isBigO_symm.const_mul_right hδ)

end TauCeti
