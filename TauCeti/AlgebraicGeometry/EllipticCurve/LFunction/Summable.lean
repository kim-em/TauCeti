/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.NumberTheory.LSeries.Convergence
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.NumberTheory.LSeries.Convolution
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.LocalBounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Convolution.Basic
import TauCeti.NumberTheory.ArithmeticFunction.LFunction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Absolute convergence of the $`L`-series of a Weierstrass curve

Let $`W` be a Weierstrass curve over a number field $`K`. Mathlib's
{name}`WeierstrassCurve.LFunction` is the formal Euler product, over the height-one primes
$`\mathfrak{p}` of $`\mathcal{O} K`, of the local factors
$`1 / f_{\mathfrak{p}}(N\mathfrak{p}^{-s})`. This file proves that its Dirichlet series converges
absolutely on $`\operatorname{Re} s > 3/2`.

_Local bound._ At a prime with finite residue field of order $`q`, the local polynomial factors over
$`\mathbb{C}` as $`(1 - \alpha T)(1 - \beta T)` with $`|\alpha|, |\beta| \le \sqrt{q}`: at good
reduction $`\alpha` and $`\beta` are the complex-conjugate roots of $`T^2 - a T + q`, and the Hasse
bound $`a^2 \le 4q` gives $`|\alpha| = |\beta| = \sqrt{q}`; at bad reduction the polynomial is
$`1 - T`, $`1 + T` or $`1`. The $`m`-th coefficient of the inverse $`1 / f(T)` is
$`\sum_{i + j = m} \alpha^i \beta^j`, of modulus at most $`(m + 1) q^{m/2}`. These local inputs are
proved in {module}`TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial` and
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.LocalBounds`.

_Global bound._ The coefficient $`(m + 1)` at $`q^m` is that of the local factor of $`\zeta_K(s)^2`
at $`\mathfrak{p}`. Comparing Euler products factor by factor, with weight $`\sqrt{n}`, gives
$`|a_n(W)| \le \sqrt{n} \sum_{N\mathfrak{a} = n} d_K(\mathfrak{a})`, where $`d_K(\mathfrak{a})` is
the number of integral ideal divisors of $`\mathfrak{a}`. The majorant is the Dirichlet series of
$`\zeta_K(s - 1/2)^2`, which converges absolutely for $`\operatorname{Re} s > 3/2`. No ellipticity
or modularity is used: the bound holds for the formal $`L`-function of every Weierstrass equation,
singular reductions having traces $`0` and $`\pm1`.

## Main results

* {forward}`WeierstrassCurve.abs_LFunction_apply_le`:
  $`|a_n(W)| \le \sqrt{n} \sum_{N\mathfrak{a} = n} d_K(\mathfrak{a})`.
* {forward}`WeierstrassCurve.LSeriesSummable_LFunction`: the $`L`-series converges absolutely on
  $`\operatorname{Re} s > 3/2`.
* {forward}`WeierstrassCurve.abscissaOfAbsConv_LFunction_le`: its abscissa of absolute convergence
  is at most $`3/2`.
* {forward}`WeierstrassCurve.abs_LFunction_apply_le_card_divisors_mul_sqrt`: over $`\mathbb{Q}`,
  $`|a_n(E)| \le d(n) \sqrt{n}`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], Theorem V.1.1 and
  Appendix C, §16.
* J. E. Cremona, _Algorithms for Modular Elliptic Curves_, 2nd ed., §2.6.
-/

public section

open Polynomial IsDedekindDomain NumberField TauCeti

namespace WeierstrassCurve

section NumberField

variable {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)

open ArithmeticFunction IdealArithmeticFunction in
/-- *The coefficient bound for the $`L`-function of a Weierstrass curve over a number field*:
$`|a_n(W)| \le \sqrt{n} \sum_{N\mathfrak{a} = n} d_K(\mathfrak{a})`, where $`\mathfrak{a}` runs over
the nonzero integral ideals of norm {lean}`n` and $`d_K(\mathfrak{a})` is the number of integral
ideal divisors of $`\mathfrak{a}` ($`\operatorname{convolution}(1, 1)`). -/
theorem abs_LFunction_apply_le (n : ℕ) :
    |(W.LFunction n : ℝ)| ≤ √n * ‖normCoeff K (convolution 1 1) n‖ := by
  have hcard (P : HeightOneSpectrum (𝓞 K)) :
      Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers K)) =
        Ideal.absNorm P.asIdeal :=
    P.natCard_residueField_adicCompletionIntegers_eq_absNorm
  have : Northcott fun P : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers K)) := by
    simp_rw [hcard]
    infer_instance
  have hbound := norm_eulerProduct_apply_le (w := fun n ↦ √(n : ℝ)) (by simp)
    (fun a b ↦ by push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _)
    (f := fun P : HeightOneSpectrum (𝓞 K) ↦
      (W.baseChange (P.adicCompletion K)).localEulerFactor (P.adicCompletionIntegers K))
    (g := fun P ↦ ofPowerSeries (Ideal.absNorm P.asIdeal)
      (PowerSeries.mk fun m ↦ (m + 1 : ℝ)))
    (fun P m ↦ hcard P ▸ norm_localEulerFactor_le _ _ m)
    (tendsTo_eulerProduct_ofPowerSeries _ _ fun _ ↦
      WeierstrassCurve.constantCoeff_localPowerSeries _ _)
    (tendsTo_eulerProduct_ofPowerSeries _ _ fun _ ↦ by simp) n
  rw [← ofReal_eulerProduct_ofPowerSeries_eq_normCoeff_convolution,
    Complex.norm_real, Real.norm_eq_abs]
  exact (Int.norm_eq_abs _ ▸ hbound).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _))

open IdealArithmeticFunction in
/-- *The $`L`-series of a Weierstrass curve converges absolutely on $`\operatorname{Re} s > 3/2`*,
over every number field and for every Weierstrass equation, singular or not. -/
theorem LSeriesSummable_LFunction {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n ↦ (W.LFunction n : ℂ)) s := by
  have hZ : LSeriesSummable (normCoeff K 1) (s - 1 / 2) :=
    (LSeriesSummable_normCoeff_one_iff K).mpr (by simp; linarith)
  have hmaj := ArithmeticFunction.LSeriesSummable_mul hZ hZ
  rw [← normCoeff_convolution] at hmaj
  refine Summable.of_norm_bounded hmaj.norm fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn,
    Complex.norm_intCast, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re,
    Real.rpow_sub hn', div_div_eq_mul_div, ← Real.sqrt_eq_rpow, mul_comm _ √_]
  exact div_le_div_of_nonneg_right (W.abs_LFunction_apply_le n) (by positivity)

/-- The abscissa of absolute convergence of the $`L`-series of a Weierstrass curve over a number
field is at most $`3/2`. -/
theorem abscissaOfAbsConv_LFunction_le :
    LSeries.abscissaOfAbsConv (fun n ↦ (W.LFunction n : ℂ)) ≤ 3 / 2 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy ↦
    W.LSeriesSummable_LFunction (by rw [Complex.ofReal_re]; exact_mod_cast hy)

/-- *The coefficient bound over $`\mathbb{Q}`*: $`|a_n(E)| \le d(n) \sqrt{n}`, where $`d(n)` is the
number of divisors of {lean}`n`. This is {name}`abs_LFunction_apply_le` over $`\mathbb{Q}`, where
every positive integer is the norm of exactly one ideal. -/
theorem abs_LFunction_apply_le_card_divisors_mul_sqrt (E : WeierstrassCurve ℚ) (n : ℕ) :
    |(E.LFunction n : ℝ)| ≤ n.divisors.card * √n := by
  have h := E.abs_LFunction_apply_le n
  -- over `ℚ` the ideal counting function is `1` at every positive integer
  have hone (x : ℕ × ℕ) (hx : x ∈ n.divisorsAntidiagonal) :
      normCoeff ℚ 1 x.1 * normCoeff ℚ 1 x.2 = 1 := by
    rw [normCoeff_one_rat_apply (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal
      hx)), normCoeff_one_rat_apply (Nat.pos_of_mem_divisors
      (Nat.snd_mem_divisors_of_mem_antidiagonal hx)), mul_one]
  rw [normCoeff_convolution, ArithmeticFunction.mul_apply, Finset.sum_congr rfl hone] at h
  rw [mul_comm]
  simpa [← Nat.map_div_right_divisors] using h

end NumberField

end WeierstrassCurve
