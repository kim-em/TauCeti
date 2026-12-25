/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import scripts.DocRoles

set_option doc.verso true

/-!
# The real Euler product of the Dedekind zeta function in exponential form

For real $`s > 1`, every local ratio $`x = N(\mathfrak{p})^{-s}` of a height-one prime lies in
$`(0, 1/2]`, because $`N(\mathfrak{p}) \ge 2`. The principal logarithm of each Euler factor is then
the real number $`-\log (1 - x)`, and the exponential form
{name}`TauCeti.MultiplicativeIdealWeight.exp_tsum_neg_log_one_sub_eq_LSeries` of the Euler product,
specialized to the trivial weight, becomes a statement about real numbers: $`\zeta_K(s)` is the
exponential of the convergent real sum $`\sum_{\mathfrak{p}} -\log (1 - N(\mathfrak{p})^{-s})`. In
particular $`\zeta_K(s)` is a positive real number, and that sum is its real logarithm.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.absNorm_rpow_neg_le_half`:
  $`N(\mathfrak{p})^{-s} \le 1/2` for $`1 \le s`.
* {forward}`TauCeti.summable_neg_log_one_sub_absNorm_rpow`:
  $`\sum_{\mathfrak{p}} -\log (1 - N(\mathfrak{p})^{-s})` converges for $`1 < s`.
* {forward}`TauCeti.dedekindZeta_ofReal_eq_exp_tsum_neg_log_one_sub`: for real $`s > 1`,
  $`\zeta_K(s)` is the exponential of that real sum.
* {forward}`TauCeti.dedekindZeta_re_eq_exp` and {forward}`TauCeti.dedekindZeta_re_pos`: the same for
  the real part, which is therefore positive.
* {forward}`TauCeti.log_dedekindZeta_re_eq_tsum_neg_log_one_sub`: that real sum is the real
  logarithm of $`\zeta_K(s)`.
* {forward}`TauCeti.finprod_one_sub_inv_absNorm_inv_eq_exp_primeSummatory`: the finite Euler product
  $`\prod_{N(\mathfrak{p}) \le x} (1 - N(\mathfrak{p})^{-1})^{-1}` equals
  $`\exp (\sum_{N(\mathfrak{p}) \le x} -\log (1 - N(\mathfrak{p})^{-1}))`.

## References

* The real logarithmic identity also appears, under the same name, in the Birkbeck–Brasca Chebotarev
  density project, {url}`https://github.com/CBirkbeck/chebotarev-density` (Apache-2.0), commit
  [8575c9df1ae0a61120ab5c964c7911414254bec7][chebotarevdensity-8575c9d], file
  [CebotarevDensity/Density.lean][Density], where it is proved from
  {name (scope := "Mathlib.Analysis.SpecialFunctions.Log.Summable")}`Real.hasProd_of_hasSum_log` and
  the product formula. It is derived here instead from TauCeti's exponential Euler product
  {name}`TauCeti.MultiplicativeIdealWeight.exp_tsum_neg_log_one_sub_eq_LSeries`.

[chebotarevdensity-8575c9d]: https://github.com/CBirkbeck/chebotarev-density/tree/8575c9df1ae0a61120ab5c964c7911414254bec7
[Density]: https://github.com/CBirkbeck/chebotarev-density/blob/8575c9df1ae0a61120ab5c964c7911414254bec7/CebotarevDensity/Density.lean
-/

public section

open IsDedekindDomain NumberField

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- For $`1 \le s`, the local ratio $`N(\mathfrak{p})^{-s}` of a height-one prime is at most $`1/2`,
because $`N(\mathfrak{p}) \ge 2`. -/
theorem absNorm_rpow_neg_le_half (P : HeightOneSpectrum (𝓞 K)) {s : ℝ} (hs : 1 ≤ s) :
    (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤ 1 / 2 :=
  Real.rpow_neg_le_half (TauCeti.two_le_absNorm_asIdeal_real P) hs

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- For $`1 < s`, the real logarithms $`-\log (1 - N(\mathfrak{p})^{-s})` of the Euler factors of
the Dedekind zeta function are summable over the height-one primes. -/
theorem summable_neg_log_one_sub_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun P : HeightOneSpectrum (𝓞 K) ↦
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) := by
  refine ((summable_absNorm_rpow_primes_of_one_lt hs).mul_left 2).of_nonneg_of_le
    (fun P ↦ (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans (by
      have hpos : 0 < 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
        linarith [P.absNorm_rpow_neg_le_half hs.le]
      linarith [Real.log_le_sub_one_of_pos hpos]))
    fun P ↦ Real.neg_log_one_sub_le_two_mul (by positivity) (P.absNorm_rpow_neg_le_half hs.le)

/-- *The real Euler product of the Dedekind zeta function in exponential form.* For real $`s > 1`,
$`\zeta_K(s)` is the exponential of the convergent real sum
$`\sum_{\mathfrak{p}} -\log (1 - N(\mathfrak{p})^{-s})` over the height-one primes of {lean}`𝓞 K`.
In particular $`\zeta_K(s)` is a positive real number, and that sum is its real logarithm.

This is {name}`TauCeti.MultiplicativeIdealWeight.exp_tsum_neg_log_one_sub_eq_LSeries` for the
trivial weight, with each principal logarithm identified with a real one. -/
theorem dedekindZeta_ofReal_eq_exp_tsum_neg_log_one_sub {s : ℝ} (hs : 1 < s) :
    dedekindZeta K s = (Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))) : ℂ) := by
  have hsum : Summable
      (idealTerm K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction (s : ℂ)) := by
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one]
    exact summable_idealTerm_one_iff.mpr (by simpa using hs)
  rw [dedekindZeta_eq_LSeries_normCoeff_one,
    ← MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
    ← MultiplicativeIdealWeight.exp_tsum_neg_log_one_sub_eq_LSeries _ hsum, Complex.ofReal_exp,
    Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun P ↦ ?_
  have hpos : 0 ≤ 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
    linarith [P.absNorm_rpow_neg_le_half hs.le]
  rw [Complex.ofReal_neg, Complex.ofReal_log hpos, MultiplicativeIdealWeight.one_apply,
    ite_eq_right P.ne_bot]
  push_cast [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  rw [Complex.cpow_neg, one_div]

/-- For real $`s > 1`, the real part of $`\zeta_K(s)` is the exponential of
$`\sum_{\mathfrak{p}} -\log (1 - N(\mathfrak{p})^{-s})`.
-/
theorem dedekindZeta_re_eq_exp {s : ℝ} (hs : 1 < s) :
    (dedekindZeta K s).re = Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))) := by
  rw [dedekindZeta_ofReal_eq_exp_tsum_neg_log_one_sub hs, Complex.ofReal_re]

/-- *The real logarithm of the Dedekind zeta function.* For real $`s > 1`, the real logarithm of
$`\zeta_K(s)` is the convergent sum $`\sum_{\mathfrak{p}} -\log (1 - N(\mathfrak{p})^{-s})` over the
height-one primes of {lean}`𝓞 K`.
-/
theorem log_dedekindZeta_re_eq_tsum_neg_log_one_sub {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K s).re = ∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) := by
  rw [dedekindZeta_re_eq_exp hs, Real.log_exp]

/-- For real $`s > 1`, the real part of $`\zeta_K(s)` is positive. -/
theorem dedekindZeta_re_pos {s : ℝ} (hs : 1 < s) : 0 < (dedekindZeta K s).re := by
  rw [dedekindZeta_re_eq_exp hs]
  exact Real.exp_pos _

/-- The finite Euler product up to {lean}`x` is the exponential of the summatory function of
$`-\log (1 - N(\mathfrak{p})^{-1})`. -/
theorem finprod_one_sub_inv_absNorm_inv_eq_exp_primeSummatory (x : ℝ) :
    (∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 K),
      if (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x then (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ)⁻¹)⁻¹
      else 1) = Real.exp (primeSummatory K
        (fun v ↦ -Real.log (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹)) x) := by
  rw [finprod_ite_le_eq_prod_normLE, primeSummatory_apply, Real.exp_sum]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have h1 : 0 < 1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (one_lt_two.trans_le (two_le_absNorm_asIdeal_real v)))
  rw [Real.exp_neg, Real.exp_log h1]

end TauCeti
