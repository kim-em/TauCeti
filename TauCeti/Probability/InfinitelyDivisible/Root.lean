/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import TauCeti.Probability.Distributions.CompoundPoisson.InfinitelyDivisible
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Roots of infinitely divisible laws and the compound Poisson approximation

Let $`\mu` be an infinitely divisible law on $`\mathbb{R}` with distinguished logarithm
$`\psi = \operatorname{distLog}(\operatorname{charFun}(\mu))`. A probability $`n`-th root $`\nu` of
$`\mu`, $`n \ge 1`, has characteristic function $`\exp (\psi / n)`
({name}`TauCeti.IsInfinitelyDivisible.charFun_root`), so it is unique. If $`\nu n` is the $`n`-th
root of $`\mu` for every $`n \ge 1`, then $`n (\varphi_{\nu n}(t) - 1) = n (e^{\psi(t)/n} - 1)`
tends to $`\psi(t)`, and $`\exp (n (\varphi_{\nu n}(t) - 1))` tends to $`\varphi_{\mu}(t)`. The
latter is the characteristic function of the compound Poisson law with rate $`n` and jump law
$`\nu n`, that is, with jump measure $`n \cdot \nu n`, and Lévy's continuity theorem makes $`\mu`
the weak limit of these compound Poisson laws.

## Main results

* {forward}`TauCeti.IsInfinitelyDivisible.eq_of_iidSumLaw_eq`: an infinitely divisible law on
  $`\mathbb{R}` has at most one probability $`n`-th root, for every $`n \ge 1`.
* {forward}`TauCeti.IsInfinitelyDivisible.tendstoLocallyUniformly_mul_charFun_root_sub_one`: for the
  roots $`\nu n` of $`\mu`,
  $`n (\varphi_{\nu n} - 1) \to \operatorname{distLog}(\operatorname{charFun}(\mu))` locally
  uniformly.
* {forward}`TauCeti.IsInfinitelyDivisible.tendsto_mul_charFun_root_sub_one`: in particular
  $`n (\varphi_{\nu n}(t) - 1) \to \operatorname{distLog}(\operatorname{charFun}(\mu))(t)` for every
  $`t`.
* {forward}`TauCeti.IsInfinitelyDivisible.tendsto_exp_charFun_root`: for the roots $`\nu n` of
  $`\mu`, $`\exp (n (\varphi_{\nu n}(t) - 1)) \to \varphi_{\mu}(t)`.
* {forward}`TauCeti.IsInfinitelyDivisible.tendsto_compoundPoissonMeasure_root`: an infinitely
  divisible law on $`\mathbb{R}` is the weak limit of the compound Poisson laws with rate $`n` and
  jump law its $`n`-th root.

## References

* A. Klenke, _Probability Theory: A Comprehensive Course_, 3rd ed., Universitext, Springer,
  2020, Theorems 16.5 and 16.6, p. 370.
* O. Kallenberg, _Foundations of Modern Probability_, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, Corollary 7.4, p. 150.

The limits are the route of
[CKMA/Probability/InfinitelyDivisible/CharRoot.lean](https://github.com/bjbraams/lean-CKMA/blob/HEAD/CKMA/Probability/InfinitelyDivisible/CharRoot.lean)
(its lemma giving the characteristic function of the $`n`-th root) and
[CKMA/Probability/InfinitelyDivisible/Existence.lean](https://github.com/bjbraams/lean-CKMA/blob/HEAD/CKMA/Probability/InfinitelyDivisible/Existence.lean)
(its lemma on the limit of $`n (\varphi_{\mu^{1/n}}(t) - 1)`) of B. Braams,
[lean-CKMA](https://github.com/bjbraams/lean-CKMA), {url}`https://github.com/bjbraams/lean-CKMA`,
which works with convolution powers and its own logarithm of the characteristic function.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Complex

open scoped NNReal

namespace TauCeti

open Probability

/-- *Uniqueness of roots.* An infinitely divisible law on $`\mathbb{R}` has at most one probability
{lean}`n`-th root for every $`n \ge 1`. -/
theorem IsInfinitelyDivisible.eq_of_iidSumLaw_eq {μ ν ν' : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] {n : ℕ}
    (hn : 0 < n) (hν : iidSumLaw ν n = μ) (hν' : iidSumLaw ν' n = μ) : ν = ν' :=
  Measure.ext_of_charFun <| funext fun t ↦ by
    rw [hμ.charFun_root hn hν, hμ.charFun_root hn hν']

/-- If the probability law $`\nu n` on $`\mathbb{R}` is an $`n`-th root of {lean}`μ` for every
$`n \ge 1`, then $`n (\varphi_{\nu n} - 1)` tends to the distinguished logarithm of $`\varphi_{\mu}`
locally uniformly. -/
theorem IsInfinitelyDivisible.tendstoLocallyUniformly_mul_charFun_root_sub_one {μ : Measure ℝ}
    {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, 0 < n → iidSumLaw (ν n) n = μ) :
    TendstoLocallyUniformly (fun (n : ℕ) (t : ℝ) ↦ n * (charFun (ν n) t - 1))
      (distLog (charFun μ)) atTop := by
  have hμ := isInfinitelyDivisible_of_forall_iidSumLaw_eq hν
  have := hμ.isProbabilityMeasure
  set ψ := distLog (charFun μ)
  have hψ : Continuous ψ :=
    continuous_distLog continuous_charFun_of_opensMeasurableSpace (by simp) hμ.charFun_ne_zero
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- With `w = ψ / n`, the error is `n ‖e^w - 1 - w‖ ≤ n ‖w‖² ≤ M² / n` once `‖w‖ ≤ 1`.
  filter_upwards [eventually_gt_atTop ⌈max M 0⌉₊, eventually_gt_atTop ⌈max M 0 ^ 2 / ε⌉₊]
    with n hn1 hn2 x hx
  have hN : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hn1
  rw [hμ.charFun_root (by exact_mod_cast hN) (hν n (by exact_mod_cast hN)), dist_eq_norm,
    show ψ x - n * (cexp (ψ x / n) - 1) = -(n * (cexp (ψ x / n) - 1 - ψ x / n)) by
      field_simp [(by exact_mod_cast hN.ne' : (n : ℂ) ≠ 0)]; ring,
    norm_neg, norm_mul, Complex.norm_natCast]
  have hψx : ‖ψ x‖ ≤ max M 0 := (hM x hx).trans (le_max_left _ _)
  have hw : ‖ψ x / n‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hN]
    exact hψx.trans (Nat.lt_of_ceil_lt hn1).le
  calc (n : ℝ) * ‖cexp (ψ x / n) - 1 - ψ x / n‖ ≤ n * ‖ψ x / n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (norm_exp_sub_one_sub_id_le hw) hN.le
    _ = ‖ψ x‖ ^ 2 / n := by
        rw [norm_div, Complex.norm_natCast]
        field_simp
    _ ≤ max M 0 ^ 2 / n := by gcongr
    _ < ε := by
        rw [div_lt_iff₀ hN, mul_comm]
        exact (div_lt_iff₀ hε).1 (Nat.lt_of_ceil_lt hn2)

/-- If the probability law $`\nu n` on $`\mathbb{R}` is an $`n`-th root of {lean}`μ` for every
$`n \ge 1`, so that {lean}`μ` is infinitely divisible, then $`n (\varphi_{\nu n}(t) - 1)` tends to
the distinguished logarithm of $`\varphi_{\mu}` at {lean}`t`. -/
theorem IsInfinitelyDivisible.tendsto_mul_charFun_root_sub_one {μ : Measure ℝ}
    {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, 0 < n → iidSumLaw (ν n) n = μ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ n * (charFun (ν n) t - 1)) atTop (𝓝 (distLog (charFun μ) t)) :=
  (tendstoLocallyUniformly_mul_charFun_root_sub_one hν).tendsto_at t

/-- *Compound Poisson approximation.* If the probability law $`\nu n` on $`\mathbb{R}` is an $`n`-th
root of {lean}`μ` for every $`n \ge 1`, so that {lean}`μ` is infinitely divisible, then
$`\exp (n (\varphi_{\nu n}(t) - 1))` tends to $`\varphi_{\mu}(t)`. -/
theorem IsInfinitelyDivisible.tendsto_exp_charFun_root {μ : Measure ℝ}
    {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, 0 < n → iidSumLaw (ν n) n = μ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ cexp (n * (charFun (ν n) t - 1))) atTop (𝓝 (charFun μ t)) := by
  have hμ := isInfinitelyDivisible_of_forall_iidSumLaw_eq hν
  have := hμ.isProbabilityMeasure
  rw [← cexp_distLog continuous_charFun_of_opensMeasurableSpace (by simp) hμ.charFun_ne_zero t]
  exact (tendsto_mul_charFun_root_sub_one hν t).cexp

/-- *Compound Poisson approximation of laws.* If the probability law $`\nu n` on $`\mathbb{R}` is an
$`n`-th root of {lean}`μ` for every $`n \ge 1`, so that {lean}`μ` is infinitely divisible, then
{lean}`μ` is the weak limit of the compound Poisson laws with rate $`n` and jump law $`\nu n`, that
is, with jump measure $`n \cdot \nu n`. -/
theorem IsInfinitelyDivisible.tendsto_compoundPoissonMeasure_root {μ : ProbabilityMeasure ℝ}
    {ν : ℕ → ProbabilityMeasure ℝ} (hν : ∀ n, 0 < n → iidSumLaw (ν n : Measure ℝ) n = μ) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨compoundPoissonMeasure n (ν n : Measure ℝ), inferInstance⟩) atTop (𝓝 μ) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
  simpa only [ProbabilityMeasure.coe_mk, charFun_compoundPoissonMeasure, NNReal.coe_natCast,
    ofReal_natCast] using tendsto_exp_charFun_root hν t

end TauCeti
