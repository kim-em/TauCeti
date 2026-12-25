/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.DirichletDensity

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The higher prime powers in the logarithm of the Dedekind Euler product

Taking logarithms in the Euler product
$`\zeta_K(s) = \prod_{\mathfrak{p}} (1 - N(\mathfrak{p})^{-s})^{-1}` turns it into the double sum
$`\sum_{\mathfrak{p}} \sum_{m \ge 1} N(\mathfrak{p})^{-m s} / m`, whose $`m = 1` part is the prime
Dirichlet series {name}`NumberField.Set.primeIdealZetaSum` applied to {name}`Set.univ` and $`s`.
This file bounds everything else: the $`m \ge 2` part, equivalently the difference
$`\sum_{\mathfrak{p}} (-\log (1 - N(\mathfrak{p})^{-s}) - N(\mathfrak{p})^{-s})`, is nonnegative and
at most $`2 [K : \mathbb{Q}]`.

The bound is uniform on all of $`s \ge 1`, endpoint included, and that endpoint is the whole point:
at $`s = 1` the Euler-factor logarithm sum and the prime Dirichlet series each diverge, while
their termwise difference still converges, because discarding the linear term of
$`-\log (1 - x)` replaces the exponent $`-s` by the exponent $`-2 s`, and $`2 s \ge 2` already
converges.

Two elementary inputs carry the argument.

* A height-one prime $`\mathfrak{p}` has $`N(\mathfrak{p}) \ge 2`, so
  $`N(\mathfrak{p})^{-s} \le 1 / 2` for $`s \ge 1` and the denominator $`1 - N(\mathfrak{p})^{-s}`
  is bounded below by $`1 / 2`; the termwise difference is therefore at most
  $`N(\mathfrak{p})^{-2}`.
* $`N(\mathfrak{p})` is at least the rational prime below $`\mathfrak{p}` and at most
  $`[K : \mathbb{Q}]` primes lie over one rational prime, so
  $`\sum_{\mathfrak{p}} N(\mathfrak{p})^{-2} \le [K : \mathbb{Q}] \le 2 [K : \mathbb{Q}]`. That
  bound is not proved again here: it is the imported {name}`TauCeti.tsum_absNorm_rpow_neg_two_le`.

## Main results

* {forward}`TauCeti.summable_neg_log_one_sub_sub_absNorm_rpow`: the termwise difference between the
  Euler-factor logarithm and the prime Dirichlet term is summable for every $`s > 1 / 2`.
* {forward}`TauCeti.tsum_neg_log_one_sub_sub_absNorm_rpow_nonneg`: termwise nonnegativity for
  $`s > 0` yields a nonnegative {name}`tsum` (and for $`s \le 0` the {name}`tsum` is $`0`);
  convergence is supplied separately for $`s > 1 / 2`.
* {forward}`TauCeti.tsum_neg_log_one_sub_sub_absNorm_rpow_le`: it is at most $`2 [K : \mathbb{Q}]`
  for every $`s \ge 1`; together the two bound the sum in $`[0, 2 [K : \mathbb{Q}]]` on $`s \ge 1`.
* {forward}`TauCeti.tendsto_tsum_neg_log_one_sub_sub_absNorm_rpow`: as $`s \to 1^+` the sum tends to
  its value at $`s = 1`, by dominated convergence against
  $`\sum_{\mathfrak{p}} N(\mathfrak{p})^{-2}`.
* {forward}`TauCeti.abs_tsum_neg_log_one_sub_sub_primeIdealZetaSum_le`: for $`s > 1`, where the two
  sums converge separately, the sum of the Euler-factor logarithms differs from
  {name}`NumberField.Set.primeIdealZetaSum` applied to {name}`Set.univ` and $`s` by at most
  $`2 [K : \mathbb{Q}]`.

## Implementation notes

The constant is explicit rather than existentially quantified, and the upper bound's hypothesis
is the closed condition $`1 \le s` rather than a neighbourhood of $`1`: both are free here, and a
consumer that wants an eventual statement near $`s = 1` gets it by weakening, whereas the
converse costs work.

The two halves carry different hypotheses on purpose. The {name}`tsum` is nonnegative for every real
$`s`, with no hypothesis: for $`0 < s` the terms are termwise nonnegative, since
$`N(\mathfrak{p})^{-s} < 1`, and for $`s \le 0` the family is not summable, so the {name}`tsum` is
$`0` by convention. The uniform upper bound uses $`N(\mathfrak{p})^{-s} \le 1 / 2`. No uniform bound
can persist as $`s \downarrow 1 / 2`, where the dominating prime series approaches its convergence
endpoint.

The one-variable estimate behind the termwise bound is not proved again: it is Mathlib's
{name (scope := "Mathlib.Analysis.SpecialFunctions.Complex.LogBounds")}`Complex.norm_log_one_sub_inv_sub_self_le`
read along the reals, which is where the factor $`2` in the denominator below comes from.

Convergence of $`\sum_{\mathfrak{p}} N(\mathfrak{p})^{-s}` over all height-one primes for $`1 < s`
is not proved again either: it is {name}`TauCeti.summable_absNorm_rpow_primes_of_one_lt`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §13.
* J.-P. Serre, _A Course in Arithmetic_, Chapter VI, §3.
* C. Birkbeck and R. Brasca, [CebotarevDensity/Density.lean][Density] in
  [CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density), Apache-2.0,
  commit [8575c9df1ae0a61120ab5c964c7911414254bec7][chebotarevdensity-8575c9d], declarations
  the source's higher-tail boundedness lemma for the prime ideal zeta sum and
  {name (full := Real.neg_log_one_sub_sub_le)}`neg_log_one_sub_sub_le`.

[Density]: https://github.com/CBirkbeck/chebotarev-density/blob/8575c9df1ae0a61120ab5c964c7911414254bec7/CebotarevDensity/Density.lean
[chebotarevdensity-8575c9d]: https://github.com/CBirkbeck/chebotarev-density/tree/8575c9df1ae0a61120ab5c964c7911414254bec7
-/

public section

open Filter IsDedekindDomain NumberField
open scoped NumberField Topology

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-! ### The prime-power tail -/

/-- *The prime-power tail is summable.* The termwise difference between the Euler-factor logarithm
$`-\log (1 - N(\mathfrak{p})^{-s})` and the prime Dirichlet term $`N(\mathfrak{p})^{-s}` is summable
for every $`s > 1 / 2`; at $`s = 1` this remains summable although either of the two families from
which it is built is not. -/
theorem summable_neg_log_one_sub_sub_absNorm_rpow {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) := by
  have hs0 : 0 < s := by linarith
  have hs2 : 1 < 2 * s := by linarith
  have hsum := (summable_absNorm_rpow_primes_of_one_lt (K := K) hs2).mul_left
    ((2 * (1 - (2 : ℝ) ^ (-s)))⁻¹)
  refine hsum.of_nonneg_of_le
    (fun 𝔭 ↦ Real.neg_log_one_sub_rpow_sub_nonneg
      (one_lt_two.trans_le (two_le_absNorm_asIdeal_real 𝔭)) hs0) ?_
  intro 𝔭
  simpa only [div_eq_mul_inv, mul_comm] using
    Real.neg_log_one_sub_rpow_sub_le_div (two_le_absNorm_asIdeal_real 𝔭) hs0

/-- *The prime-power tail has nonnegative sum.* For $`s > 0` the terms are nonnegative, so the
{name}`tsum` is nonnegative. This statement does not assert summability, which is supplied by
{name}`TauCeti.summable_neg_log_one_sub_sub_absNorm_rpow` for $`s > 1 / 2`. For $`s \le 0` the terms
are bounded above by $`-1` off a finite set of primes, so the family is not summable and the
{name}`tsum` is $`0`. -/
theorem tsum_neg_log_one_sub_sub_absNorm_rpow_nonneg {s : ℝ} :
    0 ≤ ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (-Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) := by
  rcases lt_or_ge 0 s with hs | hs
  · exact tsum_nonneg fun 𝔭 ↦ Real.neg_log_one_sub_rpow_sub_nonneg
      (one_lt_two.trans_le (two_le_absNorm_asIdeal_real 𝔭)) hs
  rw [tsum_eq_zero_of_not_summable]
  intro hsum
  -- Off the primes of norm at most `B`, every term is at most `-1`.
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ 𝔭 : HeightOneSpectrum (𝓞 K), B < Ideal.absNorm 𝔭.asIdeal →
      -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤ -1 := by
    rcases hs.eq_or_lt with rfl | hlt
    · exact ⟨0, fun 𝔭 _ ↦ by simp⟩
    · refine ⟨⌈(2 : ℝ) ^ (-s)⁻¹⌉₊, fun 𝔭 hlt' ↦ ?_⟩
      have hN : (2 : ℝ) ^ (-s)⁻¹ ≤ Ideal.absNorm 𝔭.asIdeal :=
        (Nat.le_ceil _).trans (by exact_mod_cast hlt'.le)
      have hy : 2 ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) :=
        (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (neg_pos.mpr hlt)).mp hN
      have hlog : 0 ≤ Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) := by
        rw [← neg_sub, Real.log_neg_eq_log]
        exact Real.log_nonneg (by linarith)
      linarith
  have hfin := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) B)
  have hlim := hsum.tendsto_cofinite_zero
  obtain ⟨𝔭, h1, h2⟩ := ((hlim.eventually (Metric.ball_mem_nhds 0 one_pos)).and
    (hfin.eventually_cofinite_notMem)).exists
  have := hB 𝔭 (by simpa using h2)
  rw [Real.dist_eq, sub_zero, abs_lt] at h1
  linarith [h1.1]

/-- *The prime-power tail is bounded uniformly on $`s \ge 1`.* The constant $`2 [K : \mathbb{Q}]`
does not depend on {lean}`s`, so this survives the passage to the limit $`s \to 1^+` that the
Dirichlet-density normalization needs. -/
theorem tsum_neg_log_one_sub_sub_absNorm_rpow_le {s : ℝ} (hs : 1 ≤ s) :
    ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (-Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) ≤ 2 * Module.finrank ℚ K :=
  ((summable_neg_log_one_sub_sub_absNorm_rpow (K := K)
      ((by norm_num : (1 / 2 : ℝ) < 1).trans_le hs)).tsum_le_tsum
    (fun 𝔭 ↦ Real.neg_log_one_sub_rpow_sub_le (two_le_absNorm_asIdeal_real 𝔭) hs)
    (summable_absNorm_rpow_primes_of_one_lt one_lt_two)).trans
    (tsum_absNorm_rpow_neg_two_le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two))

/-- *The prime-power tail is continuous at $`s = 1` from the right.* As $`s \to 1^+`, the sum
$`\sum_{\mathfrak{p}} (-\log (1 - N(\mathfrak{p})^{-s}) - N(\mathfrak{p})^{-s})` tends to its value
at $`s = 1`, by dominated convergence against $`\sum_{\mathfrak{p}} N(\mathfrak{p})^{-2}`. -/
theorem tendsto_tsum_neg_log_one_sub_sub_absNorm_rpow :
    Tendsto (fun s : ℝ ↦ ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        (-Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
          (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s))) (𝓝[>] 1)
      (𝓝 (∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        (-Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ)⁻¹) - (Ideal.absNorm 𝔭.asIdeal : ℝ)⁻¹))) := by
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun 𝔭 ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(2 : ℝ)))
    (summable_absNorm_rpow_primes_of_one_lt one_lt_two) (fun 𝔭 ↦ ?_) ?_
  · have h2 := two_le_absNorm_asIdeal_real 𝔭
    have hN : (Ideal.absNorm 𝔭.asIdeal : ℝ) ≠ 0 := (zero_lt_two.trans_le h2).ne'
    have hpos : 1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(1 : ℝ)) ≠ 0 := by
      rw [Real.rpow_neg_one]
      exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_two.trans_le h2))).ne'
    have hr : ContinuousAt (fun s : ℝ ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) 1 :=
      (Real.continuousAt_const_rpow hN).comp continuousAt_neg
    have hc : ContinuousAt (fun s : ℝ ↦ -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) 1 :=
      ((continuousAt_const.sub hr).log hpos).neg.sub hr
    simpa only [Real.rpow_neg_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s) 𝔭
    rw [Real.norm_of_nonneg (Real.neg_log_one_sub_rpow_sub_nonneg
      (one_lt_two.trans_le (two_le_absNorm_asIdeal_real 𝔭)) (zero_lt_one.trans hs))]
    exact Real.neg_log_one_sub_rpow_sub_le (two_le_absNorm_asIdeal_real 𝔭) hs.le

/-- *The Euler-factor logarithms sum to the prime Dirichlet series up to $`O(1)`.* For $`s > 1`,
where both series converge, $`\sum_{\mathfrak{p}} -\log (1 - N(\mathfrak{p})^{-s})` differs from
{name}`NumberField.Set.primeIdealZetaSum` applied to {name}`Set.univ` and $`s` by at most the
constant $`2 [K : \mathbb{Q}]`.

The absolute value is here so that the statement can be used directly as an $`O(1)` estimate; the
difference is in fact nonnegative — see
{name}`TauCeti.tsum_neg_log_one_sub_sub_absNorm_rpow_nonneg`. -/
theorem abs_tsum_neg_log_one_sub_sub_primeIdealZetaSum_le {s : ℝ} (hs : 1 < s) :
    |(∑' 𝔭 : HeightOneSpectrum (𝓞 K), -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s))) -
      NumberField.Set.primeIdealZetaSum
        (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s| ≤ 2 * Module.finrank ℚ K := by
  have hsumP := TauCeti.summable_absNorm_rpow_primes_of_one_lt (K := K) hs
  have hsumL : Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) := by
    simpa using (TauCeti.summable_neg_log_one_sub_sub_absNorm_rpow (K := K)
      ((by norm_num : (1 / 2 : ℝ) < 1).trans hs)).add hsumP
  -- Both series converge separately, so their difference is the sum of the prime-power tail.
  rw [NumberField.Set.primeIdealZetaSum_def, tsum_univ fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s), ← hsumL.tsum_sub hsumP,
    abs_of_nonneg TauCeti.tsum_neg_log_one_sub_sub_absNorm_rpow_nonneg]
  exact TauCeti.tsum_neg_log_one_sub_sub_absNorm_rpow_le hs.le

end TauCeti
