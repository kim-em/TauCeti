/-
Copyright (c) 2026 The Tau Ceti contributors and Zixiao Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Zixiao Wang, Rajarshi Mukherjee
-/
module

public import TauCeti.Statistics.Experiments.Density
public import TauCeti.Statistics.Experiments.Tests
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.Statistics.Testing.Threshold
import scripts.DocRoles

set_option doc.verso true

/-!
# The Neyman–Pearson lemma

For testing a simple null hypothesis $`P_0` against a simple alternative $`P_1` dominated by a
common measure $`\mu` with densities $`f_0` and $`f_1`, a Neyman–Pearson test rejects when
$`f_1 > k f_0`, accepts when $`f_1 < k f_0`, and randomizes on the boundary $`\{f_1 = k f_0\}` to
achieve a prescribed size $`\alpha \in (0, 1]`. Such a test exists for a probability null $`P_0` and
finite alternative $`P_1`, and maximizes power among all tests of level $`\alpha`; conversely, for
finite measures $`P_0` and $`P_1`, any level-$`\alpha` test at least as powerful as a Neyman–Pearson
test must agree $`\mu`-almost everywhere with it off $`\{f_1 = k f_0\}`, and must have size
$`\alpha` unless its power under $`P_1` equals $`P_1(\operatorname{univ})` ($`1` when $`P_1` is a
probability measure).

More generally, with $`\mu`-integrable objective $`f_0` and constraint functions $`f_i` and signed
multipliers $`k_i`, any test $`\varphi` rejecting on $`\{f_0 > \sum k_i f_i\}` and accepting on
$`\{f_0 < \sum k_i f_i\}` maximizes $`\int \psi f_0 \, d\mu` among tests $`\psi` satisfying
$`\sum k_i \int \psi f_i \, d\mu \le \sum k_i \int \varphi f_i \, d\mu`.

In the Bayes / sum-of-errors formulation without a separate reference measure $`\mu`, for two finite
measures $`P` and $`Q`, error weight $`t > 0`, and boundary randomization $`\eta \in [0, 1]`, the
likelihood ratio {forward_lean}`TauCeti.NeymanPearson.npLikelihoodRatio P Q` is taken with respect
to $`P + Q`, and {forward_lean}`TauCeti.NeymanPearson.npTest P Q t η` minimizes the weighted sum of
Type I and Type II errors
$`\operatorname{npSumError}(P, Q, t, T) = \int T \, dP + t \int (1 - T) \, dQ` over
$`\{T \mid \operatorname{IsStatisticalTest}(T)\}`.

## Main definitions

* {forward_lean}`TauCeti.ratioThresholdTest f₀ f₁ k γ`: the ratio threshold test rejecting where
  $`f_0 x = 0` or $`f_1 x / f_0 x > k`, randomizing with $`\gamma` where $`f_1 x / f_0 x = k` (with
  $`f_0 x \ne 0`), and accepting otherwise.
* {forward_lean}`TauCeti.NeymanPearson.npLikelihoodRatio P Q`: the ratio
  $`(dQ / d(P + Q)) / (dP / d(P + Q))`.
* {forward_lean}`TauCeti.NeymanPearson.npTest P Q t η`: specialization of
  {forward (full := TauCeti.ratioThresholdTest)}`ratioThresholdTest` to the real Radon–Nikodym
  derivatives of $`P` and $`Q` with respect to $`P + Q` at threshold $`t^{-1}`.
* {forward_lean}`TauCeti.NeymanPearson.npSumError P Q t T`: the weighted sum of errors
  $`\int T \, dP + t \int (1 - T) \, dQ`.

## Main results

* {forward}`TauCeti.isStatisticalTest_ratioThresholdTest`,
  {forward}`TauCeti.ratioThresholdTest_threshold`:
  {forward (full := TauCeti.ratioThresholdTest)}`ratioThresholdTest` is a statistical test
  satisfying the Neyman–Pearson threshold conditions.
* {forward}`TauCeti.sub_mul_sub_nonneg_of_lt_imp`: the pointwise Neyman–Pearson sign inequality.
* {forward}`TauCeti.integral_le_of_generalized_neyman_pearson`: the generalized Neyman–Pearson lemma
  for $`\mu`-integrable objective and constraint functions with signed multipliers.
* {forward}`TauCeti.integral_le_of_neyman_pearson`: power comparison for a supplied test satisfying
  the Neyman–Pearson threshold conditions.
* {forward}`TauCeti.exists_neyman_pearson_test`: existence and optimality of a level-$`\alpha`
  Neyman–Pearson test for $`\alpha \in (0, 1]` (probability $`P_0` and finite $`P_1`).
* {forward}`TauCeti.ae_eq_of_most_powerful`: necessity of the Neyman–Pearson form on
  $`\{f_1 \ne k f_0\}` and exact size $`\alpha` when power under $`P_1` is strictly less than
  $`P_1(\operatorname{univ})` (for finite $`P_0` and $`P_1`).
* {forward}`TauCeti.NeymanPearson.npLikelihoodRatio_ae_eq_toReal_rnDeriv`,
  {forward}`TauCeti.NeymanPearson.npLikelihoodRatio_self`: agreement of
  {forward_lean}`TauCeti.NeymanPearson.npLikelihoodRatio P Q` with
  {forward_lean}`fun x ↦ (MeasureTheory.Measure.rnDeriv Q P x).toReal` $`P`-almost everywhere for
  σ-finite $`P` and $`Q`.
* {forward}`TauCeti.NeymanPearson.npTest_def`, {forward}`TauCeti.NeymanPearson.npTest_apply`:
  unfolding lemmas for {forward (full := TauCeti.NeymanPearson.npTest)}`npTest` as a
  {forward (full := TauCeti.ratioThresholdTest)}`ratioThresholdTest` and in terms of
  {forward (full := TauCeti.NeymanPearson.npLikelihoodRatio)}`npLikelihoodRatio`.
* {forward}`TauCeti.NeymanPearson.npSumError_const`,
  {forward}`TauCeti.NeymanPearson.npSumError_zero`, {forward}`TauCeti.NeymanPearson.npSumError_one`,
  {forward}`TauCeti.NeymanPearson.npSumError_congr_ae`,
  {forward}`TauCeti.NeymanPearson.npSumError_eq_sub_integral`: evaluation,
  $`(P + Q)`-almost-everywhere congruence, and score-integral representation of the weighted sum of
  errors.
* {forward}`TauCeti.NeymanPearson.neyman_pearson`: for finite $`P` and $`Q`, $`t > 0`, and
  $`\eta \in [0, 1]`, {forward_lean}`TauCeti.NeymanPearson.npTest P Q t η` minimizes
  {forward_lean}`TauCeti.NeymanPearson.npSumError P Q t` over
  $`\{T \mid \operatorname{IsStatisticalTest}(T)\}`.

## References

* T. S. Ferguson, _Mathematical Statistics: A Decision Theoretic Approach_, Academic Press (1967),
  Neyman–Pearson Lemma (a)–(b), p. 201.
* J. Pfanzagl, _Parametric Statistical Theory_, de Gruyter (1994), Lemma 4.3.3, pp. 133–134, and
  Lemma 4.3.12, p. 135.
* M. J. Schervish, _Theory of Statistics_, Springer (1995), Theorem 3.87 (p. 175), Proposition 3.91
  (p. 178), Lemma 4.45 (p. 234), and Lemma 4.78 (p. 247).
* Y. Ingster and I. A. Suslina, _Nonparametric Goodness-of-Fit Testing under Gaussian Models_,
  Springer (2012).
* The constrained form ({forward}`TauCeti.integral_le_of_neyman_pearson`,
  {forward}`TauCeti.exists_neyman_pearson_test`, {forward}`TauCeti.ae_eq_of_most_powerful`) is
  adapted from the lean-CKSD project ({url}`https://github.com/bjbraams/lean-CKSD`), file
  [CKSD/Inference/NeymanPearson.lean](https://github.com/bjbraams/lean-CKSD/blob/main/CKSD/Inference/NeymanPearson.lean).
* The sum-of-errors formalization ({forward}`TauCeti.NeymanPearson.npLikelihoodRatio`,
  {forward}`TauCeti.NeymanPearson.npTest`, {forward}`TauCeti.NeymanPearson.npSumError`, and
  {forward}`TauCeti.NeymanPearson.neyman_pearson`) is adapted from Zixiao Wang and Rajarshi
  Mukherjee's [Mathlib PR #39791](https://github.com/leanprover-community/mathlib4/pull/39791),
  copyright (c) 2026 Zixiao Wang, licensed under Apache 2.0.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise Neyman–Pearson sign inequality: if {lean}`u` is $`1` when $`b < a` and $`0` when
$`a < b`, then $`0 \le (u - v) \cdot (a - b)` for any $`v \in [0, 1]`. -/
theorem sub_mul_sub_nonneg_of_lt_imp {u v a b : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    (hab : (b < a → u = 1) ∧ (a < b → u = 0)) : 0 ≤ (u - v) * (a - b) := by
  rcases lt_trichotomy b a with h | h | h
  · exact mul_nonneg (sub_nonneg.2 (hv₁.trans_eq (hab.1 h).symm)) (sub_pos.2 h).le
  · simp [h]
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ((hab.2 h).symm ▸ hv₀)) (sub_neg.2 h).le

/-- Integral expansion of {lean}`fun x ↦ (φ x - ψ x) * (f₀ x - ∑ i, k i * f i x)` for a test
{lean}`ψ` and a function {lean}`φ` whose products with {lean}`f₀` and the $`f_i` are integrable. -/
private lemma integral_sub_mul_sub_sum (μ : Measure X) {ι : Type*} [Fintype ι]
    {f₀ : X → ℝ} {f : ι → X → ℝ} (k : ι → ℝ) (hf₀ : Integrable f₀ μ)
    (hf : ∀ i, Integrable (f i) μ) {φ ψ : X → ℝ}
    (hφf₀ : Integrable (fun x ↦ φ x * f₀ x) μ) (hφf : ∀ i, Integrable (fun x ↦ φ x * f i x) μ)
    (hψ : IsStatisticalTest ψ) :
    ∫ x, (φ x - ψ x) * (f₀ x - ∑ i, k i * f i x) ∂μ =
      (∫ x, φ x * f₀ x ∂μ - ∫ x, ψ x * f₀ x ∂μ) -
        ∑ i, k i * (∫ x, φ x * f i x ∂μ - ∫ x, ψ x * f i x ∂μ) := by
  have hsub {g : X → ℝ} (hφg : Integrable (fun x ↦ φ x * g x) μ) (hg : Integrable g μ) :
      ∫ x, (φ x - ψ x) * g x ∂μ = ∫ x, φ x * g x ∂μ - ∫ x, ψ x * g x ∂μ := by
    simp_rw [sub_mul]
    exact integral_sub hφg (hψ.integrable_mul hg)
  have hsubi {g : X → ℝ} (hφg : Integrable (fun x ↦ φ x * g x) μ) (hg : Integrable g μ) :
      Integrable (fun x ↦ (φ x - ψ x) * g x) μ := by
    simp_rw [sub_mul]
    exact hφg.sub (hψ.integrable_mul hg)
  have hii (i : ι) : Integrable (fun x ↦ k i * ((φ x - ψ x) * f i x)) μ :=
    (hsubi (hφf i) (hf i)).const_mul (k i)
  have hrew (x : X) : (φ x - ψ x) * (f₀ x - ∑ i, k i * f i x) =
      (φ x - ψ x) * f₀ x - ∑ i, k i * ((φ x - ψ x) * f i x) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hrew]
  rw [integral_sub (hsubi hφf₀ hf₀) (integrable_finsetSum _ fun i _ ↦ hii i),
    integral_finsetSum _ fun i _ ↦ hii i, hsub hφf₀ hf₀]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, hsub (hφf i) (hf i)]

/-- For $`k \le 0`, any test satisfying the Neyman–Pearson threshold conditions agrees
{lean}`P₁`-almost everywhere with $`1`. -/
private lemma ae_eq_one_of_nonpos {P₀ P₁ μ : Measure X} {f₀ f₁ : X → ℝ}
    (h₀ : HasDensity P₀ μ f₀) (h₁ : HasDensity P₁ μ f₁) {k : ℝ} (hk : k ≤ 0) {φ : X → ℝ}
    (hnp : ∀ᵐ x ∂μ, (k * f₀ x < f₁ x → φ x = 1) ∧ (f₁ x < k * f₀ x → φ x = 0)) :
    φ =ᵐ[P₁] fun _ ↦ 1 := by
  filter_upwards [h₁.ae_pos, h₁.absolutelyContinuous h₀.ae_nonneg,
    h₁.absolutelyContinuous hnp] with x hx₁ hx₀ hxnp
  exact hxnp.1 (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hk hx₀) hx₁)

/-! # Ratio threshold tests -/

/-- Ratio threshold test rejecting when {lean}`f₀ x = 0` and delegating to
{lean}`thresholdTest (fun x ↦ f₁ x / f₀ x) k γ` otherwise. -/
def ratioThresholdTest (f₀ f₁ : X → ℝ) (k γ : ℝ) (x : X) : ℝ :=
  if f₀ x = 0 then 1 else thresholdTest (fun x ↦ f₁ x / f₀ x) k γ x

omit [MeasurableSpace X] in
/-- Unfolding lemma for {name}`TauCeti.ratioThresholdTest`. -/
theorem ratioThresholdTest_apply (f₀ f₁ : X → ℝ) (k γ : ℝ) (x : X) :
    ratioThresholdTest f₀ f₁ k γ x =
      if f₀ x = 0 then 1 else thresholdTest (fun x ↦ f₁ x / f₀ x) k γ x := (rfl)

omit [MeasurableSpace X] in
/-- Where {lean}`f₀ x = 0`, {name}`ratioThresholdTest` rejects ($`1`). -/
@[simp]
theorem ratioThresholdTest_of_eq_zero {f₀ f₁ : X → ℝ} {k γ : ℝ} {x : X} (h : f₀ x = 0) :
    ratioThresholdTest f₀ f₁ k γ x = 1 := by
  simp [ratioThresholdTest_apply, h]

omit [MeasurableSpace X] in
/-- Where the ratio {lean}`f₁ x / f₀ x` strictly exceeds {lean}`k`, {name}`ratioThresholdTest`
rejects ($`1`). -/
@[simp]
theorem ratioThresholdTest_of_lt {f₀ f₁ : X → ℝ} {k γ : ℝ} {x : X} (h : k < f₁ x / f₀ x) :
    ratioThresholdTest f₀ f₁ k γ x = 1 := by
  by_cases h0 : f₀ x = 0
  · exact ratioThresholdTest_of_eq_zero h0
  · simp [ratioThresholdTest_apply, h0, thresholdTest_of_lt (T := fun x ↦ f₁ x / f₀ x) h γ]

omit [MeasurableSpace X] in
/-- On the boundary {lean}`f₁ x / f₀ x = k` with {lean}`f₀ x ≠ 0`, {name}`ratioThresholdTest`
randomizes with weight {lean}`γ`. -/
@[simp]
theorem ratioThresholdTest_of_eq {f₀ f₁ : X → ℝ} {k γ : ℝ} {x : X} (h₀ : f₀ x ≠ 0)
    (h : f₁ x / f₀ x = k) : ratioThresholdTest f₀ f₁ k γ x = γ := by
  simp [ratioThresholdTest_apply, h₀, thresholdTest_of_eq (T := fun x ↦ f₁ x / f₀ x) h γ]

omit [MeasurableSpace X] in
/-- Below the threshold {lean}`f₁ x / f₀ x < k` with {lean}`f₀ x ≠ 0`, {name}`ratioThresholdTest`
accepts ($`0`). -/
@[simp]
theorem ratioThresholdTest_of_gt {f₀ f₁ : X → ℝ} {k γ : ℝ} {x : X} (h₀ : f₀ x ≠ 0)
    (h : f₁ x / f₀ x < k) : ratioThresholdTest f₀ f₁ k γ x = 0 := by
  simp [ratioThresholdTest_apply, h₀, thresholdTest_of_gt (T := fun x ↦ f₁ x / f₀ x) h γ]

/-- {lean}`ratioThresholdTest f₀ f₁ k γ` is measurable whenever {lean}`f₀` and {lean}`f₁` are
measurable. -/
@[fun_prop]
theorem measurable_ratioThresholdTest {f₀ f₁ : X → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (k γ : ℝ) : Measurable (ratioThresholdTest f₀ f₁ k γ) := by
  rw [funext (ratioThresholdTest_apply f₀ f₁ k γ)]
  exact Measurable.ite (hf₀ (measurableSet_singleton 0)) measurable_const
    (measurable_thresholdTest (hf₁.div hf₀) k γ)

omit [MeasurableSpace X] in
/-- For $`\gamma \in [0, 1]`, {lean}`ratioThresholdTest f₀ f₁ k γ` takes values in $`[0, 1]`. -/
theorem ratioThresholdTest_mem_Icc (f₀ f₁ : X → ℝ) (k : ℝ) {γ : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) (x : X) :
    ratioThresholdTest f₀ f₁ k γ x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : f₀ x = 0
  · simp [hx]
  · simp [ratioThresholdTest_apply, hx, thresholdTest_mem_Icc hγ x]

/-- For measurable {lean}`f₀`, {lean}`f₁` and $`\gamma \in [0, 1]`,
{lean}`ratioThresholdTest f₀ f₁ k γ` is a statistical test. -/
theorem isStatisticalTest_ratioThresholdTest {f₀ f₁ : X → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (k : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    IsStatisticalTest (ratioThresholdTest f₀ f₁ k γ) :=
  .mk (measurable_ratioThresholdTest hf₀ hf₁ k γ) (ratioThresholdTest_mem_Icc f₀ f₁ k hγ)

omit [MeasurableSpace X] in
/-- At any point where {lean}`f₀ x ≥ 0` and {lean}`f₁ x ≥ 0`, {lean}`ratioThresholdTest f₀ f₁ k γ`
satisfies the Neyman–Pearson threshold conditions comparing {lean}`f₁ x` against {lean}`k * f₀ x`.
-/
theorem ratioThresholdTest_threshold {f₀ f₁ : X → ℝ} (k γ : ℝ) {x : X}
    (hx₀ : 0 ≤ f₀ x) (hx₁ : 0 ≤ f₁ x) :
    (k * f₀ x < f₁ x → ratioThresholdTest f₀ f₁ k γ x = 1) ∧
      (f₁ x < k * f₀ x → ratioThresholdTest f₀ f₁ k γ x = 0) := by
  by_cases h0 : f₀ x = 0
  · refine ⟨fun _ ↦ ratioThresholdTest_of_eq_zero h0, fun hlt ↦ ?_⟩
    simp only [h0, mul_zero] at hlt
    exact absurd hlt hx₁.not_gt
  · have hx₀pos : 0 < f₀ x := lt_of_le_of_ne hx₀ (Ne.symm h0)
    refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
    · exact ratioThresholdTest_of_lt ((lt_div_iff₀ hx₀pos).2 hgt)
    · exact ratioThresholdTest_of_gt h0 ((div_lt_iff₀ hx₀pos).2 hlt)

/-! # The generalized and constrained Neyman–Pearson lemmas -/

/-- *Generalized Neyman–Pearson lemma.* For {lean}`μ`-integrable objective {lean}`f₀` and constraint
functions $`f_i`, if a function {lean}`φ` with every $`\varphi f_i` integrable is $`1` where
$`f_0 > \sum k_i f_i` and $`0` where $`f_0 < \sum k_i f_i` almost everywhere with respect to
{lean}`μ` (for instance a test with these rejection and acceptance regions), then
$`\int \psi f_0 \, d\mu \le \int \varphi f_0 \, d\mu` for every test {lean}`ψ` satisfying
$`\sum k_i \int \psi f_i \, d\mu \le \sum k_i \int \varphi f_i \, d\mu`. -/
theorem integral_le_of_generalized_neyman_pearson {ι : Type*} [Fintype ι] (μ : Measure X)
    (f₀ : X → ℝ) (f : ι → X → ℝ) (k : ι → ℝ) (hf₀ : Integrable f₀ μ)
    (hf : ∀ i, Integrable (f i) μ) (φ ψ : X → ℝ) (hφf : ∀ i, Integrable (fun x ↦ φ x * f i x) μ)
    (hψ : IsStatisticalTest ψ)
    (hthreshold : ∀ᵐ x ∂μ, ((∑ i, k i * f i x) < f₀ x → φ x = 1) ∧
      (f₀ x < ∑ i, k i * f i x → φ x = 0))
    (hconstraints : ∑ i, k i * ∫ x, ψ x * f i x ∂μ ≤ ∑ i, k i * ∫ x, φ x * f i x ∂μ) :
    ∫ x, ψ x * f₀ x ∂μ ≤ ∫ x, φ x * f₀ x ∂μ := by
  have hint_pos : 0 ≤ ∫ x, (φ x - ψ x) * (f₀ x - ∑ i, k i * f i x) ∂μ :=
    integral_nonneg_of_ae (hthreshold.mono fun x hx ↦
      sub_mul_sub_nonneg_of_lt_imp (hψ.nonneg x) (hψ.le_one x) hx)
  -- `φ f₀ = (f₀ - ∑ kᵢ fᵢ)⁺ + ∑ kᵢ φ fᵢ` almost everywhere, by the threshold conditions.
  have hφf₀ : Integrable (fun x ↦ φ x * f₀ x) μ := by
    have hg : Integrable (fun x ↦ max (f₀ x - ∑ i, k i * f i x) 0) μ :=
      (hf₀.sub (integrable_finsetSum Finset.univ fun i _ ↦ (hf i).const_mul (k i))).pos_part
    have hs : Integrable (fun x ↦ ∑ i, k i * (φ x * f i x)) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hφf i).const_mul (k i)
    refine (hg.add hs).congr ?_
    filter_upwards [hthreshold] with x hx
    simp only [Pi.add_apply]
    rcases lt_trichotomy (∑ i, k i * f i x) (f₀ x) with h | h | h
    · simp only [hx.1 h, one_mul, max_eq_left (sub_pos.2 h).le]; ring
    · simp only [← h, sub_self, max_self, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp [hx.2 h, max_eq_right (sub_neg.2 h).le]
  have hid := integral_sub_mul_sub_sum μ k hf₀ hf hφf₀ hφf hψ
  have hsum : ∑ i, k i * (∫ x, φ x * f i x ∂μ - ∫ x, ψ x * f i x ∂μ) =
      ∑ i, k i * ∫ x, φ x * f i x ∂μ - ∑ i, k i * ∫ x, ψ x * f i x ∂μ := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- *Neyman–Pearson power comparison.* Given finite measures {lean}`P₀` and {lean}`P₁` with
densities {lean}`f₀` and {lean}`f₁` with respect to {lean}`μ` and a threshold $`k : \mathbb{R}`, any
test {lean}`φ` rejecting {lean}`μ`-almost everywhere on $`\{k \cdot f_0 < f_1\}` and accepting
{lean}`μ`-almost everywhere on $`\{f_1 < k \cdot f_0\}` maximizes $`\int \psi \, dP_1` among all
tests {lean}`ψ` with $`\int \psi \, dP_0 \le \int \varphi \, dP_0`. -/
theorem integral_le_of_neyman_pearson (P₀ P₁ μ : Measure X) [IsFiniteMeasure P₀]
    [IsFiniteMeasure P₁] {f₀ f₁ : X → ℝ} (h₀ : HasDensity P₀ μ f₀)
    (h₁ : HasDensity P₁ μ f₁) {k : ℝ} {φ ψ : X → ℝ}
    (hφ : IsStatisticalTest φ) (hψ : IsStatisticalTest ψ)
    (hnp : ∀ᵐ x ∂μ, (k * f₀ x < f₁ x → φ x = 1) ∧ (f₁ x < k * f₀ x → φ x = 0))
    (hsize : ∫ x, ψ x ∂P₀ ≤ ∫ x, φ x ∂P₀) :
    ∫ x, ψ x ∂P₁ ≤ ∫ x, φ x ∂P₁ := by
  by_cases hk : 0 ≤ k
  · rw [h₁.integral_mul_eq ψ, h₁.integral_mul_eq φ]
    refine integral_le_of_generalized_neyman_pearson μ f₁ (fun _ : Unit ↦ f₀)
      (fun _ : Unit ↦ k) h₁.integrable (fun _ ↦ h₀.integrable) φ ψ
      (fun _ ↦ hφ.integrable_mul h₀.integrable) hψ ?_ ?_
    · simpa only [Finset.univ_unique, Finset.sum_singleton] using hnp
    · simp only [Finset.univ_unique, Finset.sum_singleton, ← h₀.integral_mul_eq]
      exact mul_le_mul_of_nonneg_left hsize hk
  · rw [integral_congr_ae (ae_eq_one_of_nonpos h₀ h₁ (not_le.1 hk).le hnp)]
    exact integral_mono (hψ.integrable P₁) (integrable_const 1) hψ.le_one

/-- *The Neyman–Pearson lemma (existence and optimality).* Given a probability measure {lean}`P₀`
and a finite measure {lean}`P₁` with densities {lean}`f₀`, {lean}`f₁` with respect to {lean}`μ`, and
$`\alpha \in (0, 1]`, there exist a threshold $`k \ge 0` and a test $`\varphi` of size {lean}`α`
under {lean}`P₀` that rejects {lean}`μ`-almost everywhere on $`\{k \cdot f_0 < f_1\}`, accepts
{lean}`μ`-almost everywhere on $`\{f_1 < k \cdot f_0\}`, and maximizes $`\int \psi \, dP_1` among
all tests $`\psi` with $`\int \psi \, dP_0 \le \alpha`. -/
theorem exists_neyman_pearson_test (P₀ P₁ μ : Measure X) [IsProbabilityMeasure P₀]
    [IsFiniteMeasure P₁] (f₀ f₁ : X → ℝ) (h₀ : HasDensity P₀ μ f₀)
    (h₁ : HasDensity P₁ μ f₁) (α : ℝ) (hα : α ∈ Ioc 0 1) :
    ∃ k : ℝ, 0 ≤ k ∧ ∃ φ : X → ℝ, IsStatisticalTest φ ∧ ∫ x, φ x ∂P₀ = α ∧
      (∀ᵐ x ∂μ, (k * f₀ x < f₁ x → φ x = 1) ∧ (f₁ x < k * f₀ x → φ x = 0)) ∧
      ∀ ψ, IsStatisticalTest ψ → ∫ x, ψ x ∂P₀ ≤ α → ∫ x, ψ x ∂P₁ ≤ ∫ x, φ x ∂P₁ := by
  rcases hα.2.eq_or_lt with rfl | hα1
  · refine ⟨0, le_rfl, fun _ ↦ 1, .const ⟨zero_le_one, le_rfl⟩, by simp, ?_,
      fun ψ hψ _ ↦ integral_mono (hψ.integrable P₁) (integrable_const 1) hψ.le_one⟩
    filter_upwards [h₁.ae_nonneg] with x hx₁
    exact ⟨fun _ ↦ rfl, fun hlt ↦ absurd hlt (by simpa using hx₁)⟩
  · have hαoo : α ∈ Ioo 0 1 := ⟨hα.1, hα1⟩
    let T : X → ℝ := fun x ↦ f₁ x / f₀ x
    have hT : Measurable T := h₁.measurable.div h₀.measurable
    let k : ℝ := (P₀.map T).quantile (1 - α)
    obtain ⟨γ, hγ, hγint⟩ :=
      exists_integral_thresholdTest_quantile_eq (P := P₀) hT.aemeasurable hαoo
    have hk : 0 ≤ k := by
      have hT_nonneg : ∀ᵐ x ∂P₀, 0 ≤ T x := by
        filter_upwards [h₀.ae_pos, h₀.absolutelyContinuous h₁.ae_nonneg] with x hx₀ hx₁
        exact div_nonneg hx₁ hx₀.le
      have hmap_nonneg : ∀ᵐ y ∂(P₀.map T), y ∈ Ici (0 : ℝ) :=
        (ae_map_iff hT.aemeasurable measurableSet_Ici).2 hT_nonneg
      exact ordConnected_Ici.quantile_mem hmap_nonneg (sub_pos.2 hαoo.2) (sub_lt_self 1 hαoo.1)
    let φ : X → ℝ := ratioThresholdTest f₀ f₁ k γ
    have hφ_test : IsStatisticalTest φ :=
      isStatisticalTest_ratioThresholdTest h₀.measurable h₁.measurable k hγ
    have hφ_size : ∫ x, φ x ∂P₀ = α := by
      have hae : φ =ᵐ[P₀] thresholdTest T k γ := by
        filter_upwards [h₀.ae_pos] with x hx
        simp [φ, ratioThresholdTest_apply, T, hx.ne']
      exact (integral_congr_ae hae).trans hγint
    have hnp :
        ∀ᵐ x ∂μ, (k * f₀ x < f₁ x → φ x = 1) ∧ (f₁ x < k * f₀ x → φ x = 0) := by
      filter_upwards [h₀.ae_nonneg, h₁.ae_nonneg] with x hx₀ hx₁
      exact ratioThresholdTest_threshold k γ hx₀ hx₁
    refine ⟨k, hk, φ, hφ_test, hφ_size, hnp, fun ψ hψ hψα ↦ ?_⟩
    exact integral_le_of_neyman_pearson P₀ P₁ μ h₀ h₁ hφ_test hψ hnp (hψα.trans_eq hφ_size.symm)

/-- *The Neyman–Pearson lemma (necessity).* For finite measures {lean}`P₀` and {lean}`P₁`, every
level-{lean}`α` test {lean}`ψ` that is at least as powerful under {lean}`P₁` as a Neyman–Pearson
test {lean}`φ` (with threshold $`k \ge 0` and size {lean}`α` under {lean}`P₀`) agrees with {lean}`φ`
{lean}`μ`-almost everywhere off {lean}`{x | f₁ x = k * f₀ x}`, and has size {lean}`α` under
{lean}`P₀` unless its power under {lean}`P₁` equals {lean}`P₁.real univ` ($`1` when {lean}`P₁` is a
probability measure).
-/
theorem ae_eq_of_most_powerful (P₀ P₁ μ : Measure X) [IsFiniteMeasure P₀]
    [IsFiniteMeasure P₁] (f₀ f₁ : X → ℝ) (h₀ : HasDensity P₀ μ f₀)
    (h₁ : HasDensity P₁ μ f₁) (α : ℝ) (k : ℝ) (hk : 0 ≤ k) (φ : X → ℝ)
    (hφ : IsStatisticalTest φ) (hsize : ∫ x, φ x ∂P₀ = α)
    (hnp : ∀ᵐ x ∂μ, (k * f₀ x < f₁ x → φ x = 1) ∧ (f₁ x < k * f₀ x → φ x = 0))
    (ψ : X → ℝ) (hψ : IsStatisticalTest ψ) (hψα : ∫ x, ψ x ∂P₀ ≤ α)
    (hmp : ∫ x, φ x ∂P₁ ≤ ∫ x, ψ x ∂P₁) :
    (∀ᵐ x ∂μ, f₁ x ≠ k * f₀ x → ψ x = φ x) ∧
      (∫ x, ψ x ∂P₁ < P₁.real univ → ∫ x, ψ x ∂P₀ = α) := by
  have hgnn : ∀ᵐ x ∂μ, 0 ≤ (φ x - ψ x) * (f₁ x - k * f₀ x) :=
    hnp.mono fun x hx ↦ sub_mul_sub_nonneg_of_lt_imp (hψ.nonneg x) (hψ.le_one x) hx
  have hint_g : Integrable (fun x ↦ (φ x - ψ x) * (f₁ x - k * f₀ x)) μ :=
    hφ.integrable_sub_mul hψ (h₁.integrable.sub (h₀.integrable.const_mul k))
  have hid : ∫ x, (φ x - ψ x) * (f₁ x - k * f₀ x) ∂μ =
      (∫ x, φ x ∂P₁ - ∫ x, ψ x ∂P₁) - k * (∫ x, φ x ∂P₀ - ∫ x, ψ x ∂P₀) := by
    have hsub := integral_sub_mul_sub_sum μ (fun _ : Unit ↦ k) h₁.integrable
      (fun _ ↦ h₀.integrable) (hφ.integrable_mul h₁.integrable)
      (fun _ ↦ hφ.integrable_mul h₀.integrable) hψ
    simpa only [Finset.univ_unique, Finset.sum_singleton, ← h₁.integral_mul_eq,
      ← h₀.integral_mul_eq] using hsub
  have hnonneg_int : 0 ≤ ∫ x, (φ x - ψ x) * (f₁ x - k * f₀ x) ∂μ :=
    integral_nonneg_of_ae hgnn
  have hk_term : 0 ≤ k * (∫ x, φ x ∂P₀ - ∫ x, ψ x ∂P₀) :=
    mul_nonneg hk (sub_nonneg.2 (hψα.trans_eq hsize.symm))
  have hint_zero : ∫ x, (φ x - ψ x) * (f₁ x - k * f₀ x) ∂μ = 0 := by
    linarith
  have hae_zero : ∀ᵐ x ∂μ, (φ x - ψ x) * (f₁ x - k * f₀ x) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hgnn hint_g).1 hint_zero
  refine ⟨hae_zero.mono fun x hx hne ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : φ x - ψ x = 0 := (mul_eq_zero.1 hx).resolve_right (sub_ne_zero.2 hne)
    linarith
  · rcases hk.eq_or_lt with rfl | hk_pos
    · have hφ1 : φ =ᵐ[P₁] fun _ ↦ 1 := ae_eq_one_of_nonpos h₀ h₁ le_rfl hnp
      have hφ_pow : ∫ x, φ x ∂P₁ = P₁.real univ := by
        rw [integral_congr_ae hφ1, integral_const, smul_eq_mul, mul_one]
      linarith
    · have hk_mul_zero : k * (∫ x, φ x ∂P₀ - ∫ x, ψ x ∂P₀) = 0 := by linarith
      have hdiff : ∫ x, φ x ∂P₀ - ∫ x, ψ x ∂P₀ = 0 :=
        (mul_eq_zero.1 hk_mul_zero).resolve_left hk_pos.ne'
      linarith

/-! # Sum-of-errors formulation -/

namespace NeymanPearson

variable (P Q : Measure X)

/-- The likelihood ratio $`(dQ / d(P + Q)) / (dP / d(P + Q))` of {lean}`Q` against {lean}`P` with
respect to $`P + Q`. Where $`\operatorname{toReal}\left(\frac{dP}{d(P + Q)}\right) = 0`, division in
$`\mathbb{R}` returns $`0`.

Adapted from Zixiao Wang and Rajarshi Mukherjee's
[Mathlib PR #39791](https://github.com/leanprover-community/mathlib4/pull/39791),
copyright (c) 2026 Zixiao Wang, licensed under Apache 2.0. -/
def npLikelihoodRatio : X → ℝ := fun x ↦
  (Q.rnDeriv (P + Q) x).toReal / (P.rnDeriv (P + Q) x).toReal

/-- Unfolding lemma for {name}`TauCeti.NeymanPearson.npLikelihoodRatio`. -/
theorem npLikelihoodRatio_apply (x : X) :
    npLikelihoodRatio P Q x = (Q.rnDeriv (P + Q) x).toReal / (P.rnDeriv (P + Q) x).toReal := (rfl)

/-- The likelihood ratio {lean}`npLikelihoodRatio P Q` is measurable. -/
@[fun_prop]
theorem measurable_npLikelihoodRatio : Measurable (npLikelihoodRatio P Q) := by
  rw [funext (npLikelihoodRatio_apply P Q)]
  exact (Q.measurable_rnDeriv (P + Q)).ennreal_toReal.div
    (P.measurable_rnDeriv (P + Q)).ennreal_toReal

/-- The likelihood ratio {lean}`npLikelihoodRatio P Q` is pointwise nonnegative. -/
theorem npLikelihoodRatio_nonneg (x : X) : 0 ≤ npLikelihoodRatio P Q x := by
  rw [npLikelihoodRatio_apply]
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- For σ-finite measures {lean}`P` and {lean}`Q`, {lean}`npLikelihoodRatio P Q` agrees
{lean}`P`-almost everywhere with the real-valued Radon–Nikodym derivative
{lean}`fun x ↦ (Q.rnDeriv P x).toReal`.
-/
theorem npLikelihoodRatio_ae_eq_toReal_rnDeriv [SigmaFinite P] [SigmaFinite Q] :
    npLikelihoodRatio P Q =ᵐ[P] fun x ↦ (Q.rnDeriv P x).toReal := by
  filter_upwards [Q.rnDeriv_eq_div_rnDeriv_add P] with x hq
  rw [npLikelihoodRatio_apply, add_comm P Q, hq, ENNReal.toReal_div]

/-- For a σ-finite measure {lean}`P`, the likelihood ratio {lean}`npLikelihoodRatio P P` equals $`1`
{lean}`P`-almost everywhere. -/
theorem npLikelihoodRatio_self [SigmaFinite P] : npLikelihoodRatio P P =ᵐ[P] 1 := by
  filter_upwards [npLikelihoodRatio_ae_eq_toReal_rnDeriv P P, P.rnDeriv_self] with x h1 h2
  simp [h1, h2]

/-- The Neyman–Pearson test of {lean}`P` against {lean}`Q` at threshold $`t^{-1}` with boundary
randomization {lean}`η`: specialization of {name}`ratioThresholdTest` to the real Radon–Nikodym
derivatives of {lean}`P` and {lean}`Q` with respect to $`P + Q`. -/
def npTest (t η : ℝ) : X → ℝ :=
  ratioThresholdTest (fun x ↦ (P.rnDeriv (P + Q) x).toReal)
    (fun x ↦ (Q.rnDeriv (P + Q) x).toReal) t⁻¹ η

/-- Definitional unfolding of {name}`TauCeti.NeymanPearson.npTest` as a {name}`ratioThresholdTest`.
-/
theorem npTest_def (t η : ℝ) :
    npTest P Q t η = ratioThresholdTest (fun x ↦ (P.rnDeriv (P + Q) x).toReal)
      (fun x ↦ (Q.rnDeriv (P + Q) x).toReal) t⁻¹ η := (rfl)

/-- Unfolding lemma for {name}`TauCeti.NeymanPearson.npTest` in terms of
{name}`TauCeti.NeymanPearson.npLikelihoodRatio`. -/
theorem npTest_apply (t η : ℝ) (x : X) :
    npTest P Q t η x =
      if (P.rnDeriv (P + Q) x).toReal = 0 then 1
      else thresholdTest (npLikelihoodRatio P Q) t⁻¹ η x := by
  have hlr : (fun y ↦ (Q.rnDeriv (P + Q) y).toReal / (P.rnDeriv (P + Q) y).toReal) =
      npLikelihoodRatio P Q :=
    (funext (npLikelihoodRatio_apply P Q)).symm
  rw [npTest_def, ratioThresholdTest_apply, hlr]

/-- On {lean}`{x | (P.rnDeriv (P + Q) x).toReal = 0}`, {name}`npTest` always rejects ($`1`). -/
@[simp]
theorem npTest_of_toReal_rnDeriv_eq_zero {t η : ℝ} {x : X}
    (h : (P.rnDeriv (P + Q) x).toReal = 0) : npTest P Q t η x = 1 := by
  rw [npTest_def]
  exact ratioThresholdTest_of_eq_zero h

/-- Where the likelihood ratio strictly exceeds $`t^{-1}`, {name}`npTest` rejects ($`1`). -/
@[simp]
theorem npTest_of_lt {t η : ℝ} {x : X} (h : t⁻¹ < npLikelihoodRatio P Q x) :
    npTest P Q t η x = 1 := by
  rw [npLikelihoodRatio_apply] at h
  rw [npTest_def]
  exact ratioThresholdTest_of_lt h

/-- On the boundary {lean}`npLikelihoodRatio P Q x = t⁻¹` with positive denominator, {name}`npTest`
randomizes with weight {lean}`η`. -/
@[simp]
theorem npTest_of_eq {t η : ℝ} {x : X} (hp : (P.rnDeriv (P + Q) x).toReal ≠ 0)
    (h : npLikelihoodRatio P Q x = t⁻¹) : npTest P Q t η x = η := by
  rw [npLikelihoodRatio_apply] at h
  rw [npTest_def]
  exact ratioThresholdTest_of_eq hp h

/-- Below the threshold {lean}`npLikelihoodRatio P Q x < t⁻¹` with positive denominator,
{name}`npTest` accepts ($`0`). -/
@[simp]
theorem npTest_of_gt {t η : ℝ} {x : X} (hp : (P.rnDeriv (P + Q) x).toReal ≠ 0)
    (h : npLikelihoodRatio P Q x < t⁻¹) : npTest P Q t η x = 0 := by
  rw [npLikelihoodRatio_apply] at h
  rw [npTest_def]
  exact ratioThresholdTest_of_gt hp h

/-- Where {lean}`(P.rnDeriv (P + Q) x).toReal < t * (Q.rnDeriv (P + Q) x).toReal`, {name}`npTest`
rejects ($`1`). -/
@[simp]
theorem npTest_of_toReal_rnDeriv_lt_mul {t η : ℝ} {x : X}
    (h : (P.rnDeriv (P + Q) x).toReal < t * (Q.rnDeriv (P + Q) x).toReal) :
    npTest P Q t η x = 1 := by
  have ht : 0 < t := by
    by_contra! ht0
    have hmul : t * (Q.rnDeriv (P + Q) x).toReal ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ht0 ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_nonneg (a := P.rnDeriv (P + Q) x)]
  have h' : t⁻¹ * (P.rnDeriv (P + Q) x).toReal < (Q.rnDeriv (P + Q) x).toReal := by
    rwa [inv_mul_lt_iff₀ ht]
  rw [npTest_def]
  exact (ratioThresholdTest_threshold
    (f₀ := fun x ↦ (P.rnDeriv (P + Q) x).toReal)
    (f₁ := fun x ↦ (Q.rnDeriv (P + Q) x).toReal)
    t⁻¹ η ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 h'

/-- For $`t > 0`, where {lean}`t * (Q.rnDeriv (P + Q) x).toReal < (P.rnDeriv (P + Q) x).toReal`,
{name}`npTest` accepts ($`0`). -/
@[simp]
theorem npTest_of_mul_lt_toReal_rnDeriv {t η : ℝ} {x : X} (ht : 0 < t)
    (h : t * (Q.rnDeriv (P + Q) x).toReal < (P.rnDeriv (P + Q) x).toReal) :
    npTest P Q t η x = 0 := by
  have h' : (Q.rnDeriv (P + Q) x).toReal < t⁻¹ * (P.rnDeriv (P + Q) x).toReal := by
    rwa [lt_inv_mul_iff₀ ht]
  rw [npTest_def]
  exact (ratioThresholdTest_threshold
    (f₀ := fun x ↦ (P.rnDeriv (P + Q) x).toReal)
    (f₁ := fun x ↦ (Q.rnDeriv (P + Q) x).toReal)
    t⁻¹ η ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2 h'

/-- $`\operatorname{npTest}(P, Q, t, \eta)` is measurable for every {lean}`t` and {lean}`η`. -/
@[fun_prop]
theorem measurable_npTest (t η : ℝ) : Measurable (npTest P Q t η) := by
  rw [npTest_def]
  exact measurable_ratioThresholdTest (P.measurable_rnDeriv (P + Q)).ennreal_toReal
    (Q.measurable_rnDeriv (P + Q)).ennreal_toReal t⁻¹ η

/-- For $`\eta \in [0, 1]`, {lean}`npTest P Q t η` takes values in $`[0, 1]`. -/
theorem npTest_mem_Icc {t η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (x : X) :
    npTest P Q t η x ∈ Icc (0 : ℝ) 1 := by
  rw [npTest_def]
  exact ratioThresholdTest_mem_Icc _ _ t⁻¹ hη x

/-- For $`\eta \in [0, 1]`, {lean}`npTest P Q t η` is a statistical test. -/
theorem isStatisticalTest_npTest {t η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    IsStatisticalTest (npTest P Q t η) := by
  rw [npTest_def]
  exact isStatisticalTest_ratioThresholdTest (P.measurable_rnDeriv (P + Q)).ennreal_toReal
    (Q.measurable_rnDeriv (P + Q)).ennreal_toReal t⁻¹ hη

/-- The weighted sum of errors $`\int T \, dP + t \int (1 - T) \, dQ` for a test {lean}`T`.

Adapted from Zixiao Wang and Rajarshi Mukherjee's
[Mathlib PR #39791](https://github.com/leanprover-community/mathlib4/pull/39791),
copyright (c) 2026 Zixiao Wang, licensed under Apache 2.0. -/
def npSumError (t : ℝ) (T : X → ℝ) : ℝ := ∫ x, T x ∂P + t * ∫ x, (1 - T x) ∂Q

/-- Unfolding lemma for {name}`TauCeti.NeymanPearson.npSumError`. -/
theorem npSumError_apply (t : ℝ) (T : X → ℝ) :
    npSumError P Q t T = ∫ x, T x ∂P + t * ∫ x, (1 - T x) ∂Q := (rfl)

/-- The weighted sum of errors of a constant test {lean}`fun _ ↦ c`. -/
@[simp]
theorem npSumError_const (t c : ℝ) :
    npSumError P Q t (fun _ ↦ c) = P.real univ * c + t * (Q.real univ * (1 - c)) := by
  simp [npSumError_apply]

/-- The weighted sum of errors of the always-accept test $`0`. -/
@[simp]
theorem npSumError_zero (t : ℝ) :
    npSumError P Q t 0 = t * Q.real univ := by
  simp [npSumError_apply]

/-- The weighted sum of errors of the always-reject test $`1`. -/
@[simp]
theorem npSumError_one (t : ℝ) :
    npSumError P Q t 1 = P.real univ := by
  simp [npSumError_apply]

/-- Two tests agreeing $`(P + Q)`-almost everywhere have the same weighted sum of errors. -/
theorem npSumError_congr_ae {t : ℝ} {T₁ T₂ : X → ℝ} (h : T₁ =ᵐ[P + Q] T₂) :
    npSumError P Q t T₁ = npSumError P Q t T₂ := by
  obtain ⟨hP, hQ⟩ := ae_add_measure_iff.1 h
  have hQ' : (fun x ↦ 1 - T₁ x) =ᵐ[Q] fun x ↦ 1 - T₂ x := hQ.mono fun x hx ↦ by simp [hx]
  rw [npSumError_apply, npSumError_apply, integral_congr_ae hP, integral_congr_ae hQ']

/-- Rewrites the weighted sum of errors {lean}`npSumError P Q t T` as {lean}`t * Q.real univ` minus
the $`(P + Q)`-integral of {lean}`T` against the score
{lean}`fun x ↦ t * (Q.rnDeriv (P + Q) x).toReal - (P.rnDeriv (P + Q) x).toReal`. -/
theorem npSumError_eq_sub_integral [SigmaFinite P] [IsFiniteMeasure Q] (t : ℝ)
    {T : X → ℝ} (hT : Integrable T (P + Q)) :
    npSumError P Q t T = t * Q.real univ -
      ∫ x, T x * (t * (Q.rnDeriv (P + Q) x).toReal - (P.rnDeriv (P + Q) x).toReal) ∂(P + Q) := by
  have hPμ : P ≪ P + Q := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQμ : Q ≪ P + Q := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hTP : Integrable T P := hT.mono_measure (Measure.le_add_right le_rfl)
  have hTQ : Integrable T Q := hT.mono_measure (Measure.le_add_left le_rfl)
  have hTp : Integrable (fun x ↦ (P.rnDeriv (P + Q) x).toReal * T x) (P + Q) :=
    (integrable_toReal_rnDeriv_mul_iff hPμ).2 hTP
  have hTq : Integrable (fun x ↦ (Q.rnDeriv (P + Q) x).toReal * (t * T x)) (P + Q) :=
    (integrable_toReal_rnDeriv_mul_iff hQμ).2 (hTQ.const_mul t)
  have h1mT : ∫ x, (1 - T x) ∂Q = Q.real univ - ∫ x, T x ∂Q := by
    rw [integral_sub (integrable_const 1) hTQ]
    simp
  have hscore :
      ∫ x, T x * (t * (Q.rnDeriv (P + Q) x).toReal - (P.rnDeriv (P + Q) x).toReal) ∂(P + Q) =
        t * ∫ x, T x ∂Q - ∫ x, T x ∂P := by
    have hrew :
        (fun x ↦ T x * (t * (Q.rnDeriv (P + Q) x).toReal - (P.rnDeriv (P + Q) x).toReal)) =
          fun x ↦ (Q.rnDeriv (P + Q) x).toReal * (t * T x) -
            (P.rnDeriv (P + Q) x).toReal * T x :=
      funext fun x ↦ by ring
    calc
      ∫ x, T x * (t * (Q.rnDeriv (P + Q) x).toReal - (P.rnDeriv (P + Q) x).toReal) ∂(P + Q)
        = ∫ x, (Q.rnDeriv (P + Q) x).toReal * (t * T x) -
            (P.rnDeriv (P + Q) x).toReal * T x ∂(P + Q) := by rw [hrew]
      _ = ∫ x, (Q.rnDeriv (P + Q) x).toReal * (t * T x) ∂(P + Q) -
            ∫ x, (P.rnDeriv (P + Q) x).toReal * T x ∂(P + Q) := integral_sub hTq hTp
      _ = ∫ x, t * T x ∂Q - ∫ x, T x ∂P := by
            rw [integral_toReal_rnDeriv_mul hQμ, integral_toReal_rnDeriv_mul hPμ]
      _ = t * ∫ x, T x ∂Q - ∫ x, T x ∂P := by simp [integral_const_mul]
  rw [npSumError_apply, h1mT, hscore]
  ring

/-- *The Neyman–Pearson lemma (sum-of-errors form).* For finite measures {lean}`P` and {lean}`Q`,
$`t > 0`, and $`\eta \in [0, 1]`, the test {lean}`npTest P Q t η` minimizes {lean}`npSumError P Q t`
over {lean}`{T : X → ℝ | IsStatisticalTest T}`. -/
theorem neyman_pearson [IsFiniteMeasure P] [IsFiniteMeasure Q] (t η : ℝ) (ht : 0 < t)
    (hη : η ∈ Icc (0 : ℝ) 1) :
    IsMinOn (npSumError P Q t) {T : X → ℝ | IsStatisticalTest T} (npTest P Q t η) := by
  rw [isMinOn_iff]
  intro T hT
  have hφ_test : IsStatisticalTest (npTest P Q t η) := isStatisticalTest_npTest P Q hη
  have hscore_int :
      Integrable (fun x ↦ t * (Q.rnDeriv (P + Q) x).toReal - (P.rnDeriv (P + Q) x).toReal)
        (P + Q) :=
    ((Measure.integrable_toReal_rnDeriv).const_mul t).sub Measure.integrable_toReal_rnDeriv
  have hle : ∫ x, T x * (t * (Q.rnDeriv (P + Q) x).toReal - (P.rnDeriv (P + Q) x).toReal) ∂(P + Q) ≤
      ∫ x, npTest P Q t η x *
        (t * (Q.rnDeriv (P + Q) x).toReal - (P.rnDeriv (P + Q) x).toReal) ∂(P + Q) := by
    refine integral_le_of_generalized_neyman_pearson (P + Q) _ Empty.elim Empty.elim hscore_int
      (fun i ↦ i.elim) (npTest P Q t η) T (fun i ↦ i.elim) hT ?_ ?_
    · refine ae_of_all _ fun x ↦ ?_
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_pos, sub_neg]
      exact ⟨fun h ↦ npTest_of_toReal_rnDeriv_lt_mul P Q h,
        fun h ↦ npTest_of_mul_lt_toReal_rnDeriv P Q ht h⟩
    · simp
  rw [npSumError_eq_sub_integral P Q t (hφ_test.integrable (P + Q)),
    npSumError_eq_sub_integral P Q t (hT.integrable (P + Q))]
  exact sub_le_sub_left hle _

end NeymanPearson

end TauCeti
