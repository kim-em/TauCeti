/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Continued.FunctionalEquation
public import TauCeti.NumberTheory.LFunctions.GammaFactor.Vertical
import TauCeti.NumberTheory.LSeries.Continuity
import scripts.DocRoles

set_option doc.verso true

/-!
# The two edges of the convexity strip

For an analytic L-function record $`d` with conductor $`N`, gamma factor $`\gamma`, root number
$`\varepsilon` and continued function $`L` =
{name}`TauCeti.LFunctions.AnalyticLFunctionData.continuedL` of $`d`, this file proves the two edge
estimates behind the convexity bound on the strip $`-\delta \le \operatorname{Re} s \le 1 + \delta`.

* *The right edge.* For a record with Dirichlet agreement and real $`\sigma > 1`, $`L` is bounded on
  the closed half-plane $`\sigma \le \operatorname{Re} s` by $`\sum_k \|a(k)\| k^{-\sigma}`
  ({forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasDirichletAgreement.norm_continuedL_le)}`HasDirichletAgreement.norm_continuedL_le`).
  When the completion is globally meromorphic, $`L` is the Dirichlet series $`\sum_k a(k) k^{-s}` on
  $`\operatorname{Re} s > 1`
  ({name (full := TauCeti.LFunctions.AnalyticLFunctionData.HasDirichletAgreement.continuedL_eq_LSeries)}`HasDirichletAgreement.continuedL_eq_LSeries`)
  and the bound is that of the series; otherwise $`L` is the zero function by construction. Under
  {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasAverageCoefficientGrowth)}`HasAverageCoefficientGrowth`
  the sum is finite for every $`\sigma > 1`. When it diverges, {name}`LSeries` takes the value $`0`
  on the strip $`1 < \operatorname{Re} s < \sigma`, so $`L` vanishes on an open set, hence
  identically, and the bound holds with both sides $`0`.
* *The left edge.* On the line $`\operatorname{Re} s = -\delta`, $`\delta > 0`, the functional
  equation solved for $`L`,
  $`L(s) = \varepsilon N^{1/2 - s} \frac{\gamma^\vee(1 - s)}{\gamma(s)} L^\vee(1 - s)`
  ({name (full := TauCeti.LFunctions.AnalyticLFunctionData.HasFunctionalEquation.continuedL_eq_of_analyticAt)}`HasFunctionalEquation.continuedL_eq_of_analyticAt`),
  evaluates the dual function on the right edge $`\operatorname{Re} (1 - s) = 1 + \delta`, and the
  dual coefficients have the same norms. With the conductor-uniform estimate
  {name (full := TauCeti.LFunctions.AnalyticLFunctionData.exists_norm_conductor_cpow_mul_dual_gammaFactor_div_neg_line_le_analyticConductorAt_rpow)}`exists_norm_conductor_cpow_mul_dual_gammaFactor_div_neg_line_le_analyticConductorAt_rpow`
  for the archimedean factor, this gives
  $`\|L(s)\| \le C \left(\sum_k \|a(k)\| k^{-(1 + \delta)}\right) \mathfrak{q}(s)^{1/2 + \delta}`
  with $`\mathfrak{q}` = {name}`TauCeti.LFunctions.AnalyticLFunctionData.analyticConductorAt` of
  $`d`
  ({forward (full := TauCeti.LFunctions.AnalyticLFunctionData.exists_norm_continuedL_neg_line_le_analyticConductorAt_rpow)}`exists_norm_continuedL_neg_line_le_analyticConductorAt_rpow`).
  The constant $`C` depends only on $`\delta`, the degree, a bound for the gamma shifts and their
  margin in the right half-plane; it does not depend on the conductor or on the record.

## References

* H. Iwaniec and E. Kowalski, _Analytic Number Theory_ (2004), §5.2.
* E. C. Titchmarsh, _The Theory of the Riemann Zeta-Function_, 2nd ed. (1986), §5.1.
-/

public section

open Complex Filter Topology

namespace TauCeti.LFunctions.AnalyticLFunctionData

variable {d : AnalyticLFunctionData}

/-- If the Dirichlet series of a record with Dirichlet agreement does not converge absolutely at
some real $`\sigma > 1`, then {name}`LSeries` takes the value $`0` on the open strip
$`1 < \operatorname{Re} s < \sigma`, so the continued function vanishes on an open set and hence
everywhere. -/
private theorem HasDirichletAgreement.continuedL_eq_zero_of_not_LSeriesSummable
    (hD : d.HasDirichletAgreement) {σ : ℝ} (hσ : 1 < σ) (hsum : ¬LSeriesSummable d.coeff σ)
    (s : ℂ) : d.continuedL s = 0 := by
  by_cases hm : Meromorphic d.completed
  swap
  · simp [continuedL_of_not_meromorphic hm]
  have hstrip : ∀ z : ℂ, 1 < z.re → z.re < σ → d.continuedL z = 0 := fun z h1 h2 ↦ by
    rw [hD.continuedL_eq_LSeries hm h1, LSeries]
    exact tsum_eq_zero_of_not_summable fun h ↦
      hsum (LSeriesSummable.of_re_le_re (by simpa using h2.le) h)
  have hU : {z : ℂ | 1 < z.re ∧ z.re < σ} ∈ 𝓝 (((1 + σ) / 2 : ℝ) : ℂ) :=
    ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).mem_nhds
      ⟨by simp only [Set.mem_ofPred_eq, ofReal_re]; linarith,
        by simp only [Set.mem_ofPred_eq, ofReal_re]; linarith⟩
  have htop : meromorphicOrderAt d.continuedL (((1 + σ) / 2 : ℝ) : ℂ) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds hU] with z hz using hstrip z hz.1 hz.2
  have hs : meromorphicOrderAt d.continuedL s = ⊤ := by
    by_contra h
    exact d.meromorphic_continuedL.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ s) (Set.mem_univ _) h htop
  exact continuedL_eq_of_eventuallyEq (g := fun _ ↦ 0) continuousAt_const
    (meromorphicOrderAt_eq_top_iff.mp hs)

/-- *The right edge of the convexity strip.* For a record with Dirichlet agreement and real
$`\sigma > 1`, the continued function is bounded on the closed half-plane
$`\sigma \le \operatorname{Re} s` by the sum $`\sum_k \|a(k)\| k^{-\sigma}` of the norms of the
terms of its Dirichlet series at {lean}`σ`. If that series diverges, both sides vanish. -/
theorem HasDirichletAgreement.norm_continuedL_le (hD : d.HasDirichletAgreement) {σ : ℝ}
    (hσ : 1 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖d.continuedL s‖ ≤ ∑' k, ‖LSeries.term d.coeff σ k‖ := by
  by_cases hsum : LSeriesSummable d.coeff σ
  · by_cases hm : Meromorphic d.completed
    · rw [hD.continuedL_eq_LSeries hm (hσ.trans_le hs)]
      exact hsum.norm_LSeries_le (by simpa using hs)
    · rw [continuedL_of_not_meromorphic hm, Pi.zero_apply, norm_zero]
      exact tsum_nonneg fun _ ↦ norm_nonneg _
  · rw [hD.continuedL_eq_zero_of_not_LSeriesSummable hσ hsum s, norm_zero]
    exact tsum_nonneg fun _ ↦ norm_nonneg _

/-- *The left edge of the convexity strip, uniformly in the conductor.* Fix $`\delta > 0`, a degree
{lean}`n`, a bound {lean}`M` for the gamma shifts and a margin $`\varepsilon > 0` keeping the
reflected shifts inside the right half-plane
($`\varepsilon \le 1 + \delta + \operatorname{Re} \mu`). There is $`C > 0` such that every record
with these data, Dirichlet agreement and a functional equation satisfies
$`\|L(s)\| \le C \left(\sum_k \|a(k)\| k^{-(1 + \delta)}\right) \mathfrak{q}(s)^{1/2 + \delta}` on
the line $`\operatorname{Re} s = -\delta`, where $`\mathfrak{q}` =
{name}`TauCeti.LFunctions.AnalyticLFunctionData.analyticConductorAt` of $`d` and $`a` =
{name}`TauCeti.LFunctions.AnalyticLFunctionData.coeff` of $`d`. -/
theorem exists_norm_continuedL_neg_line_le_analyticConductorAt_rpow {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ d : AnalyticLFunctionData, d.degree = n →
      (∀ μ ∈ d.gammaR, ‖μ‖ ≤ M ∧ ε ≤ 1 + δ + μ.re) →
      (∀ ν ∈ d.gammaC, ‖ν‖ ≤ M ∧ ε ≤ 1 + δ + ν.re) →
      d.HasDirichletAgreement → d.HasFunctionalEquation →
      ∀ s : ℂ, s.re = -δ →
        ‖d.continuedL s‖ ≤ C * (∑' k, ‖LSeries.term d.coeff (1 + δ : ℝ) k‖) *
          d.analyticConductorAt s ^ (1 / 2 + δ) := by
  obtain ⟨C, hC, hfactor⟩ :=
    exists_norm_conductor_cpow_mul_dual_gammaFactor_div_neg_line_le_analyticConductorAt_rpow
      δ hε n M
  refine ⟨C, hC, fun d hd hR hC' hD hfe s hs ↦ ?_⟩
  have hs' : ((-δ : ℝ) : ℂ) + (s.im : ℂ) * I = s := by
    apply Complex.ext <;> simp [hs]
  have hq := hfactor d hd hR hC' s.im
  rw [hs'] at hq
  have hγ : d.dual.gammaFactor (1 - s) ≠ 0 :=
    d.dual_gammaFactor_one_sub_ne_zero (fun μ hμ ↦ by linarith [(hR μ hμ).2])
      (fun ν hν ↦ by linarith [(hC' ν hν).2])
  have h1s : (1 - s).re = 1 + δ := by
    simp only [sub_re, one_re, hs]
    ring
  have ha : AnalyticAt ℂ d.dual.continuedL (1 - s) :=
    hD.dual.analyticAt_continuedL (by rw [h1s]; linarith)
  have hB : ‖d.dual.continuedL (1 - s)‖ ≤ ∑' k, ‖LSeries.term d.coeff (1 + δ : ℝ) k‖ := by
    simpa only [LSeries.norm_term_eq, dual_coeff, Complex.norm_conj] using
      hD.dual.norm_continuedL_le (σ := 1 + δ) (by linarith) h1s.ge
  calc ‖d.continuedL s‖
      = ‖((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
          (d.dual.gammaFactor (1 - s) / d.gammaFactor s)‖ * ‖d.dual.continuedL (1 - s)‖ := by
        rw [hfe.continuedL_eq_of_analyticAt hγ ha]
        simp only [norm_mul, hfe.norm_rootNumber, one_mul]
    _ ≤ C * d.analyticConductorAt s ^ (1 / 2 + δ) *
          ∑' k, ‖LSeries.term d.coeff (1 + δ : ℝ) k‖ :=
        mul_le_mul hq hB (norm_nonneg _)
          (mul_nonneg hC.le (Real.rpow_nonneg (d.analyticConductorAt_pos s).le _))
    _ = C * (∑' k, ‖LSeries.term d.coeff (1 + δ : ℝ) k‖) *
          d.analyticConductorAt s ^ (1 / 2 + δ) := by
        ring

end TauCeti.LFunctions.AnalyticLFunctionData
