/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.LegendreRate
public import TauCeti.Probability.LargeDeviations.Weak
import TauCeti.Analysis.Convex.EffectiveDomain.Cover
import TauCeti.Analysis.Convex.EpigraphOperations
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.Probability.LargeDeviations.ExponentialChebyshev
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gärtner–Ellis upper bound

Let $`\mu_n` be probability measures on a finite-dimensional real inner product space $`E`, let
$`a n \to \infty`, and suppose that the normalized logarithmic moment generating functions
$`\Lambda_n(t) = (a(n))^{-1} \log \int \exp(a(n) \langle t, x \rangle) \, d\mu_n(x)` converge in
{name}`EReal` to a limit $`\Lambda t` for every $`t`, where $`0` is an interior point of
$`\{t \mid \Lambda(t) < \top\}`. The Gärtner–Ellis upper bound states that $`\Lambda` has a convex
real epigraph, never takes the value $`\bot`, that its Legendre transform
$`\operatorname{legendreRate}(\Lambda)` is a good rate function, and that every closed set $`F`
obeys the large deviation upper bound
$`\limsup (a(n))^{-1} \log \mu_n(F) \le -\inf_F \operatorname{legendreRate}(\Lambda)`.

The proof follows Dembo–Zeitouni. Convexity of each $`\Lambda_n` (Hölder's inequality, in the form
of {name}`MeasureTheory.Measure.convex_epigraph_logMGF`) passes to the pointwise limit
({name}`TauCeti.convex_epigraph_of_tendsto`); $`\Lambda 0 = 0` and convexity with $`0` interior give
$`\Lambda > \bot` ({name}`TauCeti.bot_lt_of_convex_epigraph`). The upper bound on compact sets is
the exponential Chebyshev bound with the linear test functions $`\langle t, \cdot \rangle`.
Exponential tightness follows from the one-set Chebyshev bound along the $`2 d` vectors
$`\pm \delta b_i` of an orthonormal basis scaled into the interior of the domain of $`\Lambda`, and
it extends the bound from compact to closed sets.

## Main results

* {forward}`TauCeti.Probability.isExponentiallyTight_of_limsup_lintegral_exp_inner_le`: exponential
  moments of finite rate near $`0` give exponential tightness in finite dimension.
* {forward}`TauCeti.Probability.limsup_coe_mul_log_measure_le_legendreRate_of_isClosed`: the
  closed-set upper bound with rate $`\operatorname{legendreRate}(\Lambda)` at an inverse speed
  $`\varepsilon`, along any filter, when the exponential moments have rates at most $`\Lambda`.
* {forward}`TauCeti.Probability.gartnerEllis_upperBound`: the Gärtner–Ellis upper bound at a speed
  $`a n \to \infty`, with the properties of the limit $`\Lambda`.

## References

* A. Dembo and O. Zeitouni, _Large Deviations Techniques and Applications_, second edition,
  Springer, 1998, Theorem 2.3.6 (a) and Lemma 2.3.9 (a).
* R. S. Ellis, _Entropy, Large Deviations, and Statistical Mechanics_, Springer, 1985,
  Theorem II.6.1.
-/

public section

open Filter Topology MeasureTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Probability

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Exponential tightness and the closed-set upper bound -/

variable [MeasurableSpace E] [OpensMeasurableSpace E] [FiniteDimensional ℝ E]
  {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure E} {Λ : E → EReal}

/-- *Exponential tightness from exponential moments.* In finite dimension, at an eventually positive
inverse speed $`\varepsilon \to 0`, if the exponential moments of $`\langle t, \cdot \rangle` have
rates
$`\limsup \varepsilon \log \int \exp(\langle t, x \rangle / \varepsilon) \, d\mu \le \Lambda(t)`,
where {lean}`Λ` is finite on a neighbourhood of $`0`, then the family is exponentially tight. -/
theorem isExponentiallyTight_of_limsup_lintegral_exp_inner_le (hε : Tendsto ε l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < ε i)
    (hΛ : ∀ t, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂μ i)) l ≤ Λ t)
    (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) : IsExponentiallyTight l ε μ := by
  rw [isExponentiallyTight_iff]
  intro L
  obtain ⟨J, _, R, w, r, hr, hcover⟩ :=
    exists_closedBall_compl_subset_iUnion_inner h0 L
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  calc limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (μ i (Metric.closedBall 0 R)ᶜ)) l
      ≤ limsup (fun i ↦ ((ε i : ℝ) : EReal) *
          ENNReal.log (∑ j, μ i {x | r j + L ≤ ⟪w j, x⟫})) l :=
        ENNReal.limsup_coe_mul_log_mono (.of_forall fun i ↦
          (measure_mono hcover).trans (measure_iUnion_fintype_le _ _))
    _ = ⨆ j ∈ Finset.univ, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
          ENNReal.log (μ i {x | r j + L ≤ ⟪w j, x⟫})) l :=
        ENNReal.limsup_coe_mul_log_sum _ _ hε fun _ ↦ hpos
    _ ≤ -(L : EReal) := iSup₂_le fun j _ ↦ ?_
  -- The one-set exponential Chebyshev bound along `w j`.
  calc limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | r j + L ≤ ⟪w j, x⟫})) l
      ≤ ((-(r j + L) : ℝ) : EReal) + limsup (fun i ↦ ((ε i : ℝ) : EReal) *
          ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪w j, x⟫ / ε i)) ∂μ i)) l :=
        limsup_coe_mul_log_measure_le_of_lintegral_exp hpos
          (.of_forall fun _ ↦ (continuous_const.inner continuous_id).measurable.aemeasurable) _
    _ ≤ ((-(r j + L) : ℝ) : EReal) + (r j : EReal) :=
        add_le_add le_rfl ((hΛ _).trans (hr j))
    _ ≤ -(L : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_neg, EReal.coe_le_coe_iff]
        linarith

/-- *The closed-set upper bound with the Legendre rate.* In finite dimension, at an eventually
positive inverse speed $`\varepsilon \to 0`, if the exponential moments of
$`\langle t, \cdot \rangle` have rates
$`\limsup \varepsilon \log \int \exp(\langle t, x \rangle / \varepsilon) \, d\mu \le \Lambda(t)`,
with {lean}`Λ 0 ≤ 0` and {lean}`Λ` finite on a neighbourhood of $`0`, then every closed set
{lean}`F` satisfies
$`\limsup \varepsilon \log \mu(F) \le -\inf_F \operatorname{legendreRate}(\Lambda)`. -/
theorem limsup_coe_mul_log_measure_le_legendreRate_of_isClosed (hε : Tendsto ε l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < ε i)
    (hΛ : ∀ t, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂μ i)) l ≤ Λ t)
    (hΛ0 : Λ 0 ≤ 0) (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) {F : Set E} (hF : IsClosed F) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤
      -((⨅ x ∈ F, legendreRate Λ x : ℝ≥0∞) : EReal) := by
  refine (isExponentiallyTight_of_limsup_lintegral_exp_inner_le hε hpos hΛ h0
    ).limsup_coe_mul_log_le_of_isClosed hε (fun K hK ↦ ?_) hF
  -- On compact sets: the exponential Chebyshev bound with the linear test functions `⟪t, ·⟫`.
  refine (limsup_coe_mul_log_measure_le_of_isCompact hε hpos (fun t x ↦ ⟪t, x⟫)
    (fun _ ↦ (continuous_const.inner continuous_id).lowerSemicontinuous) Λ hΛ hK).trans ?_
  rw [EReal.neg_le_neg_iff]
  simp_rw [EReal.coe_ennreal_iInf]
  refine iInf₂_mono fun x _ ↦ ?_
  rw [coe_legendreRate hΛ0]
  refine (fenchelConjugate_le_iff _).2 fun t ↦ ?_
  rw [innerₗ_apply_apply]
  exact le_iSup (fun t ↦ ((⟪t, x⟫ : ℝ) : EReal) - Λ t) t

/-! ### The Gärtner–Ellis upper bound -/

/-- *The Gärtner–Ellis upper bound.* Let $`\mu_n` be probability measures on a finite-dimensional
real inner product space, $`a n \to \infty`, and suppose that the normalized logarithmic moment
generating functions $`(a(n))^{-1} \log \int \exp(a(n) \langle t, x \rangle) \, d\mu_n(x)` converge
to $`\Lambda t` in {name}`EReal` for every $`t`, with $`0` an interior point of
{lean}`{t | Λ t < ⊤}`. Then {lean}`Λ` has a convex real epigraph, never takes the value $`\bot`,
{lean}`legendreRate Λ` is a good rate function, and every closed set $`F` satisfies
$`\limsup (a(n))^{-1} \log \mu_n(F) \le -\inf_F \operatorname{legendreRate}(\Lambda)`. -/
theorem gartnerEllis_upperBound {μ : ℕ → Measure E}
    [∀ n, IsProbabilityMeasure (μ n)] {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {Λ : E → EReal}
    (hΛ : ∀ t, Tendsto (fun n ↦ ((a n)⁻¹ : ℝ) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (a n * ⟪t, x⟫)) ∂μ n)) atTop (𝓝 (Λ t)))
    (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) :
    Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2} ∧ (∀ t, ⊥ < Λ t) ∧
      IsGoodRateFunction (legendreRate Λ) ∧
      ∀ F : Set E, IsClosed F →
        limsup (fun n ↦ ((a n)⁻¹ : ℝ) * ENNReal.log (μ n F)) atTop ≤
          -(⨅ x ∈ F, (legendreRate Λ x : EReal)) := by
  -- `Λ 0 = 0`, since every normalized log-moment vanishes at `0`.
  have hΛ0 : Λ 0 = 0 := by
    have h := hΛ 0
    simp only [inner_zero_left, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
      measure_univ, mul_one, ENNReal.log_one] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2} :=
    convex_epigraph_of_tendsto
      ((ha.eventually_gt_atTop 0).mono fun n hn ↦
        convex_epigraph_inv_mul_log_lintegral_exp hn.le (μ n)) hΛ
  refine ⟨hconv, bot_lt_of_convex_epigraph hconv h0 (by simp [hΛ0]),
    isGoodRateFunction_legendreRate h0, fun F hF ↦ ?_⟩
  -- Pass to an inverse speed `ε n`, which agrees with `(a n)⁻¹` eventually.
  obtain ⟨ε, hε, hpos, hεa⟩ := exists_inverseSpeed_of_tendsto_atTop ha
  have hΛε (t : E) : limsup (fun n ↦ ((ε n : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε n)) ∂μ n)) atTop ≤ Λ t := by
    refine (le_of_eq (limsup_congr ?_)).trans (hΛ t).limsup_eq.le
    filter_upwards [hεa] with n hn
    simp only [hn, div_inv_eq_mul, mul_comm (a n)]
  calc limsup (fun n ↦ ((a n)⁻¹ : ℝ) * ENNReal.log (μ n F)) atTop
      = limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ n F)) atTop :=
        limsup_congr (hεa.mono fun n hn ↦ by rw [hn])
    _ ≤ -((⨅ x ∈ F, legendreRate Λ x : ℝ≥0∞) : EReal) :=
        limsup_coe_mul_log_measure_le_legendreRate_of_isClosed hε hpos hΛε hΛ0.le h0 hF
    _ = -(⨅ x ∈ F, (legendreRate Λ x : EReal)) := by simp_rw [EReal.coe_ennreal_iInf]

end Normed

end TauCeti.Probability
