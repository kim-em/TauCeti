/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Order.Filter.Extr
import scripts.DocRoles

set_option doc.verso true

/-!
# Large deviation principles

A family of measures $`\mu i` on a topological space $`X`, indexed along a filter $`l`, satisfies a
_large deviation principle_ (LDP) with inverse speed $`\varepsilon` and rate function
$`I : X \to \mathbb{R}\ge0\infty` when $`\varepsilon(i) \cdot \log(\mu(i, G))` has $`\liminf` at
least $`-\inf_G I` for open $`G`, and $`\limsup` at most $`-\inf_F I` for closed $`F`.

Logarithms are {lean}`(ENNReal.log : ENNReal → EReal)`, so that $`\log 0 = \bot`. The
_inverse speed_ $`\varepsilon` is a family of nonnegative reals, normally positive and tending to
$`0`. It is the reciprocal of the speed $`a` of Anderson–Guionnet–Zeitouni (Definition D.1), whose
bounds are stated for $`a(n)^{-1} \log \mu n`: a principle at speed $`n` is
{forward}`TauCeti.Probability.HasLDP` along {name}`Filter.atTop` with $`\varepsilon(n) = n^{-1}`.
The bounds are stated with $`\varepsilon i` as a multiplier in {name}`EReal`, where
$`0 \cdot \bot = 0`, so an inverse speed $`\varepsilon i = 0` is degenerate.

## Main definitions

* {forward}`TauCeti.Probability.IsGoodRateFunction` $`I`: $`I` is lower semicontinuous with compact
  sublevel sets $`\{x \mid I(x) \le \alpha\}` for $`\alpha < \infty`.
* {forward}`TauCeti.Probability.HasLDP` $`l\ \varepsilon\ \mu\ I`: the open-set lower and closed-set
  upper bounds.

## Main results

* {forward}`TauCeti.Probability.exists_inverseSpeed_of_tendsto_atTop`: a speed $`a \to \infty` has
  an inverse speed $`\varepsilon \to 0` that eventually equals $`a^{-1}`.
* {forward}`TauCeti.Probability.IsGoodRateFunction.exists_isMinOn`: a good rate function attains a
  minimum over any nonempty closed set, even if all its values there are infinite.
* {forward}`TauCeti.Probability.IsGoodRateFunction.exists_eq_biInf`: a good rate function attains
  its infimum over every nonempty closed set.
* {forward}`TauCeti.Probability.IsGoodRateFunction.biInf_pos`: a good rate function has a positive
  infimum over a closed set containing none of its zeros.
* {forward}`TauCeti.Probability.IsGoodRateFunction.const_mul`: a good rate function times a nonzero
  constant is good.
* {forward}`TauCeti.Probability.HasLDP.eventually_pos`: the inverse speed of a large deviation
  principle is eventually positive.
* {forward}`TauCeti.Probability.HasLDP.congr`: a large deviation principle depends only on the
  measures eventually along the filter.

The contraction principle is in {module -checked}`TauCeti.Probability.LargeDeviations.Contraction`,
the Dirac-mass example in {module -checked}`TauCeti.Probability.LargeDeviations.Dirac`, weak
principles and exponential tightness in {module -checked}`TauCeti.Probability.LargeDeviations.Weak`,
exponential equivalence in
{module -checked}`TauCeti.Probability.LargeDeviations.ExponentialEquivalence`, uniqueness of the
rate function, concentration on its zeros and infima over thickenings in
{module -checked}`TauCeti.Probability.LargeDeviations.RateFunction`, Gaussian laws in
{module -checked}`TauCeti.Probability.LargeDeviations.Gaussian`, and Varadhan's lemma and the
Laplace principle in {module -checked}`TauCeti.Probability.LargeDeviations.Varadhan`.

## References

* Dembo–Zeitouni, _Large Deviations Techniques and Applications_, §1.2 and §4.2.
-/

public section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {ι X : Type*}

/-- A speed $`a \to \infty` along {lean}`l` has an inverse speed
$`\varepsilon : \iota \to \mathbb{R}\ge0`: one with $`\varepsilon \to 0`, eventually positive and
eventually equal to $`a^{-1}`. -/
theorem exists_inverseSpeed_of_tendsto_atTop {l : Filter ι} {a : ι → ℝ} (ha : Tendsto a l atTop) :
    ∃ ε : ι → ℝ≥0, Tendsto ε l (𝓝 0) ∧ (∀ᶠ i in l, 0 < ε i) ∧
      ∀ᶠ i in l, (ε i : ℝ) = (a i)⁻¹ := by
  have hapos : ∀ᶠ i in l, 0 < a i := ha.eventually_gt_atTop 0
  refine ⟨fun i ↦ ((a i)⁻¹).toNNReal, ?_, hapos.mono fun i hi ↦ Real.toNNReal_pos.2 (inv_pos.2 hi),
    hapos.mono fun i hi ↦ Real.coe_toNNReal _ (inv_nonneg.2 hi.le)⟩
  have h := (continuous_real_toNNReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp ha)
  rwa [Real.toNNReal_zero] at h

/-- A rate function is _good_ if it is lower semicontinuous and has compact sublevel sets at every
finite level. -/
structure IsGoodRateFunction [TopologicalSpace X] (I : X → ℝ≥0∞) : Prop where
  lowerSemicontinuous : LowerSemicontinuous I
  isCompact_sublevel : ∀ α : ℝ≥0∞, α ≠ ∞ → IsCompact {x | I x ≤ α}

/-- A good rate function attains a minimum on every nonempty closed set {lean}`F`. -/
theorem IsGoodRateFunction.exists_isMinOn [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    ∃ x ∈ F, IsMinOn I F x := by
  by_cases hfin : ∃ x ∈ F, I x < ∞
  · obtain ⟨x₁, hx₁, hlt⟩ := hfin
    -- Minimize `I` on a compact sublevel set within `F`; the minimum is global.
    have hK : IsCompact {x ∈ F | I x ≤ I x₁} :=
      (hI.isCompact_sublevel _ hlt.ne).inter_left hF
    have hKne : {x ∈ F | I x ≤ I x₁}.Nonempty := ⟨x₁, Set.mem_sep_iff.2 ⟨hx₁, le_rfl⟩⟩
    obtain ⟨x₀, hx₀, hmin⟩ :=
      (hI.lowerSemicontinuous.lowerSemicontinuousOn _).exists_isMinOn hKne hK
    obtain ⟨hx₀F, hx₀I⟩ := Set.mem_sep_iff.1 hx₀
    exact ⟨x₀, hx₀F, (isMinOn_sublevel_iff hx₀I).1 hmin⟩
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, isMinOn_iff.mpr (fun y hy => ?_)⟩
    have hyI : ∞ ≤ I y := le_of_not_gt fun hlt => hfin ⟨y, hy, hlt⟩
    exact le_top.trans hyI

/-- A good rate function attains its infimum over every nonempty closed set {lean}`F`. -/
theorem IsGoodRateFunction.exists_eq_biInf [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    ∃ x ∈ F, I x = ⨅ y ∈ F, I y := by
  obtain ⟨x, hx, hmin⟩ := hI.exists_isMinOn hF hne
  exact ⟨x, hx, (iInf_subtype'.trans (hmin.iInf_eq hx)).symm⟩

/-- A good rate function is bounded away from $`0` on a closed set containing none of its zeros:
if the set is nonempty, its infimum there is attained, hence positive. -/
theorem IsGoodRateFunction.biInf_pos [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) {F : Set X} (hF : IsClosed F) (hzero : ∀ x ∈ F, I x ≠ 0) :
    0 < ⨅ x ∈ F, I x := by
  refine pos_iff_ne_zero.2 fun hd => ?_
  have hne : F.Nonempty := Set.ne_empty_iff_nonempty.1 fun he =>
    ENNReal.zero_ne_top (by simpa only [he, iInf_emptyset] using hd.symm)
  obtain ⟨x, hxF, hx⟩ := hI.exists_eq_biInf hF hne
  exact hzero x hxF (hx.trans hd)

/-- A good rate function multiplied by a nonzero constant is good. For finite {lean}`c` its sublevel
at $`\alpha` is the sublevel of the original function at $`\alpha / c`; for $`c = \infty` every
finite sublevel is the zero set of the original function. -/
theorem IsGoodRateFunction.const_mul [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) {c : ℝ≥0∞} (hc0 : c ≠ 0) :
    IsGoodRateFunction fun x => c * I x := by
  rcases eq_or_ne c ∞ with rfl | hc
  · -- `∞ * I` is the indicator, with value `∞`, of the open set where `I` is positive.
    have hind : (fun x => ∞ * I x) = (I ⁻¹' Set.Ioi 0).indicator fun _ => ∞ := by
      ext x
      simp [ENNReal.top_mul', Set.indicator, pos_iff_ne_zero]
    refine ⟨hind ▸ (hI.lowerSemicontinuous.isOpen_preimage 0).lowerSemicontinuous_indicator
      zero_le, fun α hα => ?_⟩
    convert hI.isCompact_sublevel 0 ENNReal.zero_ne_top using 3 with x
    rw [ENNReal.top_mul']
    split_ifs with h <;> simp [h, hα]
  refine ⟨(ENNReal.continuous_const_mul hc).comp_lowerSemicontinuous hI.lowerSemicontinuous
    fun _ _ h => mul_le_mul_right h c, fun α hα => ?_⟩
  convert hI.isCompact_sublevel (α / c) (ENNReal.div_ne_top hα hc0) using 3 with x
  rw [ENNReal.le_div_iff_mul_le (.inl hc0) (.inl hc), mul_comm]

/-- The family $`\mu i`, $`i` along the filter {lean}`l`, satisfies a large deviation principle with
inverse speed {lean}`ε` and rate function {lean}`I`. The rate function is lower semicontinuous, and
the bounds are $`-\inf_G I \le \liminf(\varepsilon, i) \cdot \log(\mu(i, G))` for open $`G` and
$`\limsup(\varepsilon, i) \cdot \log(\mu(i, F)) \le -\inf_F I` for closed $`F`. -/
structure HasLDP [TopologicalSpace X] [MeasurableSpace X] (l : Filter ι) (ε : ι → ℝ≥0)
    (μ : ι → Measure X) (I : X → ℝ≥0∞) : Prop where
  lowerSemicontinuous : LowerSemicontinuous I
  lower_bound : ∀ G : Set X, IsOpen G →
    -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤
      liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l
  upper_bound : ∀ F : Set X, IsClosed F →
    limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤
      -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal)

/-- A large deviation principle forces the inverse speed to be eventually positive: at a zero
inverse speed the empty set would have rate $`0` instead of {lean}`(⊥ : EReal)`. -/
theorem HasLDP.eventually_pos [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) :
    ∀ᶠ i in l, 0 < ε i :=
  ENNReal.eventually_pos_of_limsup_coe_mul_log_lt_zero <|
    (h.upper_bound ∅ isClosed_empty).trans_lt (by simp)

/-- A large deviation principle depends only on the measures eventually along {lean}`l`: it passes
to every family {lean}`ν` with $`\mu i = \nu i` eventually. -/
theorem HasLDP.congr [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    {μ ν : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) (hμν : μ =ᶠ[l] ν) :
    HasLDP l ε ν I := by
  have hlog (A : Set X) : (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i A)) =ᶠ[l]
      fun i => ((ε i : ℝ) : EReal) * ENNReal.log (ν i A) :=
    hμν.mono fun i hi => by simp only [hi]
  exact ⟨h.lowerSemicontinuous, fun G hG => (h.lower_bound G hG).trans_eq (liminf_congr (hlog G)),
    fun F hF => (limsup_congr (hlog F)).symm.trans_le (h.upper_bound F hF)⟩

end TauCeti.Probability
