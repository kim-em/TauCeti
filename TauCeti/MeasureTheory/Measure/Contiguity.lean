/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Contiguity of families of measures

For measures $`P(i)`, $`Q(i)` on measurable spaces $`\Omega i` indexed by $`i : \iota` and a filter
$`l` on $`\iota`, the family $`Q` is _contiguous_ with respect to $`P` along $`l` (Le Cam's
$`Q \triangleleft P`) when every family of measurable sets $`A(i)` with $`P(i)(A(i)) \to 0` along
$`l` also has $`Q(i)(A(i)) \to 0`. The masses are compared through
{name (full := MeasureTheory.Measure.real)}`Measure.real`, so the notion is meant for finite
measures; the sample spaces may vary with $`i`, as they do for the laws of samples of growing size.

Contiguity is reflexive and transitive, and it holds in both directions when the total variation
distance between $`P(i)` and $`Q(i)` tends to zero. Under contiguity, convergence in
$`P`-probability to a constant implies convergence in $`Q`-probability; no measurability of the
random elements is needed. Finally, if every $`Q(i)` is absolutely continuous with respect to
$`P(i)` and the likelihood ratios $`\operatorname{dQ}(i) / \operatorname{dP}(i)` are uniformly
integrable, in the sense that the mass $`Q(i)` puts where
$`\operatorname{dQ}(i) / \operatorname{dP}(i) > C` is small uniformly in $`i` for large $`C`, then
$`Q` is contiguous with respect to $`P`. This is a sufficient condition for Le Cam's first lemma
(cf. van der Vaart, Lemma 6.4): uniform integrability of the likelihood ratios gives its condition
(iii), hence (i). The proof is the bound
$`Q(i)(A) \le C \cdot P(i)(A) + Q(i)\{\operatorname{dQ}(i) / \operatorname{dP}(i) > C\}`.

## Main definitions

* {forward (full := TauCeti.IsContiguous)}`TauCeti.IsContiguous` applied to $`l`, $`P` and $`Q`:
  $`Q` is contiguous with respect to $`P` along $`l`.

## Main results

* {forward}`TauCeti.IsContiguous.refl`, {forward}`TauCeti.IsContiguous.trans`: contiguity is a
  preorder.
* {forward}`TauCeti.isContiguous_of_tendsto_tvDist`: $`\operatorname{tvDist}(P(i), Q(i)) \to 0`
  gives contiguity.
* {forward}`TauCeti.IsContiguous.tendstoInProbability`: contiguity transfers convergence in
  probability to a constant from $`P` to $`Q`.
* {forward}`TauCeti.isContiguous_of_absolutelyContinuous_of_uniformlyIntegrable`: absolute
  continuity with uniformly integrable likelihood ratios gives contiguity.

The definition adapts the fixed-space, sequential
{forward (full := TauCeti.IsContiguous)}`IsContiguous` of B. Braams,
[bjbraams/lean-CKSD](https://github.com/bjbraams/lean-CKSD), file CKSD/Asymptotics/Basic.lean,
{url}`https://github.com/bjbraams/lean-CKSD`, to varying spaces and an arbitrary filter.

## References

* A. W. van der Vaart, _Asymptotic Statistics_, Cambridge University Press, 1998, §6.2,
  Definition 6.3 and Lemma 6.4, pp. 87–88.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- Contiguity of {lean}`Q` with respect to {lean}`P` along the filter {lean}`l`, on varying sample
spaces: every family of measurable sets $`A(i)` with $`P(i)(A(i)) \to 0` along {lean}`l` has
$`Q(i)(A(i)) \to 0`. The masses are the real masses {name}`Measure.real`. -/
def IsContiguous {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (l : Filter ι)
    (P Q : (i : ι) → Measure (Ω i)) : Prop :=
  ∀ A : (i : ι) → Set (Ω i), (∀ i, MeasurableSet (A i)) →
    Tendsto (fun i ↦ (P i).real (A i)) l (𝓝 0) → Tendsto (fun i ↦ (Q i).real (A i)) l (𝓝 0)

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {l : Filter ι}
  {P Q R : (i : ι) → Measure (Ω i)}

/-- The defining property of {name}`IsContiguous`. -/
theorem isContiguous_iff :
    IsContiguous l P Q ↔ ∀ A : (i : ι) → Set (Ω i), (∀ i, MeasurableSet (A i)) →
      Tendsto (fun i ↦ (P i).real (A i)) l (𝓝 0) →
        Tendsto (fun i ↦ (Q i).real (A i)) l (𝓝 0) :=
  Iff.rfl

variable (l P) in
/-- Every family of measures is contiguous with respect to itself. -/
@[refl]
theorem IsContiguous.refl : IsContiguous l P P :=
  fun _ _ h ↦ h

/-- Contiguity is transitive: {lean}`IsContiguous l Q R` (that is, $`R \triangleleft Q`) and
$`Q \triangleleft P` give {lean}`IsContiguous l P R` (that is, $`R \triangleleft P`). -/
theorem IsContiguous.trans (hPQ : IsContiguous l P Q) (hQR : IsContiguous l Q R) :
    IsContiguous l P R :=
  fun A hA h ↦ hQR A hA (hPQ A hA h)

/-- If the total variation distance between finite measures $`P(i)` and $`Q(i)` tends to zero along
{lean}`l`, then {lean}`Q` is contiguous with respect to {lean}`P` (and, by symmetry of the
hypothesis, {lean}`P` with respect to {lean}`Q`). -/
theorem isContiguous_of_tendsto_tvDist [∀ i, IsFiniteMeasure (P i)]
    [∀ i, IsFiniteMeasure (Q i)] (h : Tendsto (fun i ↦ tvDist (P i) (Q i)) l (𝓝 0)) :
    IsContiguous l P Q := by
  intro A hA hP
  have hdiff : Tendsto (fun i ↦ (Q i).real (A i) - (P i).real (A i)) l (𝓝 0) :=
    squeeze_zero_norm (fun i ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact abs_measureReal_sub_le_tvDist (hA i)) h
  simpa using hdiff.add hP

/-- *Contiguity transfers convergence in probability.* If {lean}`Q` is contiguous with respect to
{lean}`P` along {lean}`l`, the measures $`Q(i)` are finite, and $`X(i)` converges to {lean}`c` in
{lean}`P`-probability, then $`X(i)` converges to {lean}`c` in {lean}`Q`-probability. The random
elements need not be measurable. -/
theorem IsContiguous.tendstoInProbability [∀ i, IsFiniteMeasure (Q i)]
    (h : IsContiguous l P Q) {E : Type*} [Dist E] {X : ∀ i, Ω i → E} {c : E}
    (hX : TendstoInProbability P X l c) : TendstoInProbability Q X l c := by
  rw [tendstoInProbability_iff_dist] at hX ⊢
  intro ε hε
  -- measurable hulls of the deviation events, with the same `P`-masses
  set T : (i : ι) → Set (Ω i) := fun i ↦ toMeasurable (P i) {ω | ε ≤ dist (X i ω) c}
  have hT : Tendsto (fun i ↦ (P i).real (T i)) l (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, T, measure_toMeasurable,
      ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hX ε hε)
  have hQ : Tendsto (fun i ↦ Q i (T i)) l (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal (h T (fun i ↦ measurableSet_toMeasurable _ _) hT)).congr
        fun i ↦ ofReal_measureReal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQ (fun _ ↦ bot_le)
    fun i ↦ measure_mono (subset_toMeasurable _ _)

/-- *Contiguity from uniformly integrable likelihood ratios*, a sufficient condition from Le Cam's
first lemma (cf. van der Vaart, Lemma 6.4): uniform integrability of the likelihood ratios gives its
condition (iii), hence (i). Let $`P(i)`, $`Q(i)` be finite measures with $`Q i \ll P i`. If for
every $`\varepsilon > 0` there is a $`C` such that $`Q(i)` puts mass at most $`\varepsilon` on
$`\{\operatorname{dQ}(i) / \operatorname{dP}(i) > C\}` for every $`i`, then {lean}`Q` is contiguous
with respect to {lean}`P` along every filter. -/
theorem isContiguous_of_absolutelyContinuous_of_uniformlyIntegrable {ι : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (l : Filter ι) (P Q : (i : ι) → Measure (Ω i))
    [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)] (hac : ∀ i, Q i ≪ P i)
    (hui : ∀ ε > 0, ∃ C : ℝ≥0, ∀ i, (Q i).real {ω | (C : ℝ≥0∞) < (Q i).rnDeriv (P i) ω} ≤ ε) :
    IsContiguous l P Q := by
  intro A hA hP
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun i ↦ ha.trans_le measureReal_nonneg,
    fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := hui (ε / 2) (half_pos hε)
  have hCP : Tendsto (fun i ↦ (C : ℝ) * (P i).real (A i)) l (𝓝 0) := by
    simpa using hP.const_mul (C : ℝ)
  filter_upwards [(tendsto_order.1 hCP).2 (ε / 2) (half_pos hε)] with i hi
  -- the bound `Q i (A i) ≤ C P i (A i) + Q i {dQ i / dP i > C}`
  linarith [Measure.measureReal_le_mul_add_measureReal_lt_rnDeriv (hac i) (hA i) C, hC i]

end TauCeti
