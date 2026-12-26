/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.LegendreRate
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.Probability.LargeDeviations.Chernoff
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper bound in Cramér's theorem on the real line

Let $`\nu` be a probability law on $`\mathbb{R}`, with no moment assumption, and let $`M_n` be the
mean of $`n + 1` independent observations from $`\nu`, with law
$`\operatorname{sampleMeanLaw}(\nu, n)`. For an arbitrary, possibly nonmeasurable, set $`F`, the
value $`\operatorname{sampleMeanLaw}(\nu, n)(F)` is the outer probability that $`M_n \in F`. Write
$`I` = {name}`TauCeti.Probability.legendreRate` of {name}`MeasureTheory.Measure.logMGF` of $`\nu`
for the Cramér rate. This file proves the upper half of Cramér's theorem: every set $`F`, in
particular every closed one, satisfies
$`\limsup_n (n + 1)^{-1} \log(\operatorname{sampleMeanLaw}(\nu, n)(F)) \le -\inf_F I`, in the form
of the closed-set bound of {name}`TauCeti.Probability.HasLDP` at the inverse speed $`(n + 1)^{-1}`.
It comes from a bound valid for every $`n`: if $`I \ge c` on $`F`, then
$`\operatorname{sampleMeanLaw}(\nu, n)(F) \le 2 \exp(-(n + 1) c)`.

## Main results

* {forward}`MeasureTheory.Measure.sampleMeanLaw_le_two_mul_ofReal_exp`: if the Cramér rate is at
  least $`c` on a set $`F`, then $`\operatorname{sampleMeanLaw}(\nu, n)(F) \le 2 \exp(-(n + 1) c)`
  for every $`n`.
* {forward}`MeasureTheory.Measure.limsup_coe_mul_log_sampleMeanLaw_le`: the upper bound of Cramér's
  theorem, for every set and so in particular for closed sets.

## Implementation notes

Dembo and Zeitouni split according to the position of the mean, which here may be infinite or
undefined. Instead, for $`c > 0`, each point $`x` with $`I(x) > c` has a slope $`t` with
$`t x - \operatorname{logMGF}(\nu, t) > c`; the points with such a slope $`t \ge 0` form an open set
$`U`, and those with a slope $`t \le 0` an open set $`V`, so $`F \subseteq U \cup V`. By inner
regularity, the probability of $`U` is the supremum of those of its compact subsets; a nonempty one
lies above its least point, which is in $`U`, so Chernoff's bound beyond that point gives
probability at most $`\exp(-(n + 1)(c))`. Symmetrically for $`V`, using greatest points. If the rate
is only at least $`c` on $`F`, this bound holds at every level below $`c`, and so at $`c` by
continuity.

## References

* A. Dembo and O. Zeitouni, _Large Deviations Techniques and Applications_, second edition,
  Springer, 1998, Theorem 2.2.3 and its proof.
-/

public section

noncomputable section

open Filter Topology MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory.Measure

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ}

/-- The points $`x` at which some slope $`t \in S` and some real bound $`r` on {lean}`ν.logMGF` at
$`t` give $`c < t x - r`. Chernoff's bound makes the half-lines beyond such a point exponentially
unlikely. -/
private def slopeSet (ν : Measure ℝ) (c : ℝ) (S : Set ℝ) : Set ℝ :=
  {x | ∃ t ∈ S, ∃ r : ℝ, ν.logMGF t ≤ r ∧ c < t * x - r}

omit [IsProbabilityMeasure ν] in
private theorem isOpen_slopeSet (S : Set ℝ) : IsOpen (slopeSet ν c S) := by
  have h : slopeSet ν c S = ⋃ t ∈ S, ⋃ r ∈ {r : ℝ | ν.logMGF t ≤ r}, {x | c < t * x - r} := by
    ext x
    simp [slopeSet]
  rw [h]
  exact isOpen_biUnion fun t _ ↦ isOpen_biUnion fun r _ ↦ isOpen_lt continuous_const
    (by fun_prop)

/-- Chernoff's bound beyond a point of {name}`slopeSet`: if {lean}`q ∈ slopeSet ν c S` and every
point of {lean}`A` lies beyond {lean}`q` for all slopes in {lean}`S`, then the outer probability
{lean}`ν.sampleMeanLaw n A` that $`M_n \in A` is at most $`\exp(-(n + 1)(c))`. -/
private theorem sampleMeanLaw_le_of_mem_slopeSet {S : Set ℝ} {q : ℝ} (hq : q ∈ slopeSet ν c S)
    {A : Set ℝ} (hA : ∀ t ∈ S, ∀ y ∈ A, t * q ≤ t * y) (n : ℕ) :
    ν.sampleMeanLaw n A ≤ ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c))) := by
  obtain ⟨t, ht, r, hr, hc⟩ := hq
  rw [← EReal.exp_coe, ← ENNReal.log_le_log_iff, EReal.log_exp]
  refine (log_sampleMeanLaw_le_of_logMGF_le ν hr (a := t * q)
    (fun y hy ↦ by rw [Real.inner_apply]; exact hA t ht y hy) n).trans (EReal.coe_le_coe_iff.2 ?_)
  have hn : (0 : ℝ) ≤ (n + 1 : ℕ) := by positivity
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hn (by linarith : r - t * q + c ≤ 0)]

omit [IsProbabilityMeasure ν] in
/-- For $`c \ge 0`, every point where the Cramér rate exceeds {lean}`c` has a slope of one sign or
the other witnessing it. -/
private theorem mem_slopeSet_union (hc : 0 ≤ c) {x : ℝ}
    (hx : (c : EReal) < legendreRate ν.logMGF x) :
    x ∈ slopeSet ν c (Ici 0) ∪ slopeSet ν c (Iic 0) := by
  obtain ⟨t, ht⟩ : ∃ t, (c : EReal) < (⟪t, x⟫ : EReal) - ν.logMGF t := by
    by_contra! h
    exact hx.not_ge (coe_legendreRate_le_iff.2 ⟨EReal.coe_nonneg.2 hc, h⟩)
  rw [Real.inner_apply, lt_iff_lt_of_le_iff_le EReal.coe_sub_le_comm,
    ← EReal.coe_sub] at ht
  obtain ⟨r, hr, hrx⟩ := EReal.exists_between_coe_real ht
  have hmem (S : Set ℝ) (htS : t ∈ S) : x ∈ slopeSet ν c S :=
    ⟨t, htS, r, hr.le, by linarith [EReal.coe_lt_coe_iff.1 hrx]⟩
  rcases le_total 0 t with h0 | h0
  · exact .inl (hmem _ h0)
  · exact .inr (hmem _ h0)

/-- The open set {lean}`slopeSet ν c S` has probability at most $`\exp(-(n + 1)(c))` under the
sample mean when every nonempty compact set has a point lying, for all slopes in {lean}`S`, below
all its other points: by inner regularity it suffices to bound its compact subsets, each of which
lies beyond such a point of {lean}`slopeSet ν c S`. -/
private theorem sampleMeanLaw_slopeSet_le {S : Set ℝ}
    (hS : ∀ K : Set ℝ, IsCompact K → K.Nonempty → ∃ q ∈ K, ∀ t ∈ S, ∀ y ∈ K, t * q ≤ t * y)
    (n : ℕ) :
    ν.sampleMeanLaw n (slopeSet ν c S) ≤ ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c))) := by
  rw [(isOpen_slopeSet S).measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKS ↦ iSup_le fun hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨q, hq, hqK⟩ := hS K hK hne
  exact sampleMeanLaw_le_of_mem_slopeSet (hKS hq) hqK n

/-- Cramér's bound for every {lean}`n` when the rate exceeds {lean}`c` at every point of {lean}`F`.
-/
private theorem sampleMeanLaw_le_two_mul_ofReal_exp_of_lt {F : Set ℝ}
    (hFc : ∀ x ∈ F, (c : EReal) < legendreRate ν.logMGF x) (n : ℕ) :
    ν.sampleMeanLaw n F ≤ 2 * ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c))) := by
  rcases le_or_gt c 0 with hc | hc
  · -- For `c ≤ 0` the right side is at least `2`.
    have hnc : 0 ≤ -((n + 1 : ℕ) * c) :=
      neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc)
    calc ν.sampleMeanLaw n F ≤ 1 := prob_le_one
      _ ≤ 2 * 1 := by norm_num
      _ ≤ 2 * ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c))) := by
          gcongr
          exact ENNReal.one_le_ofReal.2 (Real.one_le_exp hnc)
  set e := ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c)))
  calc ν.sampleMeanLaw n F ≤ ν.sampleMeanLaw n (slopeSet ν c (Ici 0) ∪ slopeSet ν c (Iic 0)) :=
        measure_mono fun x hx ↦ mem_slopeSet_union hc.le (hFc x hx)
    _ ≤ ν.sampleMeanLaw n (slopeSet ν c (Ici 0)) + ν.sampleMeanLaw n (slopeSet ν c (Iic 0)) :=
        measure_union_le _ _
    _ ≤ e + e := add_le_add
        (sampleMeanLaw_slopeSet_le (fun K hK hne ↦
          let ⟨q, hq, hqK⟩ := hK.exists_isLeast hne
          ⟨q, hq, fun _ ht _ hy ↦ mul_le_mul_of_nonneg_left (hqK hy) ht⟩) n)
        (sampleMeanLaw_slopeSet_le (fun K hK hne ↦
          let ⟨q, hq, hqK⟩ := hK.exists_isGreatest hne
          ⟨q, hq, fun _ ht _ hy ↦ mul_le_mul_of_nonpos_left (hqK hy) ht⟩) n)
    _ = 2 * e := (two_mul e).symm

/-- *Cramér's bound for every {lean}`n`.* If the Cramér rate {lean}`legendreRate ν.logMGF` is at
least {lean}`c` at every point of a set {lean}`F`, not necessarily measurable, then for every
{lean}`n` the outer probability {lean}`ν.sampleMeanLaw n F` that the mean $`M_n` of $`n + 1`
independent observations from {lean}`ν` lies in {lean}`F` is at most
{lean}`2 * ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c)))`. No moment assumption on {lean}`ν`, and
no topological assumption on {lean}`F`, is needed. -/
theorem sampleMeanLaw_le_two_mul_ofReal_exp {F : Set ℝ}
    (hFc : ∀ x ∈ F, (c : EReal) ≤ legendreRate ν.logMGF x) (n : ℕ) :
    ν.sampleMeanLaw n F ≤ 2 * ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c))) := by
  -- The bound holds at every level `c' < c`, and its right side is continuous in the level.
  have hcont : Continuous fun c' : ℝ ↦ 2 * ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c'))) :=
    (ENNReal.continuous_const_mul ENNReal.ofNat_ne_top).comp
      (ENNReal.continuous_ofReal.comp (by fun_prop))
  refine ge_of_tendsto (((hcont.tendsto c).mono_left nhdsWithin_le_nhds :
    Tendsto _ (𝓝[<] c) _)) (eventually_nhdsWithin_of_forall fun c' (hc' : c' < c) ↦ ?_)
  exact sampleMeanLaw_le_two_mul_ofReal_exp_of_lt
    (fun x hx ↦ (EReal.coe_lt_coe_iff.2 hc').trans_le (hFc x hx)) n

/-- *The upper bound of Cramér's theorem on $`\mathbb{R}`.* For every probability law {lean}`ν` on
$`\mathbb{R}`, with no moment assumption, and every set {lean}`F`, not necessarily measurable, the
outer probabilities $`\operatorname{sampleMeanLaw}(\nu, n)(F)` that the mean $`M_n` of $`n + 1`
independent observations from {lean}`ν` lies in {lean}`F` satisfy
$`\limsup_n (n + 1)^{-1} \log(\operatorname{sampleMeanLaw}(\nu, n)(F)) \le -\inf_F \operatorname{legendreRate}(\operatorname{logMGF}(\nu))`.
For closed {lean}`F` this is the closed-set bound of a large deviation principle at the inverse
speed $`(n + 1)^{-1}`.
-/
theorem limsup_coe_mul_log_sampleMeanLaw_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (F : Set ℝ) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (ν.sampleMeanLaw n F))
        atTop ≤ -((⨅ x ∈ F, legendreRate ν.logMGF x : ℝ≥0∞) : EReal) := by
  have hε : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  -- A real `z > -inf_F I` gives the level `c = -z`, below the rate at every point of `F`.
  have hFc : ∀ x ∈ F, ((-z : ℝ) : EReal) < legendreRate ν.logMGF x := fun x hx ↦ by
    rw [EReal.coe_neg]
    exact (EReal.neg_lt_comm.1 hz).trans_le
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ hx))
  calc limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
        ENNReal.log (ν.sampleMeanLaw n F)) atTop
      ≤ limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          ENNReal.log (2 * ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * -z))))) atTop :=
        TauCeti.ENNReal.limsup_coe_mul_log_mono
          (.of_forall (sampleMeanLaw_le_two_mul_ofReal_exp fun x hx ↦ (hFc x hx).le))
    _ = limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          ENNReal.log (ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * -z))))) atTop :=
        TauCeti.ENNReal.limsup_coe_mul_log_const_mul hε two_ne_zero ENNReal.ofNat_ne_top _
    _ = z := by
        refine (limsup_congr (.of_forall fun n ↦ ?_)).trans (limsup_const (z : EReal))
        simpa [mul_comm, div_inv_eq_mul] using
          TauCeti.ENNReal.coe_mul_log_ofReal_exp_div_mul
            (e := ((n + 1 : ℕ) : ℝ≥0)⁻¹) (by positivity) z 1

end MeasureTheory.Measure
