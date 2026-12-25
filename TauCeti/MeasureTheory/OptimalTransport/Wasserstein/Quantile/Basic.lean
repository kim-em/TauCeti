/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Quantile
import TauCeti.MeasureTheory.Measure.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The monotone quantile coupling of two real laws

Two probability laws on $`\mathbb{R}` are simultaneously represented by their quantile functions:
each is the law of its own quantile function under the uniform law on the open unit interval.
Reading the two quantile functions off the _same_ uniform variable produces the *monotone coupling*

{forward_lean (ns := MeasureTheory.Measure)}`(μ : MeasureTheory.Measure ℝ).quantileCoupling (ν : MeasureTheory.Measure ℝ) = (MeasureTheory.volume.restrict (Set.Ioo 0 1)).map fun t ↦ (μ.quantile t, ν.quantile t)`,

the classical monotone rearrangement of the two laws: both coordinates are nondecreasing functions
of one and the same variable, by {name}`MeasureTheory.Measure.monotoneOn_quantile`. It is a genuine
transport plan of $`\mu` and $`\nu`, and its transport objective for the ground distance of
$`\mathbb{R}` is the $`L^p (0,1)` distance of the two quantile functions. Every $`p`-Wasserstein
distance of two real laws is therefore at most that explicit one-dimensional integral.

The reverse inequality — that the monotone coupling is optimal, so that the bound below is an
identity for every exponent $`1 \le p \le \infty` — is a rearrangement inequality for the costs
$`|x - y|^p`, proved in
{module -checked}`TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement` as
{name (scope := "TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement")}`TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub`.

## Main definitions

* {forward}`MeasureTheory.Measure.quantileCoupling` — the monotone coupling of two real laws.

## Main statements

* {forward}`MeasureTheory.Measure.isCoupling_quantileCoupling` — the monotone coupling is a
  transport plan;
* {forward}`MeasureTheory.Measure.ae_fst_le_snd_quantileCoupling` — it is concentrated on ordered
  pairs whenever the cdfs are ordered;
* {forward}`MeasureTheory.Measure.quantileCoupling_Iic_prod_Ioi` — its mass on a quadrant
  {forward_lean (ns := Set)}`Set.Iic (a : ℝ) ×ˢ Set.Ioi (b : ℝ)` is the positive part of
  $`\operatorname{cdf}(\mu, a) - \operatorname{cdf}(\nu, b)`;
* {forward}`TauCeti.eLpNorm_edist_quantileCoupling` — its transport objective is the $`L^p (0,1)`
  distance of the two quantile functions;
* {forward}`TauCeti.wassersteinEDist_le_eLpNorm_quantile_sub` — the resulting upper bound on the
  Wasserstein distance of two real laws.

## References

* C. Villani, _Topics in Optimal Transportation_, GSM 58, AMS 2003, §2.2, where the monotone
  rearrangement of two real laws is built from the quantile functions.
* F. Santambrogio, _Optimal Transport for Applied Mathematicians_, Birkhäuser 2015, §2.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The *monotone coupling* of two laws on $`\mathbb{R}`: the joint law of the two quantile
functions read off a single uniform variable on the open unit interval. Both coordinates are
nondecreasing in that variable, which is what makes the plan the monotone rearrangement of the two
laws. -/
def quantileCoupling (μ ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun t ↦ (μ.quantile t, ν.quantile t)

/-- The monotone coupling is the pushforward of the uniform law along the pair of quantile
functions. The definition's body is not exposed, so this is the lemma downstream modules should
rewrite with. -/
theorem quantileCoupling_def (μ ν : Measure ℝ) :
    quantileCoupling μ ν
      = (volume.restrict (Ioo (0 : ℝ) 1)).map fun t ↦ (μ.quantile t, ν.quantile t) := (rfl)

/-- The monotone coupling is a transport plan of the two laws: inverse transform sampling
identifies each of its marginals. -/
theorem isCoupling_quantileCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : TauCeti.IsCoupling (quantileCoupling μ ν) μ ν where
  fst_eq := by
    rw [Measure.fst, quantileCoupling_def, Measure.map_map measurable_fst (by fun_prop)]
    exact μ.map_quantile_volume_Ioo
  snd_eq := by
    rw [Measure.snd, quantileCoupling_def, Measure.map_map measurable_snd (by fun_prop)]
    exact ν.map_quantile_volume_Ioo

/-- The monotone coupling of any two laws on $`\mathbb{R}` is a probability measure, being a
pushforward of the uniform law on the open unit interval. -/
instance isProbabilityMeasure_quantileCoupling (μ ν : Measure ℝ) :
    IsProbabilityMeasure (quantileCoupling μ ν) := by
  rw [quantileCoupling_def]
  infer_instance

/-- Exchanging the coordinates of the monotone coupling of {lean}`μ` and {lean}`ν` gives the
monotone coupling of {lean}`ν` and {lean}`μ`. -/
@[simp]
theorem map_swap_quantileCoupling (μ ν : Measure ℝ) :
    (μ.quantileCoupling ν).map Prod.swap = ν.quantileCoupling μ := by
  rw [quantileCoupling_def, quantileCoupling_def, map_map measurable_swap (by fun_prop)]
  simp only [Function.comp_def, Prod.swap_prod_mk]

/-- If the cdfs are ordered, the common-uniform quantile coupling is concentrated on ordered
pairs. Thus the stochastic comparison is realized by random variables satisfying $`X \le Y` almost
surely. -/
theorem ae_fst_le_snd_quantileCoupling (μ ν : Measure ℝ) (h : ∀ x, cdf ν x ≤ cdf μ x) :
    ∀ᵐ z ∂μ.quantileCoupling ν, z.1 ≤ z.2 := by
  rw [quantileCoupling_def]
  refine (ae_map_iff (by fun_prop) (measurableSet_le measurable_fst measurable_snd)).2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact (cdf_le_iff_quantile_le μ ν).1 h u hu.1 hu.2

/-- *The monotone coupling on a quadrant.* The monotone coupling of two real laws gives the quadrant
{lean}`Iic a ×ˢ Ioi b` the positive part of the gap {lean}`cdf μ a - cdf ν b`: the uniform levels
$`t` with $`\operatorname{quantile}(\mu, t) \le a` and $`b < \operatorname{quantile}(\nu, t)` are
those with $`\operatorname{cdf}(\nu, b) < t \le \operatorname{cdf}(\mu, a)`. -/
@[simp]
theorem quantileCoupling_Iic_prod_Ioi (μ ν : Measure ℝ) (a b : ℝ) :
    μ.quantileCoupling ν (Iic a ×ˢ Ioi b) = ENNReal.ofReal (cdf μ a - cdf ν b) := by
  have hmeas : MeasurableSet (Iic a ×ˢ Ioi b) := measurableSet_Iic.prod measurableSet_Ioi
  rw [quantileCoupling_def, map_apply (by fun_prop) hmeas,
    restrict_apply (hmeas.preimage (by fun_prop))]
  have hset : (fun t ↦ (μ.quantile t, ν.quantile t)) ⁻¹' (Iic a ×ˢ Ioi b) ∩ Ioo 0 1
      = Ioc (cdf ν b) (cdf μ a) ∩ Ioo 0 1 := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, mem_Ioi, mem_Ioc, mem_Ioo,
      and_congr_left_iff]
    rintro ⟨ht0, ht1⟩
    rw [quantile_le_iff μ ht0 ht1, lt_quantile_iff ν ht0 ht1, and_comm]
  rw [hset, TauCeti.volume_Ioc_inter_Ioo_of_le_of_le (cdf_nonneg ν b) (cdf_le_one μ a)]

end MeasureTheory.Measure

namespace TauCeti

/-- The transport objective of the monotone coupling is the $`L^p (0,1)` distance of the two
quantile functions. -/
theorem eLpNorm_edist_quantileCoupling (p : ℝ≥0∞) (μ ν : Measure ℝ) :
    eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) p (μ.quantileCoupling ν)
      = eLpNorm (fun t ↦ μ.quantile t - ν.quantile t) p (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hq : Measurable fun t ↦ (μ.quantile t, ν.quantile t) := by fun_prop
  rw [Measure.quantileCoupling_def,
    eLpNorm_map_measure measurable_edist.aestronglyMeasurable hq.aemeasurable]
  exact eLpNorm_congr_eNorm_ae (measurable_edist.comp hq).aestronglyMeasurable (by fun_prop)
    (.of_forall fun t ↦ by simp [Function.comp_apply, eDist_eq_eNorm_sub])

/-- The {lean}`p`-Wasserstein distance of two real laws is at most the $`L^p (0,1)` distance of
their quantile functions, the transport objective of the monotone coupling. -/
theorem wassersteinEDist_le_eLpNorm_quantile_sub (p : ℝ≥0∞) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist p μ ν
      ≤ eLpNorm (fun t ↦ μ.quantile t - ν.quantile t) p (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (wassersteinEDist_le (μ.isCoupling_quantileCoupling ν) p).trans_eq
    (eLpNorm_edist_quantileCoupling p μ ν)

end TauCeti
