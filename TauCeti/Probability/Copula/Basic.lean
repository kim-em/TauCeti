/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Uniform.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Copulas and the Fréchet-Hoeffding bounds

A random vector is a probability measure $`\nu` on $`\iota \to \mathbb{R}` for a finite index type
$`\iota`, with the coordinatewise order, so that {name}`Set.Iic` $`x` is the lower orthant
$`\{y \mid \forall i,\ y(i) \le x(i)\}` and $`\nu(\operatorname{Iic}(x))` is the joint distribution
function. The $`i`-th margin is the image law $`\operatorname{map}(\nu, y \mapsto y(i))`, with
distribution function {name}`ProbabilityTheory.cdf`.

## Main definitions

* {forward}`TauCeti.IsCopula`: a probability measure on $`\iota \to \mathbb{R}` whose margins are
  all the uniform law on $`[0, 1]`;
* {forward}`TauCeti.IsCopulaOf`: a copula of a law $`\nu` in the sense of Sklar's identity;
* {forward}`TauCeti.comonotoneLaw`: the joint law of the quantile functions of the laws $`\mu i`
  read off one uniform variable on the open unit interval;
* {forward}`TauCeti.frechetLower`: the lower Fréchet-Hoeffding bound
  $`\max\left(\sum_i u(i) - (d - 1), 0\right)` with $`d` equal to {name}`Fintype.card` of $`\iota`;
* {forward}`MeasureTheory.Measure.countermonotoneLaw`: the joint law of the quantiles of $`\mu_1`
  and $`\mu_2` at $`U` and at $`1 - U`, for one uniform variable $`U` on the open unit interval.

## Main statements

* {forward}`MeasureTheory.Measure.measureReal_Iic_le_cdf_map`,
  {forward}`MeasureTheory.Measure.frechetLower_le_measureReal_Iic` and their conjunction
  {forward}`MeasureTheory.Measure.frechetHoeffding_bounds`: the Fréchet-Hoeffding bounds
  $`W(F(x)) \le H(x) \le F(i)(x(i))` for every law on $`\iota \to \mathbb{R}`;
* {forward}`TauCeti.map_eval_comonotoneLaw` and {forward}`TauCeti.measureReal_comonotoneLaw_Iic`:
  the comonotone law has joint distribution function
  $`x \mapsto \min_i \operatorname{cdf}(\mu(i), x(i))`, and its $`i`-th margin is $`\mu i` when
  $`\mu i` is a probability measure;
* {forward}`MeasureTheory.Measure.measureReal_countermonotoneLaw_Iic`: the countermonotone law, the
  joint law of the quantiles of $`U` and $`1 - U`, has joint distribution function
  $`\max(\operatorname{cdf}(\mu_1, x_0) + \operatorname{cdf}(\mu_2, x_1) - 1, 0)`;
* {forward}`MeasureTheory.Measure.map_eval_zero_countermonotoneLaw` and
  {forward}`MeasureTheory.Measure.map_eval_one_countermonotoneLaw`: the margins of the
  countermonotone law of probability measures $`\mu_1` and $`\mu_2` are $`\mu_1` and $`\mu_2`;
* {forward}`TauCeti.frechetHoeffding_attained`: the conjunction of the three attainment
  statements.

## References

* P. Embrechts, F. Lindskog and A. McNeil, *Modelling dependence with copulas and applications
  to risk management*, preprint, ETH Zürich, 10 September 2001
  (people.math.ethz.ch/~embrecht/ftp/copchapter.pdf); published in *Handbook of Heavy Tailed
  Distributions in Finance*, Elsevier, 2003, pp. 329-384, doi:10.1016/B978-044450896-6.50010-8.
  Thm 2.3, p. 5 (preprint), for the bounds for copulas.
* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls*, preprint, ETH Zürich, November 1998
  (people.math.ethz.ch/~embrecht/ftp/pitfalls.pdf). (12), p. 13, and Thm 4, p. 24, for the
  bounds for joint laws; Thm 2, p. 14, for the attainment in two coordinates.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {ι : Type*}

/-! ### Definitions and their basic API -/

/-- A *copula*: a probability measure on $`\iota \to \mathbb{R}` every margin of which is the
uniform law on $`[0, 1]`. For nonempty {lean}`ι` the first condition follows from the second; for
empty {lean}`ι` it makes the Dirac measure at the unique point the only copula. -/
def IsCopula [_hι : Finite ι] (C : Measure (ι → ℝ)) : Prop :=
  IsProbabilityMeasure C ∧ ∀ i, C.map (fun u ↦ u i) = volume.restrict (Icc (0 : ℝ) 1)

/-- Unfolding lemma for {name}`TauCeti.IsCopula`. -/
theorem isCopula_iff [Finite ι] {C : Measure (ι → ℝ)} :
    IsCopula C ↔
      IsProbabilityMeasure C ∧ ∀ i, C.map (fun u ↦ u i) = volume.restrict (Icc (0 : ℝ) 1) :=
  Iff.rfl

/-- A copula is a probability measure. -/
theorem IsCopula.isProbabilityMeasure [Finite ι] {C : Measure (ι → ℝ)} (hC : IsCopula C) :
    IsProbabilityMeasure C :=
  hC.1

/-- Every margin of a copula is the uniform law on $`[0, 1]`. -/
theorem IsCopula.map_eval [Finite ι] {C : Measure (ι → ℝ)} (hC : IsCopula C) (i : ι) :
    C.map (fun u ↦ u i) = volume.restrict (Icc (0 : ℝ) 1) :=
  hC.2 i

/-- Every margin of a copula has the identity as its distribution function on $`[0, 1]`. -/
theorem IsCopula.cdf_map_eval [Finite ι] {C : Measure (ι → ℝ)} (hC : IsCopula C) (i : ι) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : cdf (C.map fun u ↦ u i) t = t := by
  rw [hC.map_eval i]
  exact Probability.cdf_volume_restrict_Icc_zero_one ht

/-- {lean}`C` is a *copula of the law* {lean}`ν` (Sklar's identity): {lean}`C` is a copula and the
joint distribution function of {lean}`ν` at $`x` is the distribution function of {lean}`C` at the
vector of marginal distribution function values
$`\operatorname{cdf}(\operatorname{map}(\nu, y \mapsto y(i)), x(i))`. -/
def IsCopulaOf [Finite ι] (C ν : Measure (ι → ℝ)) : Prop :=
  IsCopula C ∧ ∀ x : ι → ℝ,
    ν.real (Iic x) = C.real (Iic fun i ↦ cdf (ν.map fun y ↦ y i) (x i))

/-- Unfolding lemma for {name}`TauCeti.IsCopulaOf`. -/
theorem isCopulaOf_iff [Finite ι] {C ν : Measure (ι → ℝ)} :
    IsCopulaOf C ν ↔ IsCopula C ∧ ∀ x : ι → ℝ,
      ν.real (Iic x) = C.real (Iic fun i ↦ cdf (ν.map fun y ↦ y i) (x i)) :=
  Iff.rfl

/-- A copula of a law is a copula. -/
theorem IsCopulaOf.isCopula [Finite ι] {C ν : Measure (ι → ℝ)} (h : IsCopulaOf C ν) :
    IsCopula C :=
  h.1

/-- Sklar's identity for a copula of a law. -/
theorem IsCopulaOf.measureReal_Iic [Finite ι] {C ν : Measure (ι → ℝ)} (h : IsCopulaOf C ν)
    (x : ι → ℝ) :
    ν.real (Iic x) = C.real (Iic fun i ↦ cdf (ν.map fun y ↦ y i) (x i)) :=
  h.2 x

/-- The *comonotone law* of a family of laws $`\mu i` on $`\mathbb{R}`: the joint law of the
quantile functions {lean}`fun i ↦ (μ i).quantile` read off one uniform variable on the open unit
interval. For probability measures $`\mu i` its margins are the $`\mu i`
({forward}`map_eval_comonotoneLaw`). -/
def comonotoneLaw (μ : ι → Measure ℝ) : Measure (ι → ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun t i ↦ (μ i).quantile t

/-- Unfolding lemma for {name}`TauCeti.comonotoneLaw`. -/
theorem comonotoneLaw_def (μ : ι → Measure ℝ) :
    comonotoneLaw μ = (volume.restrict (Ioo (0 : ℝ) 1)).map fun t i ↦ (μ i).quantile t :=
  (rfl)

/-- The comonotone law of any family of laws on $`\mathbb{R}` is a probability measure, being a
pushforward of the uniform law on the open unit interval. -/
instance isProbabilityMeasure_comonotoneLaw (μ : ι → Measure ℝ) :
    IsProbabilityMeasure (comonotoneLaw μ) := by
  rw [comonotoneLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval fun i ↦ (μ i).measurable_quantile).aemeasurable).2 inferInstance

/-- The {lean}`i`-th margin of the comonotone law is {lean}`μ i`, by inverse transform sampling. -/
@[simp]
theorem map_eval_comonotoneLaw (μ : ι → Measure ℝ) (i : ι) [IsProbabilityMeasure (μ i)] :
    (comonotoneLaw μ).map (fun y ↦ y i) = μ i := by
  rw [comonotoneLaw_def, Measure.map_map (measurable_pi_apply i) (by fun_prop)]
  exact (μ i).map_quantile_volume_Ioo

/-- The comonotone law of the uniform law on $`[0, 1]` in each coordinate is a copula. -/
theorem isCopula_comonotoneLaw_uniform [Finite ι] :
    IsCopula (comonotoneLaw fun _ : ι ↦ volume.restrict (Icc (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact ⟨inferInstance, fun i ↦ map_eval_comonotoneLaw _ i⟩

/-- The *lower Fréchet-Hoeffding bound* $`W(u) = \max\left(\sum_i u(i) - (d - 1), 0\right)` with
$`d` equal to {name}`Fintype.card` of $`\iota`, computed in $`\mathbb{R}`. -/
def frechetLower [Fintype ι] (u : ι → ℝ) : ℝ :=
  max (∑ i, u i - ((Fintype.card ι : ℝ) - 1)) 0

/-- Unfolding lemma for {name}`TauCeti.frechetLower`. -/
theorem frechetLower_def [Fintype ι] (u : ι → ℝ) :
    frechetLower u = max (∑ i, u i - ((Fintype.card ι : ℝ) - 1)) 0 :=
  (rfl)

/-- The lower Fréchet-Hoeffding bound is nonnegative. -/
theorem frechetLower_nonneg [Fintype ι] (u : ι → ℝ) : 0 ≤ frechetLower u := by
  rw [frechetLower_def]
  exact le_max_right _ _

/-- In two coordinates, $`W(u) = \max(u(0) + u(1) - 1, 0)`. -/
@[simp]
theorem frechetLower_fin_two (u : Fin 2 → ℝ) : frechetLower u = max (u 0 + u 1 - 1) 0 := by
  rw [frechetLower_def, Fin.sum_univ_two, Fintype.card_fin]
  norm_num

/-! ### The Fréchet-Hoeffding bounds -/

/-- *The upper Fréchet-Hoeffding bound.* The outer mass {lean}`ν.real (Iic x)` of the orthant below
{lean}`x` is at most each marginal distribution function at {lean}`x i`. For an arbitrary index type
{lean}`ι` this orthant need not be measurable. For a finite {lean}`ι` and a probability law
{lean}`ν`, the left side is the joint distribution function of {lean}`ν` at {lean}`x`. -/
theorem _root_.MeasureTheory.Measure.measureReal_Iic_le_cdf_map (ν : Measure (ι → ℝ))
    [IsZeroOrProbabilityMeasure ν] (x : ι → ℝ) (i : ι) :
    ν.real (Iic x) ≤ cdf (ν.map fun y ↦ y i) (x i) := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | _
  · exact (measureReal_zero_apply _).trans_le (cdf_nonneg _ _)
  rw [Measure.cdf_map ν _ (measurable_pi_apply i).aemeasurable]
  exact measureReal_mono fun y hy ↦ hy i

variable [Fintype ι]

/-- *The lower Fréchet-Hoeffding bound.* The joint distribution function of a law on
$`\iota \to \mathbb{R}` is at least $`W` of the vector of its marginal distribution functions. -/
theorem _root_.MeasureTheory.Measure.frechetLower_le_measureReal_Iic (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] (x : ι → ℝ) :
    frechetLower (fun i ↦ cdf (ν.map fun y ↦ y i) (x i)) ≤ ν.real (Iic x) := by
  rw [frechetLower_def]
  refine max_le ?_ measureReal_nonneg
  have hIic : Iic x = ⋂ i, (fun y : ι → ℝ ↦ y i) ⁻¹' Iic (x i) := by
    ext y
    simp [Pi.le_def]
  simp_rw [Measure.cdf_map ν _ (measurable_pi_apply _).aemeasurable, hIic]
  simpa using ν.sum_measureReal_sub_le_measureReal_iInter fun i ↦
    (measurableSet_Iic.preimage (measurable_pi_apply i)).nullMeasurableSet

/-- *The Fréchet-Hoeffding bounds.* For every law {lean}`ν` on $`\iota \to \mathbb{R}` with marginal
distribution functions $`F(i)` and every {lean}`x`, $`W(F(x)) \le H(x) \le F(i)(x(i))` for each
$`i`. -/
theorem _root_.MeasureTheory.Measure.frechetHoeffding_bounds (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] (x : ι → ℝ) :
    frechetLower (fun i ↦ cdf (ν.map fun y ↦ y i) (x i)) ≤ ν.real (Iic x) ∧
      ∀ i, ν.real (Iic x) ≤ cdf (ν.map fun y ↦ y i) (x i) :=
  ⟨ν.frechetLower_le_measureReal_Iic x, ν.measureReal_Iic_le_cdf_map x⟩

/-! ### Attainment of the bounds -/

/-- *The comonotone law attains the upper bound.* For nonempty {lean}`ι`, the joint distribution
function of the comonotone law of the laws $`\mu i` is
$`x \mapsto \min_i \operatorname{cdf}(\mu(i), x(i))`. Its $`i`-th coordinate has margin $`\mu i`
when $`\mu i` is a probability measure ({name}`map_eval_comonotoneLaw`). -/
theorem measureReal_comonotoneLaw_Iic [Nonempty ι] (μ : ι → Measure ℝ) (x : ι → ℝ) :
    (comonotoneLaw μ).real (Iic x)
      = Finset.univ.inf' Finset.univ_nonempty fun i ↦ cdf (μ i) (x i) := by
  set m := Finset.univ.inf' Finset.univ_nonempty fun i ↦ cdf (μ i) (x i) with hm_def
  have hm0 : 0 ≤ m := Finset.le_inf' _ _ fun i _ ↦ cdf_nonneg _ _
  have hm1 : m ≤ 1 :=
    (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary ι))).trans (cdf_le_one _ _)
  have hmeas : Measurable fun t i ↦ (μ i).quantile t := by fun_prop
  have hset : (fun t i ↦ (μ i).quantile t) ⁻¹' Iic x ∩ Ioo 0 1 = Ioc 0 m ∩ Ioo 0 1 := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Ioo, and_congr_left_iff,
      Pi.le_def]
    rintro ⟨ht0, ht1⟩
    simp only [Measure.quantile_le_iff _ ht0 ht1, ht0, true_and, hm_def, Finset.le_inf'_iff,
      Finset.mem_univ, forall_const]
  rw [measureReal_def, comonotoneLaw_def, Measure.map_apply hmeas measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hmeas), hset,
    TauCeti.volume_Ioc_inter_Ioo_of_le_of_le le_rfl hm1, sub_zero, ENNReal.toReal_ofReal hm0]

omit [Fintype ι] in
/-- The comonotone copula with uniform margins on $`[0, 1]` is a copula of its own law: on
$`[0, 1]` the distribution function of the uniform law is the identity. -/
theorem isCopulaOf_comonotoneLaw_uniform [Finite ι] :
    IsCopulaOf (comonotoneLaw fun _ : ι ↦ volume.restrict (Icc (0 : ℝ) 1))
      (comonotoneLaw fun _ : ι ↦ volume.restrict (Icc (0 : ℝ) 1)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨isCopula_comonotoneLaw_uniform, fun x ↦
      congrArg _ (congrArg Iic (Subsingleton.elim _ _))⟩
  have := Fintype.ofFinite ι
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨isCopula_comonotoneLaw_uniform, fun x ↦ ?_⟩
  simp only [map_eval_comonotoneLaw, measureReal_comonotoneLaw_Iic,
    Probability.cdf_volume_restrict_Icc_zero_one ⟨cdf_nonneg _ _, cdf_le_one _ _⟩]

/-- The *countermonotone law* of two laws {lean}`μ₁` and {lean}`μ₂` on $`\mathbb{R}`: the joint law
of the quantile of {lean}`μ₁` at a uniform level $`t` on the open unit interval and the quantile of
{lean}`μ₂` at $`1 - t`. For probability measures its margins are {lean}`μ₁` and {lean}`μ₂`
({forward (full := MeasureTheory.Measure.map_eval_zero_countermonotoneLaw)}`map_eval_zero_countermonotoneLaw`,
{forward (full := MeasureTheory.Measure.map_eval_one_countermonotoneLaw)}`map_eval_one_countermonotoneLaw`).
-/
def _root_.MeasureTheory.Measure.countermonotoneLaw (μ₁ μ₂ : Measure ℝ) : Measure (Fin 2 → ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun t ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)]

/-- Unfolding lemma for {name}`MeasureTheory.Measure.countermonotoneLaw`. -/
theorem _root_.MeasureTheory.Measure.countermonotoneLaw_def (μ₁ μ₂ : Measure ℝ) :
    μ₁.countermonotoneLaw μ₂ =
      (volume.restrict (Ioo (0 : ℝ) 1)).map fun t ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)] :=
  (rfl)

/-- The map {lean}`fun t : ℝ ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)]` pushing the uniform law
forward to {name}`MeasureTheory.Measure.countermonotoneLaw` is measurable. -/
theorem _root_.MeasureTheory.Measure.measurable_countermonotoneLaw_map (μ₁ μ₂ : Measure ℝ) :
    Measurable fun t : ℝ ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)] := by
  refine Measurable.of_eval fun i ↦ ?_
  fin_cases i
  · exact μ₁.measurable_quantile
  · exact μ₂.measurable_quantile.comp (measurable_const.sub measurable_id)

/-- The countermonotone law of any two laws on $`\mathbb{R}` is a probability measure, being a
pushforward of the uniform law on the open unit interval. -/
instance _root_.MeasureTheory.Measure.isProbabilityMeasure_countermonotoneLaw
    (μ₁ μ₂ : Measure ℝ) : IsProbabilityMeasure (μ₁.countermonotoneLaw μ₂) :=
  (Measure.isProbabilityMeasure_map_iff
    (μ₁.measurable_countermonotoneLaw_map μ₂).aemeasurable).2 inferInstance

/-- The first margin of the countermonotone law of {lean}`μ₁` and {lean}`μ₂` is {lean}`μ₁`, by
inverse transform sampling. -/
@[simp]
theorem _root_.MeasureTheory.Measure.map_eval_zero_countermonotoneLaw (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] : (μ₁.countermonotoneLaw μ₂).map (fun y ↦ y 0) = μ₁ := by
  rw [Measure.countermonotoneLaw_def,
    Measure.map_map (measurable_pi_apply 0) (μ₁.measurable_countermonotoneLaw_map μ₂)]
  exact μ₁.map_quantile_volume_Ioo

/-- The second margin of the countermonotone law of {lean}`μ₁` and {lean}`μ₂` is {lean}`μ₂`: the
reflection $`t \mapsto 1 - t` preserves the uniform law on the open unit interval. -/
@[simp]
theorem _root_.MeasureTheory.Measure.map_eval_one_countermonotoneLaw (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₂] : (μ₁.countermonotoneLaw μ₂).map (fun y ↦ y 1) = μ₂ := by
  have hrefl := volume.measurePreserving_sub_left_restrict (1 : ℝ) (s := Ioo 0 1) (t := Ioo 0 1)
    fun t ↦ by simp only [mem_Ioo, sub_pos, sub_lt_self_iff, and_comm]
  conv_rhs => rw [← μ₂.map_quantile_volume_Ioo, ← hrefl.map_eq,
    Measure.map_map μ₂.measurable_quantile hrefl.measurable]
  rw [Measure.countermonotoneLaw_def,
    Measure.map_map (measurable_pi_apply 1) (μ₁.measurable_countermonotoneLaw_map μ₂)]
  simp only [Function.comp_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- *Joint distribution function of the countermonotone law.* For any measures {lean}`μ₁` and
{lean}`μ₂` on $`\mathbb{R}`, the countermonotone law of {lean}`μ₁` and {lean}`μ₂`, the joint law of
{lean}`μ₁.quantile` at $`U` and {lean}`μ₂.quantile` at $`1 - U` for $`U` uniform on the open unit
interval, has joint distribution function {forward_lean}`max (cdf μ₁ x₀ + cdf μ₂ x₁ - 1) 0`. When
{lean}`μ₁` and {lean}`μ₂` are probability measures, so that they are its margins
({name (full := MeasureTheory.Measure.map_eval_zero_countermonotoneLaw)}`map_eval_zero_countermonotoneLaw`,
{name (full := MeasureTheory.Measure.map_eval_one_countermonotoneLaw)}`map_eval_one_countermonotoneLaw`),
this is the lower Fréchet-Hoeffding bound {name}`frechetLower` of the two marginal distribution
functions ({name}`frechetLower_fin_two`): the countermonotone law attains it. -/
@[simp]
theorem _root_.MeasureTheory.Measure.measureReal_countermonotoneLaw_Iic (μ₁ μ₂ : Measure ℝ)
    (x : Fin 2 → ℝ) :
    (μ₁.countermonotoneLaw μ₂).real (Iic x) = max (cdf μ₁ (x 0) + cdf μ₂ (x 1) - 1) 0 := by
  have hmeas := μ₁.measurable_countermonotoneLaw_map μ₂
  have hset : (fun t : ℝ ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)]) ⁻¹' Iic x ∩ Ioo 0 1
      = Icc (1 - cdf μ₂ (x 1)) (cdf μ₁ (x 0)) ∩ Ioo 0 1 := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_Ioo, and_congr_left_iff,
      Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro ⟨ht0, ht1⟩
    rw [Measure.quantile_le_iff _ ht0 ht1, Measure.quantile_le_iff _ (sub_pos.2 ht1) (by linarith),
      sub_le_comm, and_comm]
  have hae : Icc (1 - cdf μ₂ (x 1)) (cdf μ₁ (x 0)) ∩ Ioo 0 1
      =ᵐ[volume] Ioc (1 - cdf μ₂ (x 1)) (cdf μ₁ (x 0)) ∩ Ioo 0 1 :=
    Ioc_ae_eq_Icc.symm.inter .rfl
  rw [measureReal_def, Measure.countermonotoneLaw_def, Measure.map_apply hmeas measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hmeas), hset, measure_congr hae,
    TauCeti.volume_Ioc_inter_Ioo_of_le_of_le (by linarith [cdf_le_one μ₂ (x 1)])
      (cdf_le_one _ _), ENNReal.toReal_ofReal']
  congr 1
  ring

/-- *Attainment of the Fréchet-Hoeffding bounds.* The comonotone law with margins $`\mu i` has
margins $`\mu i` and joint distribution function $`\min_i \operatorname{cdf}(\mu(i), x(i))`; for two
coordinates the countermonotone law, the joint law of the quantiles of $`U` and $`1 - U`, has joint
distribution function {forward_lean}`max (cdf μ₁ x₀ + cdf μ₂ x₁ - 1) 0`. -/
theorem frechetHoeffding_attained [Nonempty ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (μ₁ μ₂ : Measure ℝ) :
    ((∀ i, (comonotoneLaw μ).map (fun y ↦ y i) = μ i) ∧
      ∀ x : ι → ℝ, (comonotoneLaw μ).real (Iic x) =
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ cdf (μ i) (x i)) ∧
    ∀ x : Fin 2 → ℝ,
      (μ₁.countermonotoneLaw μ₂).real (Iic x) = max (cdf μ₁ (x 0) + cdf μ₂ (x 1) - 1) 0 :=
  ⟨⟨fun i ↦ map_eval_comonotoneLaw μ i, measureReal_comonotoneLaw_Iic μ⟩,
    μ₁.measureReal_countermonotoneLaw_Iic μ₂⟩

end TauCeti
