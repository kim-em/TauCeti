/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Probability.Independence.Lattice
import scripts.DocRoles

set_option doc.verso true

/-!
# The extremes of a finite independent family

Let $`X : \iota \to \Omega \to \mathbb{R}` be an independent family over a nonempty finite index
type, with member $`X(i)` having law $`\mu i`. This file computes the law of the two extremes of the
family: the maximum $`\max_{i} X(i)(\omega)` and the minimum
$`\min_{i} X(i)(\omega)`. Their cumulative distribution functions are
the product of the marginal cdfs and one minus the product of their survival probabilities.

For an identically distributed family with common law $`\mu`, writing
$`d = \operatorname{card}(\iota)`, these specialize to $`(\operatorname{cdf}(\mu, x))^d` and
$`1 - (1 - \operatorname{cdf}(\mu, x))^d`, and at an interior probability level $`u \in (0, 1)`
their lower quantiles are $`\operatorname{quantile}(\mu, u^{d^{-1}})` and
$`\operatorname{quantile}(\mu, 1 - (1 - u)^{d^{-1}})` with no continuity or atomlessness assumption
on $`\mu`.

Both extremes are taken over {name}`Finset.univ` together with its nonemptiness proof, so neither
formula acquires the default value that an empty family would force on a {name}`Finset.sup` or a
{name}`Finset.inf`: $`d = 0` never occurs.

*One event identity does the work.* The maximum is at most $`x` exactly when every member is
({name}`Finset.sup'_le_iff`), and $`x` is below the minimum exactly when it is below every member
({name}`Finset.lt_inf'_iff`). Independence turns each of those intersections into the product of the
corresponding marginal probabilities. The minimum is then read off its complementary event, which is
why its formula has an outer subtraction. Only the order enters these identities, so the tail
probabilities
{forward (full := TauCeti.Probability.measure_setOf_max_le_indep)}`measure_setOf_max_le_indep` and
{forward (full := TauCeti.Probability.measure_setOf_lt_min_indep)}`measure_setOf_lt_min_indep`, and
their identically distributed forms, hold for families valued in any sup-semilattice, respectively
linear order, with closed lower rays {name}`Set.Iic` of $`x` and measurable open sets.

{forward (full := TauCeti.Probability.cdf_min_iid)}`cdf_min_iid` specialises to the exponential
family as
{name (scope := "TauCeti.Probability.Distributions.Exponential.Basic")}`TauCeti.Probability.hasLaw_min_iid_expMeasure`:
the minimum of $`d` i.i.d. exponentials of rate $`r` is exponential of rate $`d \cdot r`.

## Main results

* {forward}`TauCeti.Probability.cdf_max_indep`, {forward}`TauCeti.Probability.cdf_min_indep`,
  {forward}`TauCeti.Probability.cdf_map_max_pi`, {forward}`TauCeti.Probability.cdf_map_min_pi` — the
  cdfs of the extremes as products of the marginal cdfs or survival probabilities;
* {forward}`TauCeti.Probability.cdf_max_iid`, {forward}`TauCeti.Probability.cdf_min_iid` — the
  corresponding powers for a common marginal law;
* {forward}`TauCeti.Probability.quantile_map_max_pi`,
  {forward}`TauCeti.Probability.quantile_map_min_pi`,
  {forward}`TauCeti.Probability.quantile_max_iid`, {forward}`TauCeti.Probability.quantile_min_iid` —
  lower quantiles of iid sample maxima and minima at interior probability levels, atoms included.

The other order statistics are in
{module -checked}`TauCeti.Probability.Distributions.OrderStatistic.Basic`, where
{name (scope := "TauCeti.Data.Fin.Tuple.OrderStatistic")}`TauCeti.orderStatistic_zero` and
{name (scope := "TauCeti.Data.Fin.Tuple.OrderStatistic")}`TauCeti.orderStatistic_last` identify the
minimum and the maximum as the extreme order statistics.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

namespace Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Nonempty ι] {P : Measure Ω}

section Order

/-! ### Tail probabilities in an ordered space -/

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : Measure α} {μs : ι → Measure α} {X : ι → Ω → α}

/-- The maximum of a finite independent family in a sup-semilattice is at most {lean}`x` with
probability equal to the product of the marginal lower-tail probabilities. -/
theorem measure_setOf_max_le_indep [SemilatticeSup α] [ClosedIicTopology α]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : α) :
    P {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ x} =
      ∏ i, μs i (Iic x) := by
  -- The maximum is at most `x` exactly when every member is.
  have hset : {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ x}
      = ⋂ i ∈ (Finset.univ : Finset ι), X i ⁻¹' Iic x := by
    ext ω
    simp [Finset.sup'_le_iff]
  rw [hset,
    hindep.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => Iic x)
      fun i _ => measurableSet_Iic]
  exact Finset.prod_congr rfl fun i _ =>
    (hlaw i).measure_eq (p := fun y => y ≤ x) measurableSet_Iic

/-- The minimum of a finite independent family in a linear order exceeds {lean}`x` with probability
equal to the product of the marginal upper-tail probabilities. -/
theorem measure_setOf_lt_min_indep [LinearOrder α] [ClosedIicTopology α]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : α) :
    P {ω | x < Finset.univ.inf' Finset.univ_nonempty fun i => X i ω} =
      ∏ i, μs i (Ioi x) := by
  -- The minimum exceeds `x` exactly when every member does.
  have hset : {ω | x < Finset.univ.inf' Finset.univ_nonempty fun i => X i ω}
      = ⋂ i ∈ (Finset.univ : Finset ι), X i ⁻¹' Ioi x := by
    ext ω
    simp [Finset.lt_inf'_iff]
  rw [hset,
    hindep.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => Ioi x)
      fun i _ => measurableSet_Ioi]
  exact Finset.prod_congr rfl fun i _ =>
    (hlaw i).measure_eq (p := fun y => x < y) measurableSet_Ioi

/-- The maximum of an independent identically distributed finite family is at most {lean}`x` with
probability the {lean}`Fintype.card ι`-th power of the common lower-tail probability. -/
theorem measure_setOf_max_le_iid [SemilatticeSup α] [ClosedIicTopology α]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (x : α) :
    P {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ x}
      = μ (Iic x) ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    measure_setOf_max_le_indep (μs := fun _ : ι => μ) hindep hlaw x

/-- The minimum of an independent identically distributed finite family exceeds {lean}`x` with
probability the {lean}`Fintype.card ι`-th power of the common upper-tail probability. -/
theorem measure_setOf_lt_min_iid [LinearOrder α] [ClosedIicTopology α]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (x : α) :
    P {ω | x < Finset.univ.inf' Finset.univ_nonempty fun i => X i ω}
      = μ (Ioi x) ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    measure_setOf_lt_min_indep (μs := fun _ : ι => μ) hindep hlaw x

end Order

/-! ### Real-valued families -/

variable {μ : Measure ℝ} {μs : ι → Measure ℝ} {X : ι → Ω → ℝ}

/-- The real-valued lower-tail formula for the maximum of a finite independent family. -/
theorem measureReal_setOf_max_le_indep
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : ℝ) :
    P.real {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ x} =
      ∏ i, cdf (μs i) x := by
  have := hindep.isProbabilityMeasure
  have _ i : IsProbabilityMeasure (μs i) := (hlaw i).isProbabilityMeasure_iff.1 this
  rw [measureReal_def, measure_setOf_max_le_indep hindep hlaw x, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [← measureReal_def, ← cdf_eq_real]

/-- The real-valued upper-tail formula for the minimum of a finite independent family. -/
theorem measureReal_setOf_lt_min_indep
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : ℝ) :
    P.real {ω | x < Finset.univ.inf' Finset.univ_nonempty fun i => X i ω} =
      ∏ i, (1 - cdf (μs i) x) := by
  have := hindep.isProbabilityMeasure
  have _ i : IsProbabilityMeasure (μs i) := (hlaw i).isProbabilityMeasure_iff.1 this
  rw [measureReal_def, measure_setOf_lt_min_indep hindep hlaw x, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← measureReal_def, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
      ← cdf_eq_real]

/-- The minimum of a finite independent family is at most {lean}`x` with probability one minus the
product of the marginal upper-tail probabilities. -/
theorem measureReal_setOf_min_le_indep
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : ℝ) :
    P.real {ω | (Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) ≤ x} =
      1 - ∏ i, (1 - cdf (μs i) x) := by
  have := hindep.isProbabilityMeasure
  have hmin : AEMeasurable (fun ω => Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) P := by
    simp_rw [Finset.inf'_univ_eq_ciInf]
    exact AEMeasurable.iInf fun i => (hlaw i).aemeasurable
  rw [← measureReal_setOf_lt_min_indep hindep hlaw x,
    ← probReal_compl_eq_one_sub₀ (nullMeasurableSet_lt aemeasurable_const hmin)]
  simp only [compl_ofPred, not_lt]

/-- The real-valued form of {name}`TauCeti.Probability.measure_setOf_max_le_iid`: the maximum of
$`d` independent identically distributed variables has cumulative distribution function
{forward_lean}`(cdf μ x) ^ d`. -/
theorem measureReal_setOf_max_le_iid (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    P.real {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ x}
      = cdf μ x ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    measureReal_setOf_max_le_indep (μs := fun _ : ι => μ) hindep hlaw x

/-- The real-valued form of {name}`TauCeti.Probability.measure_setOf_lt_min_iid`: the minimum of
$`d` independent identically distributed variables exceeds {lean}`x` with probability
{forward_lean}`(1 - cdf μ x) ^ d`. -/
theorem measureReal_setOf_lt_min_iid (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    P.real {ω | x < Finset.univ.inf' Finset.univ_nonempty fun i => X i ω}
      = (1 - cdf μ x) ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    measureReal_setOf_lt_min_indep (μs := fun _ : ι => μ) hindep hlaw x

/-- The minimum of $`d` independent identically distributed variables has cumulative distribution
function {forward_lean}`1 - (1 - cdf μ x) ^ d`. -/
theorem measureReal_setOf_min_le_iid (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    P.real {ω | (Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) ≤ x}
      = 1 - (1 - cdf μ x) ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    measureReal_setOf_min_le_indep (μs := fun _ : ι => μ) hindep hlaw x

/-- The cdf of the maximum of a finite independent family is the product of the marginal cdfs. -/
theorem cdf_max_indep (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : ℝ) :
    cdf (P.map fun ω => Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) x =
      ∏ i, cdf (μs i) x := by
  have := hindep.isProbabilityMeasure
  have hmax : AEMeasurable (fun ω => Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) P := by
    simp_rw [Finset.sup'_univ_eq_ciSup]
    exact AEMeasurable.iSup fun i => (hlaw i).aemeasurable
  rw [cdf_eq_real, ← Iic_def, ← (hasLaw_map hmax).measureReal_eq measurableSet_Iic,
    measureReal_setOf_max_le_indep hindep hlaw x]

/-- The cdf of the minimum of a finite independent family is one minus the product of the
marginal survival probabilities. -/
theorem cdf_min_indep (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : ℝ) :
    cdf (P.map fun ω => Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) x =
      1 - ∏ i, (1 - cdf (μs i) x) := by
  have := hindep.isProbabilityMeasure
  have hmin : AEMeasurable (fun ω => Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) P := by
    simp_rw [Finset.inf'_univ_eq_ciInf]
    exact AEMeasurable.iInf fun i => (hlaw i).aemeasurable
  rw [cdf_eq_real, ← Iic_def, ← (hasLaw_map hmin).measureReal_eq measurableSet_Iic,
    measureReal_setOf_min_le_indep hindep hlaw x]

/-- The law of the maximum of $`d` independent identically distributed variables, in cumulative
distribution function form. -/
theorem cdf_max_iid (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    cdf (P.map fun ω => Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) x
      = cdf μ x ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    cdf_max_indep (μs := fun _ : ι => μ) hindep hlaw x

/-- The law of the minimum of $`d` independent identically distributed variables, in cumulative
distribution function form. -/
theorem cdf_min_iid (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    cdf (P.map fun ω => Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) x
      = 1 - (1 - cdf μ x) ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    cdf_min_indep (μs := fun _ : ι => μ) hindep hlaw x

/-- The cumulative distribution function of the coordinatewise maximum under a nonempty finite
product of real probability measures is the product of the marginal cumulative distribution
functions. Atoms are allowed. -/
@[simp]
theorem cdf_map_max_pi (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (x : ℝ) :
    cdf ((Measure.pi μ).map fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ z i) x =
      ∏ i, cdf (μ i) x :=
  cdf_max_indep (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
    (fun i ↦ (measurePreserving_eval μ i).hasLaw) x

/-- The cumulative distribution function of the coordinatewise minimum under a nonempty finite
product of real probability measures is one minus the product of the marginal survival
probabilities. Atoms are allowed. -/
@[simp]
theorem cdf_map_min_pi (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (x : ℝ) :
    cdf ((Measure.pi μ).map fun z ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ z i) x =
      1 - ∏ i, (1 - cdf (μ i) x) :=
  cdf_min_indep (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
    (fun i ↦ (measurePreserving_eval μ i).hasLaw) x

/-- *Lower quantile of the iid sample maximum.* For any real probability measure {lean}`μ` (atoms
and flat stretches included) and any interior level $`u \in (0, 1)`, the quantile of the
coordinatewise maximum of a nonempty finite iid product is
{lean}`μ.quantile (u ^ (Fintype.card ι : ℝ)⁻¹)`. -/
@[simp]
theorem quantile_map_max_pi [IsProbabilityMeasure μ] {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ((Measure.pi fun _ : ι ↦ μ).map
      fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ z i).quantile u =
      μ.quantile (u ^ (Fintype.card ι : ℝ)⁻¹) := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine Measure.quantile_eq_of_le_cdf_iff _ _ fun x ↦ ?_
  simp only [cdf_map_max_pi, Finset.prod_const, Finset.card_univ]
  rw [← Real.rpow_natCast (cdf μ x) (Fintype.card ι),
    ← Real.rpow_le_rpow_iff (Real.rpow_nonneg hu.1.le _) (cdf_nonneg μ x) hd,
    ← Real.rpow_mul hu.1.le, inv_mul_cancel₀ hd.ne', Real.rpow_one]

/-- *Lower quantile of the iid sample minimum.* For any real probability measure {lean}`μ` (atoms
and flat stretches included) and any interior level $`u \in (0, 1)`, the quantile of the
coordinatewise minimum of a nonempty finite iid product is
{lean}`μ.quantile (1 - (1 - u) ^ (Fintype.card ι : ℝ)⁻¹)`. -/
@[simp]
theorem quantile_map_min_pi [IsProbabilityMeasure μ] {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ((Measure.pi fun _ : ι ↦ μ).map
      fun z ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ z i).quantile u =
      μ.quantile (1 - (1 - u) ^ (Fintype.card ι : ℝ)⁻¹) := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
  refine Measure.quantile_eq_of_le_cdf_iff _ _ fun x ↦ ?_
  have hcdf1 : 0 ≤ 1 - cdf μ x := sub_nonneg.mpr (cdf_le_one μ x)
  simp only [cdf_map_min_pi, Finset.prod_const, Finset.card_univ]
  rw [le_sub_comm, ← Real.rpow_natCast (1 - cdf μ x) (Fintype.card ι),
    sub_le_comm, ← Real.rpow_le_rpow_iff hcdf1 (Real.rpow_nonneg hu1 _) hd,
    ← Real.rpow_mul hu1, inv_mul_cancel₀ hd.ne', Real.rpow_one]

/-- Random-variable form of {name}`TauCeti.Probability.quantile_map_max_pi` for a nonempty finite
iid family, with no continuity or atomlessness hypothesis. -/
theorem quantile_max_iid (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {u : ℝ}
    (hu : u ∈ Ioo 0 1) :
    (P.map fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω).quantile u =
      μ.quantile (u ^ (Fintype.card ι : ℝ)⁻¹) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure_iff.1 this
  rw [(hindep.hasLaw_sup' hlaw).map_eq, quantile_map_max_pi hu]

/-- Random-variable form of {name}`TauCeti.Probability.quantile_map_min_pi` for a nonempty finite
iid family, with no continuity or atomlessness hypothesis. -/
theorem quantile_min_iid (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {u : ℝ}
    (hu : u ∈ Ioo 0 1) :
    (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω).quantile u =
      μ.quantile (1 - (1 - u) ^ (Fintype.card ι : ℝ)⁻¹) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure_iff.1 this
  rw [(hindep.hasLaw_inf' hlaw).map_eq, quantile_map_min_pi hu]

end Probability

end TauCeti
