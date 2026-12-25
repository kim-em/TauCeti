/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# Total variation distance as a supremum over events

Mathlib's total variation distance {forward_lean}`MeasureTheory.etvDist μ ν` between finite measures
is the variation of the signed measure $`\mu - \nu` on the whole space. With this normalization the
distance between two probability measures lies in $`[0, 2]`: it is the signed-measure norm
$`\|\mu - \nu\|`, twice the distance $`\sup_A |\mu A - \nu A|` that some authors use instead.

This file expresses {forward_lean (ns := MeasureTheory)}`etvDist` through measurable events. It is
the sum of the largest excess $`\mu A - \nu A` and the largest excess $`\nu A - \mu A`, so eventwise
bounds

```
μ A ≤ ν A + c,    ν A ≤ μ A + d    (A measurable)
```

give {forward_lean (ns := MeasureTheory)}`etvDist μ ν ≤ c + d`. For finite measures of the same
total mass the two excesses agree, so {forward_lean (ns := MeasureTheory)}`etvDist μ ν ≤ 2 * c`
exactly when every measurable event satisfies $`\mu A \le \nu A + c`. These statements pin down the
factor of two relating the two conventions, and turn eventwise estimates into total-variation
estimates.

## Main declarations

* {forward}`MeasureTheory.abs_measureReal_sub_le_tvDist`: the real masses of a measurable event
  differ by at most {forward_lean (ns := MeasureTheory)}`tvDist μ ν`;
* {forward}`MeasureTheory.abs_measureReal_sub_le_tvDist_div_two`: for measures of the same finite
  total mass, the masses of every set differ by at most half the total variation distance;
* {forward}`MeasureTheory.sum_abs_measureReal_sub_le_tvDist`: the sum of the absolute differences
  over a finite measurable partition is at most {forward_lean (ns := MeasureTheory)}`tvDist μ ν`;
* {forward}`MeasureTheory.tvDist_div_two_le_one`: the normalized distance between probability
  measures is at most one;
* {forward}`MeasureTheory.etvDist_eq_totalVariation_toSignedMeasure_sub_univ`:
  {forward_lean (ns := MeasureTheory)}`etvDist μ ν` is the Hahn–Jordan total variation of the signed
  measure $`\mu - \nu` on the whole space;
* {forward}`MeasureTheory.etvDist_eq_posPart_univ_add_negPart_univ`:
  {forward_lean (ns := MeasureTheory)}`etvDist μ ν` is the total mass of the positive part of the
  Jordan decomposition of $`\mu - \nu` plus that of its negative part;
* {forward}`MeasureTheory.iSup_measure_sub_eq_iSup_measurableSet`,
  {forward}`MeasureTheory.measure_le_add_of_iSup_sub_le`: the supremum of $`\mu A - \nu A` over all
  sets agrees with the supremum over measurable events, so a measurable-event excess bound controls
  $`\mu A` on every set;
* {forward}`MeasureTheory.etvDist_eq_iSup_sub_add_iSup_sub`:
  {forward_lean (ns := MeasureTheory)}`etvDist μ ν` is the largest excess of $`\mu` over $`\nu` on
  an event plus the largest excess of $`\nu` over $`\mu`;
* {forward}`MeasureTheory.iSup_measure_sub_comm`,
  {forward}`MeasureTheory.etvDist_eq_two_mul_iSup_sub`: for finite measures of equal total mass, the
  two one-sided excesses agree and {forward_lean (ns := MeasureTheory)}`etvDist μ ν` is twice either
  of them;
* {forward}`MeasureTheory.etvDist_eq_two_mul_measure_univ_sub_inf`: for a finite measure and a
  measure of the same total mass, {forward_lean (ns := MeasureTheory)}`etvDist μ ν` is twice the
  mass of $`\mu` not shared with $`\nu`, the shared part being the infimum $`\mu \sqcap \nu`;
  {forward}`MeasureTheory.tvDist_eq_two_mul_measureReal_univ_sub_inf` is its real-valued form;
* {forward}`MeasureTheory.tvDist_div_two_le_of_smul_le`: if the probability measure $`\mu` dominates
  $`(1 - s) \cdot \nu` for the probability measure $`\nu`, then half their distance is at most $`s`;
* {forward}`MeasureTheory.etvDist_le_of_forall_le_add`: eventwise bounds in both directions bound
  the total variation distance;
* {forward}`MeasureTheory.etvDist_le_two_mul_iff`: for finite measures of equal total mass,
  {forward_lean (ns := MeasureTheory)}`etvDist μ ν ≤ 2 * c` if and only if every measurable event
  satisfies $`\mu A \le \nu A + c`; {forward}`MeasureTheory.tvDist_le_two_mul_iff` is its
  real-valued form;
* {forward}`MeasureTheory.tvDist_dirac_left`: the distance from a point mass to a probability
  measure is twice its mass outside the point.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- The total variation distance between probability measures, normalized by two, is at most one. -/
theorem tvDist_div_two_le_one [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν / 2 ≤ 1 := by
  apply (div_le_iff₀ (by norm_num)).mpr
  simpa [one_add_one_eq_two] using (tvDist_le_add (μ := μ) (ν := ν))

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- For arbitrary measures, the supremum of $`\mu A - \nu A` over all sets equals its supremum over
measurable events. -/
theorem iSup_measure_sub_eq_iSup_measurableSet (μ ν : Measure α) :
    (⨆ A : Set α, μ A - ν A) = ⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A := by
  refine le_antisymm (iSup_le fun A => ?_) (iSup₂_le fun A _ => le_iSup (fun B => μ B - ν B) A)
  calc
    μ A - ν A ≤ μ (toMeasurable ν A) - ν (toMeasurable ν A) := by
      rw [measure_toMeasurable]
      exact tsub_le_tsub_right (measure_mono (subset_toMeasurable ν A)) _
    _ ≤ ⨆ (B : Set α) (_ : MeasurableSet B), μ B - ν B :=
      le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) => μ B - ν B)
        (toMeasurable ν A) (measurableSet_toMeasurable ν A)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- Bounding the largest excess $`\mu B - \nu B` over measurable events $`B` by {lean}`c` implies
{lean}`μ A ≤ ν A + c` for every set {lean}`A`, measurable or not. -/
theorem measure_le_add_of_iSup_sub_le {c : ℝ≥0∞}
    (h : (⨆ (B : Set α) (_ : MeasurableSet B), μ B - ν B) ≤ c) (A : Set α) :
    μ A ≤ ν A + c := by
  rw [← iSup_measure_sub_eq_iSup_measurableSet, iSup_le_iff] at h
  exact tsub_le_iff_left.1 (h A)

/-- Total variation bounds the difference of the masses of each measurable event. -/
theorem abs_measureReal_sub_le_tvDist {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tvDist μ ν := by
  have h := (VectorMeasure.eNorm_measure_le_variation
    (μ.toSignedMeasure - ν.toSignedMeasure) s).trans (measure_mono (subset_univ s))
  rw [← VectorMeasure.etvDist, ← etvDist_eq_etvDist_toSignedMeasure] at h
  have hr := ENNReal.toReal_mono (etvDist_ne_top μ ν) h
  simpa only [_root_.sub_apply, Measure.toSignedMeasure_apply_measurable hs,
    toReal_eNorm, Real.norm_eq_abs, tvDist] using hr

/-- Total variation bounds the sum of the absolute mass differences over a finite measurable
partition of the whole space. -/
theorem sum_abs_measureReal_sub_le_tvDist
    (P : Finpartition (⟨univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := α)))) :
    ∑ p ∈ P.parts, |μ.real p - ν.real p| ≤ tvDist μ ν := by
  rw [← ENNReal.ofReal_le_ofReal_iff tvDist_nonneg, ofReal_tvDist,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _), etvDist_eq_iSup_finPartition_eNorm]
  simp only [← Real.eNorm_eq_ofReal_abs]
  exact le_iSup_of_le P le_rfl

/-- The total variation distance between finite measures is the Hahn–Jordan total variation of
the signed measure $`\mu - \nu` on the whole space, its signed-measure norm. -/
theorem etvDist_eq_totalVariation_toSignedMeasure_sub_univ :
    etvDist μ ν = (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation univ := by
  rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist,
    SignedMeasure.totalVariation_eq_variation]

/-- The total variation distance between finite measures is the total mass of the positive part
of the Jordan decomposition of $`\mu - \nu` plus the total mass of its negative part. -/
theorem etvDist_eq_posPart_univ_add_negPart_univ :
    etvDist μ ν = (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart univ +
      (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart univ := by
  rw [etvDist_eq_totalVariation_toSignedMeasure_sub_univ, SignedMeasure.totalVariation,
    _root_.add_apply]

/-- The total variation distance between finite measures is the largest excess $`\mu A - \nu A` over
measurable events plus the largest excess $`\nu A - \mu A`. -/
theorem etvDist_eq_iSup_sub_add_iSup_sub :
    etvDist μ ν = (⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A) +
      ⨆ (A : Set α) (_ : MeasurableSet A), ν A - μ A := by
  rw [etvDist_eq_totalVariation_toSignedMeasure_sub_univ,
    Measure.totalVariation_toSignedMeasure_sub_univ_eq_iSup_add_iSup]

omit [IsFiniteMeasure ν] in
/-- For a finite measure and a measure of the same total mass, the largest excess of {lean}`μ` over
{lean}`ν` equals the largest excess of {lean}`ν` over {lean}`μ`. -/
theorem iSup_measure_sub_comm (h : μ univ = ν univ) :
    (⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A) =
      ⨆ (A : Set α) (_ : MeasurableSet A), ν A - μ A := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  rw [← Measure.toJordanDecomposition_toSignedMeasure_sub_posPart_univ_eq_iSup,
    ← Measure.toJordanDecomposition_toSignedMeasure_sub_negPart_univ_eq_iSup,
    Measure.toJordanDecomposition_toSignedMeasure_sub_posPart_univ_eq_negPart_univ_iff.2 h]

omit [IsFiniteMeasure ν] in
/-- For a finite measure and a measure of the same total mass (e.g. two probability measures), the
total variation distance is twice the largest excess $`\mu A - \nu A` over measurable events. -/
theorem etvDist_eq_two_mul_iSup_sub (h : μ univ = ν univ) :
    etvDist μ ν = 2 * ⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  rw [etvDist_eq_totalVariation_toSignedMeasure_sub_univ,
    Measure.totalVariation_toSignedMeasure_sub_univ_eq_two_mul_iSup h]

omit [IsFiniteMeasure ν] in
/-- *Total variation and overlap.* For a finite measure {lean}`μ` and a measure {lean}`ν` of the
same total mass (e.g. two probability measures), the total variation distance is twice the mass of
{lean}`μ` that is not shared with {lean}`ν`, the shared part being the infimum $`\mu \sqcap \nu`. -/
theorem etvDist_eq_two_mul_measure_univ_sub_inf (h : μ univ = ν univ) :
    etvDist μ ν = 2 * (μ univ - (μ ⊓ ν) univ) := by
  rw [etvDist_eq_two_mul_iSup_sub h, Measure.inf_apply .univ]
  congr 1
  refine le_antisymm (iSup₂_le fun A hA => ?_) (tsub_le_iff_tsub_le.1 (le_sInf ?_))
  · -- Splitting `univ` into `Aᶜ`, measured by `μ`, and `A`, measured by `ν`.
    calc μ A - ν A = μ univ - (μ Aᶜ + ν A) := by
          rw [← tsub_tsub, ← measure_compl hA.compl (measure_ne_top μ _), compl_compl]
      _ ≤ μ univ - sInf {m | ∃ t, m = μ (t ∩ univ) + ν (tᶜ ∩ univ)} :=
          tsub_le_tsub_left (sInf_le (by exact ⟨Aᶜ, by simp⟩)) _
  · rintro _ ⟨t, rfl⟩
    refine tsub_le_iff_tsub_le.1 ?_
    rw [inter_univ, inter_univ, ← iSup_measure_sub_eq_iSup_measurableSet, ← tsub_tsub]
    exact le_iSup_of_le tᶜ
      (tsub_le_tsub_right (tsub_le_iff_left.2 (measure_univ_le_add_compl t)) _)

omit [IsFiniteMeasure ν] in
/-- The real-valued form of {name}`etvDist_eq_two_mul_measure_univ_sub_inf`: for a finite measure
{lean}`μ` and a measure {lean}`ν` of the same total mass, {lean}`tvDist μ ν` is twice the real mass
of {lean}`μ` not shared with {lean}`ν`. -/
theorem tvDist_eq_two_mul_measureReal_univ_sub_inf (h : μ univ = ν univ) :
    tvDist μ ν = 2 * (μ.real univ - (μ ⊓ ν).real univ) := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  rw [tvDist, etvDist_eq_two_mul_measure_univ_sub_inf h, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le ((inf_le_left : μ ⊓ ν ≤ μ) univ) (measure_ne_top μ univ)]
  simp [measureReal_def]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- *Total variation from a minorization.* If the probability measure {lean}`μ` dominates
$`(1 - s) \cdot \nu` for the probability measure {lean}`ν`, then half the total variation distance
between {lean}`μ` and {lean}`ν` is at most {lean}`s`: the common part $`\mu \sqcap \nu` has mass at
least $`1 - s`. The hypothesis forces $`0 \le s`. -/
theorem tvDist_div_two_le_of_smul_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℝ}
    (h : ENNReal.ofReal (1 - s) • ν ≤ μ) : tvDist μ ν / 2 ≤ s := by
  set c := ENNReal.ofReal (1 - s)
  -- Evaluating at `univ` gives `c ≤ 1`, so `c • ν` also lies below `ν`.
  have hc : c ≤ 1 := by simpa using h univ
  have hν : c • ν ≤ ν := Measure.le_iff'.2 fun A ↦ mul_le_of_le_one_left' hc
  -- The common part `μ ⊓ ν` dominates `c • ν`, so its mass is at least `1 - s`.
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hinf := ENNReal.toReal_mono (measure_ne_top _ univ) (le_inf h hν univ)
  rw [smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.toReal_ofReal', ← measureReal_def]
    at hinf
  linarith [le_max_left (1 - s) 0, probReal_univ (μ := μ),
    tvDist_eq_two_mul_measureReal_univ_sub_inf (μ := μ) (ν := ν) (by simp)]

/-- *Total variation from eventwise bounds.* If every measurable event has {lean}`μ`-mass at most
its {lean}`ν`-mass plus {lean}`c`, and {lean}`ν`-mass at most its {lean}`μ`-mass plus {lean}`d`,
then {lean}`etvDist μ ν ≤ c + d`. -/
theorem etvDist_le_of_forall_le_add {c d : ℝ≥0∞}
    (h₁ : ∀ A, MeasurableSet A → μ A ≤ ν A + c) (h₂ : ∀ A, MeasurableSet A → ν A ≤ μ A + d) :
    etvDist μ ν ≤ c + d := by
  rw [etvDist_eq_iSup_sub_add_iSup_sub]
  gcongr
  · exact iSup₂_le fun A hA => tsub_le_iff_left.2 (h₁ A hA)
  · exact iSup₂_le fun A hA => tsub_le_iff_left.2 (h₂ A hA)

omit [IsFiniteMeasure ν] in
/-- *Total variation as an eventwise bound.* For a finite measure and a measure of the same total
mass (e.g. two probability measures), {lean}`etvDist μ ν ≤ 2 * c` if and only if every measurable
event has {lean}`μ`-mass at most its {lean}`ν`-mass plus {lean}`c`. In other words,
{lean}`etvDist μ ν` is twice the distance $`\sup_A |\mu A - \nu A|`. -/
theorem etvDist_le_two_mul_iff (h : μ univ = ν univ) {c : ℝ≥0∞} :
    etvDist μ ν ≤ 2 * c ↔ ∀ A, MeasurableSet A → μ A ≤ ν A + c := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  rw [etvDist_eq_totalVariation_toSignedMeasure_sub_univ,
    Measure.totalVariation_toSignedMeasure_sub_univ_le_two_mul_iff h]

omit [IsFiniteMeasure ν] in
/-- For a finite measure and a measure of the same total mass (e.g. two probability measures), the
real masses of a set, measurable or not, differ by at most half the total variation distance: this
is the statistical normalization $`\sup_A |\mu A - \nu A|` of the distance. -/
theorem abs_measureReal_sub_le_tvDist_div_two (h : μ univ = ν univ) (s : Set α) :
    |μ.real s - ν.real s| ≤ tvDist μ ν / 2 := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  have key : ∀ (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν], μ univ = ν univ →
      μ.real s ≤ ν.real s + tvDist μ ν / 2 := by
    intro μ ν _ _ h
    -- Each measurable excess is at most half the distance, hence so is the excess on `s`.
    have h2 : μ s ≤ ν s + etvDist μ ν / 2 := measure_le_add_of_iSup_sub_le (by
      rw [etvDist_eq_two_mul_iSup_sub h, mul_div_assoc,
        ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]) s
    have hc : etvDist μ ν / 2 ≠ ∞ := ENNReal.div_ne_top (etvDist_ne_top μ ν) two_ne_zero
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top ν s, hc⟩) h2
    rwa [ENNReal.toReal_add (measure_ne_top ν s) hc, ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ← tvDist, ← measureReal_def, ← measureReal_def] at h3
  have h₁ := key μ ν h
  have h₂ := key ν μ h.symm
  rw [tvDist_comm] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [IsFiniteMeasure ν] in
/-- *Total variation as a real eventwise bound.* For a finite measure and a measure of the same
total mass (e.g. two probability measures), {lean}`tvDist μ ν ≤ 2 * c` if and only if every
measurable event has real {lean}`μ`-mass at most its real {lean}`ν`-mass plus {lean}`c`. This is the
real-valued form of {name}`etvDist_le_two_mul_iff`. -/
theorem tvDist_le_two_mul_iff (h : μ univ = ν univ) {c : ℝ} :
    tvDist μ ν ≤ 2 * c ↔ ∀ A, MeasurableSet A → μ.real A ≤ ν.real A + c := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  refine ⟨fun hc A _ ↦ ?_, fun hA ↦ ?_⟩
  · linarith [(abs_le.1 (abs_measureReal_sub_le_tvDist_div_two h A)).2]
  have hc : 0 ≤ c := by simpa using hA ∅ MeasurableSet.empty
  have key := (etvDist_le_two_mul_iff h (c := ENNReal.ofReal c)).2 fun A hA' ↦ by
    rw [← ofReal_measureReal (measure_ne_top μ A), ← ofReal_measureReal (measure_ne_top ν A),
      ← ENNReal.ofReal_add measureReal_nonneg hc]
    exact ENNReal.ofReal_le_ofReal (hA A hA')
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_tvDist,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact key

omit [IsFiniteMeasure ν] in
/-- The total variation distance from a point mass to a probability measure is twice the
probability of missing that point. The factor two is Mathlib's normalization. -/
@[simp] theorem etvDist_dirac_left (x : α) [IsProbabilityMeasure ν] :
    etvDist (Measure.dirac x) ν = 2 * (1 - ν {x}) := by
  rw [etvDist_eq_two_mul_iSup_sub (by simp)]
  congr 1
  apply le_antisymm
  · refine iSup₂_le fun A hA => ?_
    by_cases hx : x ∈ A
    · rw [Measure.dirac_apply' _ hA, Set.indicator_of_mem hx]
      exact tsub_le_tsub_left (measure_mono (Set.singleton_subset_iff.mpr hx)) 1
    · simp [Measure.dirac_apply' _ hA, hx]
  · have hT := measurableSet_toMeasurable ν {x}
    simpa [Measure.dirac_apply' _ hT, subset_toMeasurable ν {x} rfl] using
      le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) => Measure.dirac x A - ν A)
        (toMeasurable ν {x}) hT

omit [IsFiniteMeasure ν] in
/-- The real-valued total variation distance from a point mass to a probability measure. -/
@[simp] theorem tvDist_dirac_left (x : α) [IsProbabilityMeasure ν] :
    tvDist (Measure.dirac x) ν = 2 * (1 - ν.real {x}) := by
  rw [tvDist, etvDist_dirac_left, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le (prob_le_one) (by simp)]
  simp [Measure.real]

end MeasureTheory
