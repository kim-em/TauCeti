/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import scripts.DocRoles

set_option doc.verso true

/-!
# Lebesgue integrals of indicators

On a null-measurable set $`K`, the lower Lebesgue integral of $`\|1_s - 1_t\|_e` is at most the
measure of $`(s \mathbin{\triangle} t) \cap K`: the integrand is the indicator of the symmetric
difference. For a step function $`\sum_i 1_{A_i} c_i` over finitely many pairwise disjoint
measurable sets, the lower Lebesgue integral of $`\|\sum_i 1_{A_i} c_i\|_e ^ r`, $`r > 0`, is
$`\sum_i \|c_i\|_e ^ r \mu(A_i)`; for a single null-measurable set $`s`, the integral of
$`\|1_s c\|_e ^ r` is $`\|c\|_e ^ r \mu(s)`. In particular $`\int |1_s|^p = \mu(s)` for $`p > 0`.

For countably many pairwise disjoint measurable sets $`Q_i` and a function $`g`, at most one of the
pieces $`1_{Q_i} g` is nonzero at each point. So for $`0 < r` and $`0 < p` the $`\mathcal{l}^r` sum
of the pieces satisfies
$`\left(\sum'_i \|1_{Q_i} g\|_e ^ r\right) ^ {p / r} = 1_{\bigcup_i Q_i} \|g\|_e ^ p`, and its lower
Lebesgue integral is the integral of $`\|g\|_e ^ p` over $`\bigcup i, Q_i`.

## Main statements

* {forward}`TauCeti.setLIntegral_mul_enorm_indicator_sub_indicator`: a weighted integral of the
  distance between real indicators equals the integral of the weight on their symmetric difference.
* {forward}`MeasureTheory.Measure.setLIntegral_enorm_indicator_one_sub_le`: on $`K`, the $`L^1`
  distance between the indicators of $`s` and $`t` is at most the measure of
  $`(s \mathbin{\triangle} t) \cap K`.
* {forward}`MeasureTheory.lintegral_enorm_rpow_sum_indicator_const`: the integral of the $`r`-th
  power of the norm of a step function over pairwise disjoint sets.
* {forward}`MeasureTheory.lintegral_enorm_rpow_indicator_const`: the integral of the $`r`-th power
  of the norm of a constant times the indicator of one set.
* {forward}`MeasureTheory.lintegral_enorm_rpow_indicator_one`: $`\int |1_s|^p = \mu(s)` for
  $`p > 0`.
* {forward}`TauCeti.eNorm_indicator_rpow`: $`\|1_s g\|_e ^ r = 1_s \|g\|_e ^ r` for $`0 < r`.
* {forward}`TauCeti.rpow_tsum_eNorm_indicator_rpow`,
  {forward}`TauCeti.lintegral_rpow_tsum_eNorm_indicator_rpow`: the $`\mathcal{l}^r` sum of the
  pieces of a function on pairwise disjoint sets, pointwise and integrated.
-/

public section

namespace MeasureTheory.Measure

open Set
open scoped symmDiff

/-- On a null-measurable set {lean}`K`, the $`L^1` distance between the indicators of {lean}`s` and
{lean}`t` is at most the measure of {lean}`(s ∆ t) ∩ K`. -/
theorem setLIntegral_enorm_indicator_one_sub_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (s t : Set α) {K : Set α} (hK : NullMeasurableSet K ν) :
    ∫⁻ x in K, ‖s.indicator (1 : α → ℝ) x - t.indicator 1 x‖ₑ ∂ν ≤ ν ((s ∆ t) ∩ K) := by
  simp_rw [← apply_indicator_symmDiff eNorm_neg, eNorm_indicator_eq_indicator_eNorm, Pi.one_apply,
    eNorm_one]
  exact (lintegral_indicator_one_le _).trans (restrict_apply₀' hK).le

end MeasureTheory.Measure

namespace MeasureTheory

open Set

/-- *The {lean}`r`-th power of a step function over disjoint sets.* For finitely many pairwise
disjoint measurable sets $`A_i`, $`i \in F`, vectors $`c_i` and $`r > 0`, the lower Lebesgue
integral of $`\|\sum_{i \in F} 1_{A_i} c_i\|_e ^ r` is $`\sum_{i \in F} \|c_i\|_e ^ r \mu(A_i)`. -/
theorem lintegral_enorm_rpow_sum_indicator_const {α ι E : Type*} [MeasurableSpace α]
    (μ : Measure α) [NormedAddCommGroup E] {F : Finset ι} {A : ι → Set α}
    (hA : ∀ i ∈ F, MeasurableSet (A i)) (hd : (F : Set ι).PairwiseDisjoint A) (c : ι → E)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ‖∑ i ∈ F, (A i).indicator (fun _ ↦ c i) x‖ₑ ^ r ∂μ = ∑ i ∈ F, ‖c i‖ₑ ^ r * μ (A i) := by
  have h (x : α) : ‖∑ i ∈ F, (A i).indicator (fun _ ↦ c i) x‖ₑ ^ r =
      ∑ i ∈ F, (A i).indicator (fun _ ↦ ‖c i‖ₑ ^ r) x := by
    by_cases hx : ∃ i ∈ F, x ∈ A i
    · obtain ⟨i, hi, hxi⟩ := hx
      have hnot (j : ι) (hj : j ∈ F) (hji : j ≠ i) : x ∉ A j := fun hxj ↦
        disjoint_left.1 (hd hj hi hji) hxj hxi
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ indicator_of_notMem (hnot j hj hji) _,
        Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ indicator_of_notMem (hnot j hj hji) _,
        indicator_of_mem hxi, indicator_of_mem hxi]
    · push Not at hx
      rw [Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (hx i hi) _,
        Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (hx i hi) _, eNorm_zero,
        ENNReal.zero_rpow_of_pos hr]
  simp_rw [h]
  rw [lintegral_finsetSum _ fun i hi ↦ measurable_const.indicator (hA i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ lintegral_indicator_const (hA i hi) _

/-- *The {lean}`r`-th power of a constant on one set.* For a null-measurable set {lean}`s`, a vector
{lean}`c` and $`r > 0`, the lower Lebesgue integral of $`\|1_s c\|_e ^ r` is $`\|c\|_e ^ r \mu(s)`.
-/
theorem lintegral_enorm_rpow_indicator_const {α E : Type*} [MeasurableSpace α] (μ : Measure α)
    [SeminormedAddCommGroup E] {s : Set α} (hs : NullMeasurableSet s μ) (c : E) {r : ℝ}
    (hr : 0 < r) :
    ∫⁻ x, ‖s.indicator (fun _ ↦ c) x‖ₑ ^ r ∂μ = ‖c‖ₑ ^ r * μ s := by
  rw [show (fun x ↦ ‖s.indicator (fun _ ↦ c) x‖ₑ ^ r) = s.indicator (fun _ ↦ ‖c‖ₑ ^ r) from
    comp_indicator_const c (fun x ↦ ‖x‖ₑ ^ r) (by simp [hr])]
  exact lintegral_indicator_const₀ hs _

/-- The {lean}`p`-th power of the indicator of a null-measurable set integrates to the set's
measure: for $`p > 0`, $`\int |1_s|^p = \mu(s)`, since $`|1_s|^p = 1_s`. The indicator may take
values in any seminormed group with $`\|1\| = 1`. -/
theorem lintegral_enorm_rpow_indicator_one {α E : Type*} [MeasurableSpace α] (μ : Measure α)
    [SeminormedAddCommGroup E] [One E] [NormOneClass E] {s : Set α} (hs : NullMeasurableSet s μ)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖s.indicator (1 : α → E) x‖ₑ ^ p ∂μ = μ s := by
  have h := lintegral_enorm_rpow_indicator_const μ hs (1 : E) hp
  rwa [eNorm_one, ENNReal.one_rpow, one_mul] at h

end MeasureTheory

namespace TauCeti

open Function MeasureTheory Set
open scoped ENNReal symmDiff

/-- The weighted distance between two real indicators integrates to the weight on their
symmetric difference, restricted to the integration domain. -/
theorem setLIntegral_mul_enorm_indicator_sub_indicator {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {W A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (g : X → ℝ≥0∞) :
    (∫⁻ x in W, g x * ‖B.indicator (1 : X → ℝ) x - A.indicator (1 : X → ℝ) x‖ₑ ∂μ) =
      ∫⁻ x in W ∩ (A ∆ B), g x ∂μ := by
  simp_rw [← Set.apply_indicator_symmDiff eNorm_neg, eNorm_indicator_eq_indicator_eNorm,
    Pi.one_apply, eNorm_one, symmDiff_comm B A, ← Set.indicator_mul_right]
  simp only [mul_one]
  rw [setLIntegral_indicator (hA.symmDiff hB), inter_comm]

section Pieces

variable {α ι F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]

/-- For $`0 < r`, the {lean}`r`-th power of $`\|1_s g\|_e` is the indicator of {lean}`s` applied to
$`\|g\|_e ^ r`. -/
theorem eNorm_indicator_rpow (s : Set α) (g : α → F) {r : ℝ} (hr : 0 < r) (x : α) :
    ‖s.indicator g x‖ₑ ^ r = s.indicator (fun y => ‖g y‖ₑ ^ r) x := by
  by_cases hx : x ∈ s <;> simp [hx, ENNReal.zero_rpow_of_pos hr]

/-- For pairwise disjoint sets $`Q_i`, at most one of the pieces $`1_{Q_i} g` is nonzero at each
point, so their $`\mathcal{l}^r` sum is the {lean}`r`-th power of $`\|1_{\bigcup_i Q_i} g\|_e`. -/
theorem tsum_eNorm_indicator_rpow {Q : ι → Set α} (hQ : Pairwise (Disjoint on Q)) (g : α → F)
    {r : ℝ} (hr : 0 < r) (x : α) :
    ∑' i, ‖(Q i).indicator g x‖ₑ ^ r = ‖(⋃ i, Q i).indicator g x‖ₑ ^ r := by
  simp_rw [eNorm_indicator_rpow _ g hr, indicator_iUnion_of_pairwise_disjoint Q hQ]

/-- For pairwise disjoint sets $`Q_i`, $`0 < r` and $`0 < p`, the $`L^p(\mathcal{l}^r)` integrand
$`\left(\sum'_i \|1_{Q_i} g\|_e ^ r\right) ^ {p / r}` of the pieces of {lean}`g` is the indicator of
$`\bigcup i, Q_i` applied to $`\|g\|_e ^ p`. -/
theorem rpow_tsum_eNorm_indicator_rpow {Q : ι → Set α} (hQ : Pairwise (Disjoint on Q))
    (g : α → F) {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (x : α) :
    (∑' i, ‖(Q i).indicator g x‖ₑ ^ r) ^ (p / r) =
      (⋃ i, Q i).indicator (fun y => ‖g y‖ₑ ^ p) x := by
  rw [tsum_eNorm_indicator_rpow hQ g hr, ENNReal.rpow_rpow_div_cancel _ p hr.ne',
    eNorm_indicator_rpow _ g hp]

/-- For countably many pairwise disjoint measurable sets $`Q_i`, $`0 < r` and $`0 < p`, the integral
of the $`L^p(\mathcal{l}^r)` integrand of the pieces $`1_{Q_i} g` of {lean}`g` is the integral of
$`\|g\|_e ^ p` over $`\bigcup i, Q_i`. -/
theorem lintegral_rpow_tsum_eNorm_indicator_rpow [MeasurableSpace α] (μ : Measure α) [Countable ι]
    {Q : ι → Set α} (hQ : Pairwise (Disjoint on Q)) (hQm : ∀ i, MeasurableSet (Q i)) (g : α → F)
    {r p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    ∫⁻ x, (∑' i, ‖(Q i).indicator g x‖ₑ ^ r) ^ (p / r) ∂μ = ∫⁻ x in ⋃ i, Q i, ‖g x‖ₑ ^ p ∂μ := by
  simp_rw [rpow_tsum_eNorm_indicator_rpow hQ g hr hp]
  exact lintegral_indicator (MeasurableSet.iUnion hQm) _

end Pieces

end TauCeti
