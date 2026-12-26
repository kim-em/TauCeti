/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.GaussValuation
public import TauCeti.RingTheory.Valuation.Continuous.Valued

import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UnitBall
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit Gauss valuation on the Tate algebra and comparison with the Gauss norm

Over an ultrametric normed field $`K` (equipped with the valuation {name}`NormedField.toValued`),
the trivial-weight restricted power-series ring $`K\langle T_1, \ldots, T_n\rangle` carries the unit
Gauss valuation {name}`TauCeti.Huber.unitGaussValuation` (applied to $`n` and $`K`), defined as the
unit-radius {name}`TauCeti.Huber.weightedGaussValuation` extending {name}`NormedField.valuation` and
taking values in $`\mathbb{R}\ge0`.

This file defines {forward}`TauCeti.Huber.unitGaussValuation`, identifies its real value with the
Gauss norm {name}`MvPowerSeries.gaussNorm` transported across
{name}`TauCeti.Huber.restrictedMvPowerSeriesGaussEquiv`, and characterizes the elements of
{forward (full := TauCeti.Huber.unitGaussValuation)}`unitGaussValuation` at most $`1` as the
integral subring {name}`TauCeti.Huber.weightedSubring` (equivalently, by
{name}`TauCeti.Huber.weightedSubring_powerBoundedSubring_eq`, as the power-bounded elements of
$`K\langle T_1, \ldots, T_n\rangle`).

## Main definitions

* {forward}`TauCeti.Huber.unitGaussValuation`: the unit-radius Gauss valuation
  $`K\langle T_1, \ldots, T_n\rangle \to \mathbb{R}\ge0`, defined as the unit-radius
  {name}`TauCeti.Huber.weightedGaussValuation` of {name}`NormedField.valuation`.

## Main results

* {forward}`TauCeti.Huber.unitGaussValuation_def`,
  {forward}`TauCeti.Huber.isContinuous_unitGaussValuation`,
  {forward}`TauCeti.Huber.unitGaussValuation_weightedC`,
  {forward}`TauCeti.Huber.unitGaussValuation_weightedX`, and
  {forward}`TauCeti.Huber.unitGaussValuation_monomial`: continuity and values on generators and
  monomials.
* {forward}`TauCeti.Huber.nnNorm_coeff_le_unitGaussValuation`,
  {forward}`TauCeti.Huber.exists_nnNorm_coeff_eq_unitGaussValuation`,
  {forward}`TauCeti.Huber.unitGaussValuation_le_iff`, and
  {forward}`TauCeti.Huber.unitGaussValuation_lt_iff`: coefficientwise characterization of
  {forward (full := TauCeti.Huber.unitGaussValuation)}`unitGaussValuation`.
* {forward}`TauCeti.Huber.coe_unitGaussValuation_eq_norm`,
  {forward}`TauCeti.Huber.coe_unitGaussValuation`,
  {forward}`TauCeti.Huber.unitGaussValuation_eq_zero_iff`, and
  {forward}`TauCeti.Huber.exists_units_unitGaussValuation_mul_weightedC_eq_one`: identification with
  the Gauss norm and scalar normalization.
* {forward}`TauCeti.Huber.unitGaussValuation_le_one_iff_mem_weightedSubring` and
  {forward}`TauCeti.Huber.unitGaussValuation_le_one_iff_mem_powerBoundedSubring`: the elements of
  unit Gauss valuation at most $`1` are those of $`K^{\circ}\langle T_1, \ldots, T_n\rangle`, that
  is, the power-bounded ones.
* {forward}`TauCeti.Huber.isTopologicallyNilpotent_iff_unitGaussValuation_lt_one`: over a
  nontrivially normed field, the topologically nilpotent elements are those of unit Gauss valuation
  less than $`1`.

## References

* S. Bosch, U. Güntzer, and R. Remmert, _Non-Archimedean Analysis_, §5.1.1.
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Remark and Definition 5.48
  and Example 7.57.
-/

public section

namespace TauCeti.Huber

open scoped NNReal NormedField

section UnitGaussValuation

variable (n : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- *The unit Gauss valuation on $`K\langle T_1, \ldots, T_n\rangle`*, sending
$`f = \sum_{\nu} a_{\nu} T^{\nu}` to $`\max_{\nu} \|a_{\nu}\|_{+}`. -/
noncomputable def unitGaussValuation :
    Valuation
      (weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight)
      ℝ≥0 :=
  weightedGaussValuation n (v := NormedField.valuation (K := K))
    isContinuous_normedField_valuation

/-- Unfolding equation bridging {name}`unitGaussValuation` to {name}`weightedGaussValuation`. -/
theorem unitGaussValuation_def :
    unitGaussValuation n K =
      weightedGaussValuation n (v := NormedField.valuation (K := K))
        isContinuous_normedField_valuation :=
  (rfl)

/-- *The unit Gauss valuation is continuous.* -/
theorem isContinuous_unitGaussValuation :
    (unitGaussValuation n K).IsContinuous := by
  rw [unitGaussValuation_def]
  exact isContinuous_weightedGaussValuation _

section Generators

variable {n K}

/-- On constants, the unit Gauss valuation is the $`\|\cdot\|_{+}` norm. -/
@[simp]
theorem unitGaussValuation_weightedC (a : K) :
    unitGaussValuation n K
      (weightedC (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight a) = ‖a‖₊ := by
  rw [unitGaussValuation_def, weightedGaussValuation_weightedC, NormedField.valuation_apply]

/-- Every coordinate variable $`X_i` has unit Gauss valuation $`1`. -/
@[simp]
theorem unitGaussValuation_weightedX (i : Fin n) :
    unitGaussValuation n K
      (weightedX (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight i) = 1 := by
  rw [unitGaussValuation_def, weightedGaussValuation_weightedX]

/-- Each monomial $`a X^{\nu}` has unit Gauss valuation {lean}`‖a‖₊`. -/
@[simp]
theorem unitGaussValuation_monomial (ν : Fin n →₀ ℕ) (a : K) :
    unitGaussValuation n K
      (weightedPolynomialHom (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
        (MvPolynomial.monomial ν a)) = ‖a‖₊ := by
  rw [unitGaussValuation_def, weightedGaussValuation_monomial, NormedField.valuation_apply]

end Generators

section Coefficients

variable {n K}

/-- Every coefficient of {lean}`f` has $`\|\cdot\|_{+}` at most {lean}`unitGaussValuation n K f`. -/
theorem nnNorm_coeff_le_unitGaussValuation
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight)
    (ν : Fin n →₀ ℕ) :
    ‖MvPowerSeries.coeff ν (f : MvPowerSeries (Fin n) K)‖₊ ≤ unitGaussValuation n K f := by
  rw [unitGaussValuation_def, ← NormedField.valuation_apply (K := K)]
  exact coeff_le_weightedGaussValuation _ f ν

/-- The unit Gauss valuation is attained by the $`\|\cdot\|_{+}` of some coefficient. -/
theorem exists_nnNorm_coeff_eq_unitGaussValuation
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight} :
    ∃ ν, ‖MvPowerSeries.coeff ν (f : MvPowerSeries (Fin n) K)‖₊ = unitGaussValuation n K f := by
  rw [unitGaussValuation_def]
  simpa only [NormedField.valuation_apply] using
    exists_coeff_eq_weightedGaussValuation (v := NormedField.valuation (K := K))
      isContinuous_normedField_valuation (f := f)

/-- {lean}`unitGaussValuation n K f ≤ r` holds if and only if every coefficient of {lean}`f` has
$`\|\cdot\|_{+}` at most {lean}`r`. -/
theorem unitGaussValuation_le_iff
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight}
    {r : ℝ≥0} :
    unitGaussValuation n K f ≤ r ↔
      ∀ ν, ‖MvPowerSeries.coeff ν (f : MvPowerSeries (Fin n) K)‖₊ ≤ r := by
  rw [unitGaussValuation_def, weightedGaussValuation_le_iff]
  simp only [NormedField.valuation_apply]

/-- Because {name}`unitGaussValuation` is attained, {lean}`unitGaussValuation n K f < r` holds if
and only if every coefficient of {lean}`f` has $`\|\cdot\|_{+}` strictly less than {lean}`r`. -/
theorem unitGaussValuation_lt_iff
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight}
    {r : ℝ≥0} :
    unitGaussValuation n K f < r ↔
      ∀ ν, ‖MvPowerSeries.coeff ν (f : MvPowerSeries (Fin n) K)‖₊ < r := by
  rw [unitGaussValuation_def, weightedGaussValuation_lt_iff]
  simp only [NormedField.valuation_apply]

end Coefficients

variable {K} in
/-- The unit Gauss valuation has real value equal to the Gauss norm of
{lean}`restrictedMvPowerSeriesGaussEquiv f`. -/
theorem coe_unitGaussValuation_eq_norm
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (unitGaussValuation n K f : ℝ) =
      ‖restrictedMvPowerSeriesGaussEquiv f‖ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ν, hν⟩ := exists_nnNorm_coeff_eq_unitGaussValuation (f := f)
    rw [← hν, coe_nnNorm, ← coe_restrictedMvPowerSeriesGaussEquiv]
    exact MvPowerSeries.norm_coeff_le_norm (restrictedMvPowerSeriesGaussEquiv f) ν
  · obtain ⟨ν, hν⟩ := MvPowerSeries.exists_norm_coeff_eq_norm
      (restrictedMvPowerSeriesGaussEquiv f)
    rw [← hν, coe_restrictedMvPowerSeriesGaussEquiv, ← coe_nnNorm]
    exact NNReal.coe_le_coe.mpr (nnNorm_coeff_le_unitGaussValuation f ν)

/-- *The unit Gauss valuation coerces to Mathlib's unit-radius {name}`MvPowerSeries.gaussNorm`.* -/
theorem coe_unitGaussValuation
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (unitGaussValuation n K f : ℝ) =
      MvPowerSeries.gaussNorm norm (fun _ : Fin n ↦ (1 : ℝ)) (f : MvPowerSeries (Fin n) K) := by
  rw [coe_unitGaussValuation_eq_norm, MvPowerSeries.norm_eq_gaussNorm,
    coe_restrictedMvPowerSeriesGaussEquiv]

/-- The unit Gauss valuation vanishes only on the zero series. -/
@[simp]
theorem unitGaussValuation_eq_zero_iff
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight} :
    unitGaussValuation n K f = 0 ↔ f = 0 := by
  rw [unitGaussValuation_def, weightedGaussValuation_eq_zero_iff]
  simp only [NormedField.valuation_apply, nnNorm_eq_zero]
  exact ⟨fun h ↦ Subtype.ext (MvPowerSeries.ext fun ν ↦ by simp [h ν]), fun h ν ↦ by simp [h]⟩

variable {n K} in
/-- Every nonzero restricted power series {lean}`s` over an ultrametric normed field can be rescaled
by a scalar unit $`c : K^x` to have unit Gauss valuation $`1`, dividing the unit Gauss valuation of
every series by {lean}`unitGaussValuation n K s`. -/
theorem exists_units_unitGaussValuation_mul_weightedC_eq_one
    {s : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight}
    (hs : s ≠ 0) :
    ∃ c : Kˣ,
      unitGaussValuation n K (s * weightedC _ isWeightFamily_one_weight (c : K)) = 1 ∧
        ∀ t : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight,
          unitGaussValuation n K (t * weightedC _ isWeightFamily_one_weight (c : K)) =
            unitGaussValuation n K t / unitGaussValuation n K s := by
  have hs_pos : 0 < unitGaussValuation n K s :=
    pos_iff_ne_zero.mpr (mt (unitGaussValuation_eq_zero_iff n K).mp hs)
  obtain ⟨ν, hν⟩ := exists_nnNorm_coeff_eq_unitGaussValuation (f := s)
  set a : K := MvPowerSeries.coeff ν (s : MvPowerSeries (Fin n) K)
  have ha0 : a ≠ 0 := nnNorm_pos.mp (hν.symm ▸ hs_pos)
  refine ⟨Units.mk0 a⁻¹ (inv_ne_zero ha0), ?_, fun t ↦ ?_⟩
  · simp [hν, mul_inv_cancel₀ hs_pos.ne']
  · simp [hν, div_eq_mul_inv]

/-- A series has unit Gauss valuation at most $`1` if and only if it lies in
$`K^{\circ}\langle T_1, \ldots, T_n\rangle`. -/
theorem unitGaussValuation_le_one_iff_mem_weightedSubring
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight} :
    unitGaussValuation n K f ≤ 1 ↔
      f ∈ weightedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
        (powerBoundedSubring K) := by
  rw [unitGaussValuation_le_iff, mem_weightedSubring, mem_weightedNhd]
  refine forall_congr' fun ν ↦ ?_
  rw [weightMul_one_weight, Subring.mem_toAddSubgroup, mem_powerBoundedSubring,
    isPowerBounded_iff_norm_le_one, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]

variable {n K} in
/-- *A series has unit Gauss valuation at most $`1` if and only if it is power-bounded.* -/
theorem unitGaussValuation_le_one_iff_mem_powerBoundedSubring
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight} :
    unitGaussValuation n K f ≤ 1 ↔ f ∈ powerBoundedSubring
      (weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) := by
  rw [unitGaussValuation_le_one_iff_mem_weightedSubring, weightedSubring_powerBoundedSubring_eq]

end UnitGaussValuation

section Nontrivial

variable {n : ℕ} {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- *The topologically nilpotent elements of $`K\langle T_1, \ldots, T_n\rangle` are the series of
unit Gauss valuation less than $`1`*, over a nontrivially normed ultrametric field {lean}`K`. -/
theorem isTopologicallyNilpotent_iff_unitGaussValuation_lt_one
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight} :
    IsTopologicallyNilpotent f ↔ unitGaussValuation n K f < 1 := by
  rw [← isTopologicallyNilpotent_ringEquiv_iff restrictedMvPowerSeriesGaussEquiv
      continuous_restrictedMvPowerSeriesGaussEquiv
      continuous_restrictedMvPowerSeriesGaussEquiv_symm,
    TauCeti.MvPowerSeries.isTopologicallyNilpotent_iff_norm_lt_one, ← NNReal.coe_lt_coe,
    coe_unitGaussValuation_eq_norm, NNReal.coe_one]

end Nontrivial

end TauCeti.Huber
