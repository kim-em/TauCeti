/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.RingTheory.Valuation.Discrete.HasExtension
public import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup
import TauCeti.Algebra.GroupWithZero.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# Discrete valuation extensions of nonarchimedean local fields

For a nonarchimedean local field $`L`, {name}`ValuativeRel.isRankOneDiscrete_valuation` makes
{name}`ValuativeRel.valuation` $`L` rank-one discrete. For any subfield $`K` of $`L`, this file
relates the value-group ramification index {name}`Valuation.ramificationIdx` over $`K` of
{name}`ValuativeRel.valuation` $`L` and the relative additive valuation
{name}`Valuation.realAddValOver` over $`K` of {name}`ValuativeRel.valuation` $`L` to
$`\operatorname{ramificationIndex}(K, L)`, $`\operatorname{IsTotallyRamified}(K, L)`, and
$`\operatorname{normalizedValuation}(L)`.

## Main results

* {forward}`TauCeti.ramificationIdx_valuation_eq_ramificationIndex`,
  {forward}`TauCeti.isTotallyRamified_iff_ramificationIdx_eq_finrank`, and
  {forward}`TauCeti.realAddValOver_valuation_coe_unit`: identification with
  $`\operatorname{ramificationIndex}(K, L)` and $`\operatorname{IsTotallyRamified}(K, L)` for any
  subfield $`K` of a nonarchimedean local field $`L`.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter I, §§1, 4 and Chapter II, §1.
-/

public section
noncomputable section

open ValuativeRel IsNonarchimedeanLocalField
open scoped WithZero

namespace TauCeti

section Extension

private def normalizedValuationUnitsEquiv : ℤᵐ⁰ˣ ≃* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.trans (MulEquiv.inv (Multiplicative ℤ))

private theorem normalizedValuationUnitsEquiv_unitsMap {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] (x : Lˣ) :
    normalizedValuationUnitsEquiv
        (Units.map ((valuation L).discreteNormalization : L →* ℤᵐ⁰) x) =
      normalizedValuation L x := by
  apply WithZero.coe_inj.mp
  rw [← normalizedValuationWithZero_coe,
    normalizedValuationWithZero_eq_inv_discreteNormalization_valuation]
  simp [normalizedValuationUnitsEquiv]

variable {K L : Type*} [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]

/-- For any subfield {lean}`K` of a nonarchimedean local field {lean}`L`, the value-group
ramification index {lean}`(valuation L).ramificationIdx K` equals {lean}`ramificationIndex K L`. -/
@[simp]
theorem ramificationIdx_valuation_eq_ramificationIndex :
    (valuation L).ramificationIdx K = ramificationIndex K L := by
  have htop : (valuation L).discreteNormalization.valueGroup = ⊤ :=
    (valuation L).discreteNormalization.valueGroup_eq_top_of_surjective
      (valuation L).discreteNormalization_surjective
  have he_comp :
      (normalizedValuationUnitsEquiv : ℤᵐ⁰ˣ →* Multiplicative ℤ).comp
          (Units.map ((valuation L).discreteNormalization : L →* ℤᵐ⁰)) =
        normalizedValuation L :=
    MonoidHom.ext normalizedValuationUnitsEquiv_unitsMap
  have hcomap :
      ((valuation L).discreteNormalization.comap (algebraMap K L)).toMonoidWithZeroHom.toMonoidHom =
        ((valuation L).discreteNormalization : L →* ℤᵐ⁰).comp (algebraMap K L : K →* L) :=
    MonoidHom.ext fun x ↦ (valuation L).discreteNormalization.comap_apply (algebraMap K L) x
  have hmap : (((valuation L).discreteNormalization.comap (algebraMap K L)).valueGroup).map
        (normalizedValuationUnitsEquiv : ℤᵐ⁰ˣ →* Multiplicative ℤ) =
        ((normalizedValuation L).comp (Units.map (algebraMap K L : K →* L))).range := by
    rw [MonoidWithZeroHom.valueGroup_eq_range_unitsMap, hcomap, Units.map_comp, MonoidHom.map_range,
      ← MonoidHom.comp_assoc, he_comp]
  rw [(valuation L).isEquiv_discreteNormalization.symm.ramificationIdx_eq,
    Valuation.ramificationIdx_def, htop, Subgroup.relIndex_top_right,
    ← Subgroup.index_map_equiv _ normalizedValuationUnitsEquiv, hmap, ramificationIndex_def]

/-- $`L / K` is totally ramified iff {lean}`(valuation L).ramificationIdx K = Module.finrank K L`.
-/
theorem isTotallyRamified_iff_ramificationIdx_eq_finrank :
    IsTotallyRamified K L ↔ (valuation L).ramificationIdx K = Module.finrank K L := by
  rw [isTotallyRamified_iff_ramificationIndex_eq_finrank,
    ramificationIdx_valuation_eq_ramificationIndex]

/-- On $`L^x`, {lean}`(valuation L).realAddValOver K` is {lean}`(normalizedValuation L x).toAdd`
divided by $`e(L/K)`.
-/
@[simp]
theorem realAddValOver_valuation_coe_unit (x : Lˣ) :
    (valuation L).realAddValOver K (x : L) =
      ((((normalizedValuation L x).toAdd : ℝ) / (ramificationIndex K L : ℝ)) : WithTop ℝ) := by
  rw [(valuation L).realAddValOver_apply, intAddVal_valuation_coe_unit, WithTop.map_coe,
    ramificationIdx_valuation_eq_ramificationIndex]

end Extension

end TauCeti
