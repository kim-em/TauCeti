/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.RingTheory.Valuation.Discrete.UnitPart
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Valued.Integer
import scripts.DocRoles

set_option doc.verso true

/-!
# Discrete logarithms at a discrete valuation

Let $`F` have a valuation $`v : F \to \mathbb{Z}^{m0}` attaining $`\exp (-1)`, with residue field
$`\kappa` of order $`1 + q \cdot k`, and let the residue of a unit $`u` generate $`\kappa^x`. Then
there is a continuous character $`\chi : F^x \to \mathbb{Z}/q` with $`\chi u = 1` that is trivial on
every $`t` with $`t^k \in 1 + \mathcal{m}`. The openness of $`1 + \mathcal{m}`
({name}`TauCeti.isOpen_principalUnitGroup`) has a {name}`ValuativeRel` analogue in
{name (scope := "TauCeti.NumberTheory.LocalField.UnitFiltration.Basic")}`TauCeti.isOpen_unitFiltration`
and
{name (scope := "TauCeti.NumberTheory.LocalField.UnitFiltration.Basic")}`TauCeti.unitFiltration_one`.

## Main results

* {forward}`TauCeti.exists_continuous_discreteLog`: the discrete logarithm $`\chi`.

## Implementation notes

$`\chi` is the reduced unit part $`F^x \to \kappa^x` ({name}`Valuation.unitPartResidue`) followed by
the character of the cyclic group $`\kappa^x` of order $`q \cdot k` sending the residue of $`u` to
$`1`.

## References

* J.-P. Serre, _Local Fields_, GTM 67 (1979), Chapter IV.

## Provenance

{forward}`TauCeti.exists_continuous_discreteLog` is adapted from the source's discrete-logarithm
lemma in [grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean][AuxiliaryPrimes] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), restated for a valued field through {name}`Valuation.unitPartResidue`, with continuity added.

[AuxiliaryPrimes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open scoped WithZero
open Subgroup Multiplicative

namespace TauCeti

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰]

/-- *Discrete logarithm.* If the valuation attains $`\exp (-1)`, the residue field has
$`1 + q \cdot k` elements and the residue of the unit {lean}`u` generates its units, then there is a
continuous character $`\chi : F^x \to \mathbb{Z}/q` with $`\chi u = 1` that is trivial on every $`t`
with $`t^k` a principal unit. -/
theorem exists_continuous_discreteLog {q k : ℕ}
    (hcard : Nat.card (IsLocalRing.ResidueField
      (Valued.v : Valuation F ℤᵐ⁰).valuationSubring) = 1 + q * k)
    (hϖ : ∃ ϖ : F, Valued.v ϖ = WithZero.exp (-1)) {u : Fˣ}
    (hu : u ∈ (Valued.v : Valuation F ℤᵐ⁰).valuationSubring.unitGroup)
    (hgen : ∀ z, z ∈ zpowers
      ((Valued.v : Valuation F ℤᵐ⁰).valuationSubring.unitGroupToResidueFieldUnits ⟨u, hu⟩)) :
    ∃ χ : Fˣ →* Multiplicative (ZMod q), Continuous χ ∧ χ u = ofAdd 1 ∧
      ∀ t : Fˣ, t ^ k ∈ (Valued.v : Valuation F ℤᵐ⁰).valuationSubring.principalUnitGroup →
        χ t = 1 := by
  set v : Valuation F ℤᵐ⁰ := Valued.v
  obtain ⟨ϖ, hϖ⟩ := hϖ
  have hϖ0 : ϖ ≠ 0 := fun h ↦ by simpa [h] using hϖ.symm
  have ht : v.ord ((Units.mk0 ϖ hϖ0 : Fˣ) : F) = 1 :=
    (v.ord_eq_iff_valuation_eq_exp_neg (by simp [v, hϖ])).mpr hϖ
  set g := v.valuationSubring.unitGroupToResidueFieldUnits ⟨u, hu⟩
  have hfin : Finite (IsLocalRing.ResidueField v.valuationSubring) :=
    Nat.finite_of_card_ne_zero (by omega)
  have hk : k ≠ 0 := fun h ↦
    (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne' (by simpa [h] using hcard)
  have hord : orderOf g = q * k := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_units, hcard]
    omega
  have hdvd : orderOf (ofAdd (1 : ZMod q)) ∣ orderOf g := by simp [hord]
  set χ := (monoidHomOfForallMemZpowers hgen hdvd).comp (v.unitPartResidue _ ht)
  have hprin (t : Fˣ) (h : t ∈ v.valuationSubring.principalUnitGroup) :
      v.unitPartResidue _ ht t = 1 :=
    (v.unitPartResidue_eq_one_iff_of_ord_eq_zero _ ht ((v.mem_unitGroup_iff_ord_eq_zero t).mp
      (ValuationSubring.principal_units_le_units _ h))).mpr h
  have hχ (t : Fˣ) (h : t ∈ v.valuationSubring.principalUnitGroup) : χ t = 1 := by
    simp [χ, hprin t h]
  refine ⟨χ, χ.continuous_of_isOpen_ker
      (Subgroup.isOpen_mono (fun t h ↦ hχ t h) isOpen_principalUnitGroup), ?_, ?_⟩
  · simp [χ, v.unitPartResidue_coe _ ht ⟨u, hu⟩, g, monoidHomOfForallMemZpowers_apply_gen]
  · intro t h
    -- the reduced unit part of `t` is `g ^ e` with `(g ^ e) ^ k = 1`, so `q * k ∣ e * k`
    obtain ⟨e, he⟩ := mem_zpowers_iff.mp (hgen (v.unitPartResidue _ ht t))
    have hpow : g ^ (e * k) = 1 := by
      rw [zpow_mul, he, zpow_natCast, ← map_pow, hprin _ h]
    have hqe : (q : ℤ) ∣ e := by
      rw [← orderOf_dvd_iff_zpow_eq_one, hord] at hpow
      exact Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.mpr hk) (by exact_mod_cast hpow)
    simp only [χ, MonoidHom.comp_apply, ← he, map_zpow, monoidHomOfForallMemZpowers_apply_gen]
    rwa [← orderOf_dvd_iff_zpow_eq_one, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

end TauCeti
