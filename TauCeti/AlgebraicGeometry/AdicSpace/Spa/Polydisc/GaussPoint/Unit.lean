/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.Basic
public import TauCeti.RingTheory.Huber.Restricted.Gauss.Valuation
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit Gauss point of a closed polydisc

Let $`K` be an ultrametric normed field and $`D = \operatorname{closedPolydisc}(n, K)` the closed
unit polydisc
$`\operatorname{Spa}(K\langle T_1, \ldots, T_n\rangle, K\langle T_1, \ldots, T_n\rangle^\circ)` of
dimension $`n`. Applying the general unit-radius Gauss valuation
{name}`TauCeti.Huber.weightedGaussValuation` to {name}`NormedField.valuation` yields a continuous
valuation on $`K\langle T_1, \ldots, T_n\rangle` bounded by $`1` on
$`K\langle T_1, \ldots, T_n\rangle^\circ`, whose real value is the unit Gauss norm
$`\|\sum a_\alpha T^\alpha\| = \max_\alpha \|a_\alpha\|`. Its equivalence class is the _unit Gauss
point_ {forward (full := TauCeti.ValuationSpectrum.unitGaussPoint)}`unitGaussPoint` of $`n` and
$`K`, a point of $`\operatorname{closedPolydisc}(n, K)`, which is uniquely characterized by the
predicate
{forward (full := TauCeti.ValuationSpectrum.IsUnitGaussPoint)}`IsUnitGaussPoint` comparing series by
their unit Gauss norms. At $`n = 0` it coincides with the unique classical point; for $`n \ge 1` it
has trivial support and is not classical (the $`n = 1` comparison with the radius-$`1` Gauss point
is in {module -checked}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.GaussPoint.Comparison`).

## Main definitions

* {forward}`TauCeti.ValuationSpectrum.unitGaussPoint`: the unit Gauss point of
  $`\operatorname{closedPolydisc}(n, K)` for any ultrametric normed field $`K`.
* {forward}`TauCeti.ValuationSpectrum.IsUnitGaussPoint`: the predicate characterizing the valuation
  class of the unit Gauss point via {name}`MvPowerSeries.gaussNorm`.

## Main results

* {forward}`TauCeti.ValuationSpectrum.unitGaussPoint_vle_iff`,
  {forward}`TauCeti.ValuationSpectrum.unitGaussPoint_vle_iff_gaussNorm`, and
  {forward}`TauCeti.ValuationSpectrum.unitGaussPoint_vle_iff_norm`: comparison rules for
  {forward (full := TauCeti.ValuationSpectrum.unitGaussPoint)}`unitGaussPoint` in terms of
  {name (full := TauCeti.Huber.unitGaussValuation)}`unitGaussValuation`,
  {name}`MvPowerSeries.gaussNorm`, and the Gauss norm on
  {name (full := TauCeti.Huber.restrictedMvPowerSeriesGaussEquiv)}`restrictedMvPowerSeriesGaussEquiv`.
* {forward}`TauCeti.ValuationSpectrum.unitGaussPoint_valuation_lt_one_iff`: the unit Gauss point
  takes a value less than $`1` exactly where
  {name (full := TauCeti.Huber.unitGaussValuation)}`unitGaussValuation` does.
* {forward}`TauCeti.ValuationSpectrum.supp_unitGaussPoint`: the support of
  {forward (full := TauCeti.ValuationSpectrum.unitGaussPoint)}`unitGaussPoint` of $`n` and $`K` is
  trivial.
* {forward}`TauCeti.ValuationSpectrum.isUnitGaussPoint_iff_eq_unitGaussPoint`:
  {forward (full := TauCeti.ValuationSpectrum.unitGaussPoint)}`unitGaussPoint` of $`n` and $`K` is
  the unique point satisfying
  {forward (full := TauCeti.ValuationSpectrum.IsUnitGaussPoint)}`IsUnitGaussPoint`.
* {forward}`TauCeti.ValuationSpectrum.unitGaussPoint_ne_classicalPoint` and
  {forward}`TauCeti.ValuationSpectrum.unitGaussPoint_notMem_rationalPoints`: in positive dimension
  over a complete field,
  {forward (full := TauCeti.ValuationSpectrum.unitGaussPoint)}`unitGaussPoint` of $`n` and $`K` is
  not $`K`-rational.
* {forward}`TauCeti.ValuationSpectrum.unitGaussPoint_zero_eq_classicalPoint` and
  {forward}`TauCeti.ValuationSpectrum.unitGaussPoint_zero_mem_rationalPoints`: in dimension $`0`,
  {forward (full := TauCeti.ValuationSpectrum.unitGaussPoint)}`unitGaussPoint` of $`0` and $`K`
  equals the unique classical point.

## References

* S. Howe and C. Klevdal, *Admissible pairs and p-adic Hodge structures II: the bi-analytic
  Ax–Lindemann theorem*, arXiv:2308.11064v2, proof of Lemma 9.3.5, p. 60.
* B. Bhatt and D. Hansen, _The six functors for Zariski-constructible sheaves in rigid geometry_,
  arXiv:2101.09759v2, Example 2.1, p. 6.
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Example 7.57.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber
open scoped NNReal

section Definition

/-- A point {lean}`η` of the closed unit polydisc of dimension {lean}`n` over {lean}`K` is the unit
Gauss point if it compares restricted power series as their unit Gauss norms
$`\|\sum a_\alpha T^\alpha\| = \max \|a_\alpha\|` do. -/
def IsUnitGaussPoint (K : Type*) [SeminormedCommRing K] [NonarchimedeanRing K] (n : ℕ)
    (η : closedPolydisc n K) : Prop :=
  ∀ f g : weightedRestrictedSubring
      (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight,
    η.val.toValuativeRel.vle f g ↔
      MvPowerSeries.gaussNorm norm (fun _ : Fin n ↦ (1 : ℝ))
        (f : MvPowerSeries (Fin n) K) ≤
      MvPowerSeries.gaussNorm norm (fun _ : Fin n ↦ (1 : ℝ))
        (g : MvPowerSeries (Fin n) K)

/-- Unfolding rule for {name}`IsUnitGaussPoint`. -/
theorem isUnitGaussPoint_def {K : Type*} [SeminormedCommRing K] [NonarchimedeanRing K] {n : ℕ}
    {η : closedPolydisc n K} :
    IsUnitGaussPoint K n η ↔
      ∀ f g : weightedRestrictedSubring
          (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight,
        η.val.toValuativeRel.vle f g ↔
          MvPowerSeries.gaussNorm norm (fun _ : Fin n ↦ (1 : ℝ))
            (f : MvPowerSeries (Fin n) K) ≤
          MvPowerSeries.gaussNorm norm (fun _ : Fin n ↦ (1 : ℝ))
            (g : MvPowerSeries (Fin n) K) :=
  Iff.rfl

end Definition

section UnitGaussPoint

open scoped NormedField

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- *The unit Gauss point of the closed polydisc {lean}`closedPolydisc n K`*: the point of
$`\operatorname{Spa}(K\langle T_1, \ldots, T_n\rangle, K\langle T_1, \ldots, T_n\rangle^\circ)`
defined by the unit-radius Gauss valuation $`f \mapsto \max_\nu \|\operatorname{coeff}(\nu, f)\|`.
-/
noncomputable def unitGaussPoint (n : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K] :
    closedPolydisc n K :=
  ⟨ofValuation (unitGaussValuation n K),
    (mem_closedPolydisc_iff n K _).mpr
      ⟨(isContinuous_ofValuation_iff _).mpr (isContinuous_unitGaussValuation n K),
        fun _ hf ↦ (vle_ofValuation _ _ _).mpr <| by
          rw [map_one]
          exact unitGaussValuation_le_one_iff_mem_powerBoundedSubring.mpr hf⟩⟩

/-- The underlying point of {lean}`unitGaussPoint n K` in $`\operatorname{Spv}(K\langle T\rangle)`
is the valuation spectrum point of the unit Gauss valuation {lean}`unitGaussValuation n K`. -/
theorem unitGaussPoint_val (n : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K] :
    (unitGaussPoint n K).val = ofValuation (unitGaussValuation n K) :=
  (rfl)

/-- The unit Gauss point compares restricted power series by their unit Gauss valuations. -/
@[simp]
theorem unitGaussPoint_vle_iff (n : ℕ)
    (f g : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (unitGaussPoint n K).val.toValuativeRel.vle f g ↔
      unitGaussValuation n K f ≤ unitGaussValuation n K g := by
  rw [unitGaussPoint_val, vle_ofValuation]

/-- The unit Gauss point takes a value less than $`1` at a series exactly when the unit Gauss
valuation does. -/
theorem unitGaussPoint_valuation_lt_one_iff (n : ℕ)
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (unitGaussPoint n K).val.valuation f < 1 ↔ unitGaussValuation n K f < 1 := by
  simpa only [not_le, map_one] using
    ((valuation_le_iff _ 1 f).trans (unitGaussPoint_vle_iff n 1 f)).not

/-- The unit Gauss point compares restricted power series by their unit Gauss norms. -/
theorem unitGaussPoint_vle_iff_gaussNorm (n : ℕ)
    (f g : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (unitGaussPoint n K).val.toValuativeRel.vle f g ↔
      MvPowerSeries.gaussNorm norm (fun _ : Fin n ↦ (1 : ℝ)) (f : MvPowerSeries (Fin n) K) ≤
        MvPowerSeries.gaussNorm norm (fun _ : Fin n ↦ (1 : ℝ)) (g : MvPowerSeries (Fin n) K) := by
  rw [unitGaussPoint_vle_iff, ← NNReal.coe_le_coe,
    coe_unitGaussValuation, coe_unitGaussValuation]

/-- The unit Gauss point compares restricted power series by the Gauss norms of their images under
{name}`restrictedMvPowerSeriesGaussEquiv`. -/
theorem unitGaussPoint_vle_iff_norm (n : ℕ)
    (f g : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (unitGaussPoint n K).val.toValuativeRel.vle f g ↔
      ‖restrictedMvPowerSeriesGaussEquiv f‖ ≤ ‖restrictedMvPowerSeriesGaussEquiv g‖ := by
  rw [unitGaussPoint_vle_iff, ← NNReal.coe_le_coe,
    coe_unitGaussValuation_eq_norm, coe_unitGaussValuation_eq_norm]

/-- The unit Gauss point sends a series to $`0` if and only if the series is $`0`. -/
@[simp high]
theorem unitGaussPoint_vle_zero_iff (n : ℕ)
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (unitGaussPoint n K).val.toValuativeRel.vle f 0 ↔ f = 0 := by
  rw [unitGaussPoint_vle_iff, map_zero, nonpos_iff_eq_zero, unitGaussValuation_eq_zero_iff]

/-- The support of the unit Gauss point is trivial. -/
@[simp]
theorem supp_unitGaussPoint (n : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K] :
    (unitGaussPoint n K).val.supp = ⊥ := by
  ext f
  rw [mem_supp_iff, unitGaussPoint_vle_zero_iff, Ideal.mem_bot]

/-- {lean}`unitGaussPoint n K` satisfies {name}`IsUnitGaussPoint`. -/
theorem isUnitGaussPoint_unitGaussPoint (n : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K] :
    IsUnitGaussPoint K n (unitGaussPoint n K) :=
  fun f g ↦ unitGaussPoint_vle_iff_gaussNorm n f g

/-- *Uniqueness of the unit Gauss point.* A point of {lean}`closedPolydisc n K` satisfies
{name}`IsUnitGaussPoint` if and only if it equals {lean}`unitGaussPoint n K`. -/
@[simp]
theorem isUnitGaussPoint_iff_eq_unitGaussPoint {n : ℕ} {η : closedPolydisc n K} :
    IsUnitGaussPoint K n η ↔ η = unitGaussPoint n K := by
  refine ⟨fun h ↦ Subtype.ext (ext' fun f g ↦ ?_), fun h ↦ h ▸ isUnitGaussPoint_unitGaussPoint n K⟩
  rw [isUnitGaussPoint_def.mp h f g, unitGaussPoint_vle_iff_gaussNorm]

/-- Over a complete ultrametric normed field, the unit Gauss point is not classical in positive
dimension. -/
theorem unitGaussPoint_ne_classicalPoint [CompleteSpace K] {n : ℕ} [NeZero n]
    (x : spa (powerBoundedSubring K)) (a : Fin n → K) (ha : ∀ i, IsPowerBounded (a i)) :
    unitGaussPoint n K ≠ classicalPoint x a ha :=
  ne_classicalPoint_of_supp_eq_bot _ (supp_unitGaussPoint n K) x a ha

/-- *In positive dimension over a complete field, the unit Gauss point is not in
{lean}`rationalPoints n K`.* -/
@[simp]
theorem unitGaussPoint_notMem_rationalPoints [CompleteSpace K] {n : ℕ} [NeZero n] :
    unitGaussPoint n K ∉ rationalPoints n K := by
  rw [← range_normClassicalPoint_eq_rationalPoints, Set.mem_range]
  rintro ⟨a, h⟩
  rw [normClassicalPoint_def] at h
  exact unitGaussPoint_ne_classicalPoint (normSpaPoint K) _ _ h.symm

/-- *In dimension $`0`, the unit Gauss point equals the unique classical point.* -/
theorem unitGaussPoint_zero_eq_classicalPoint [CompleteSpace K]
    (x : spa (powerBoundedSubring K)) :
    unitGaussPoint 0 K = classicalPoint x Fin.elim0 (fun i ↦ i.elim0) :=
  eq_classicalPoint_zero x (unitGaussPoint 0 K)

/-- *In dimension $`0`, the unit Gauss point lies in {lean}`rationalPoints 0 K`*, over every
complete ultrametric normed field. -/
@[simp]
theorem unitGaussPoint_zero_mem_rationalPoints [CompleteSpace K] :
    unitGaussPoint 0 K ∈ rationalPoints 0 K := by
  rw [unitGaussPoint_zero_eq_classicalPoint (normSpaPoint K)]
  exact classicalPoint_mem_rationalPoints _ _ _

end UnitGaussPoint

end TauCeti.ValuationSpectrum
