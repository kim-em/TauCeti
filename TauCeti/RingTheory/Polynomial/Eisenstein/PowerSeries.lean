/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Eisenstein polynomials in power series rings over discrete valuation rings

Over a discrete valuation ring $`R` with uniformizer $`\varpi`, every monic Eisenstein polynomial
$`f \in R[X]` of positive degree $`e` can be written as $`f = X^e + \varpi \cdot Q` with
$`Q(0) \in R^x`. Inverting $`Q` in $`R[[X]]` produces a unit $`A \in R[[X]]^\times` satisfying
$`X^e \cdot A + \varpi = A \cdot f`.

## Main results

* {forward}`Polynomial.IsEisensteinAt.exists_unitSeries_X_pow_mul_add_C_eq`: for a monic Eisenstein
  polynomial $`f` of positive degree over a DVR $`R` with uniformizer $`\varpi`, there exists a unit
  $`A \in R[[X]]^\times` with $`X^{\operatorname{natDegree}(f)} \cdot A + C(\varpi) = A \cdot f`.
-/

public section

open Polynomial PowerSeries

namespace Polynomial.IsEisensteinAt

/-- Over a discrete valuation ring {lean}`R` with uniformizer {lean}`ϖ`, every monic Eisenstein
polynomial $`f : R[X]` of positive degree becomes a unit multiple of
$`X^{\operatorname{natDegree}(f)} \cdot A + C(\varpi)` in {lean}`R⟦X⟧` for some unit
$`A \in R[[X]]^\times`. -/
theorem exists_unitSeries_X_pow_mul_add_C_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) {f : R[X]}
    (hf : f.IsEisensteinAt (IsLocalRing.maximalIdeal R)) (hmo : f.Monic)
    (hdeg : 0 < f.natDegree) :
    ∃ A : R⟦X⟧ˣ,
      PowerSeries.X ^ f.natDegree * (A : R⟦X⟧) + PowerSeries.C ϖ = (A : R⟦X⟧) * (f : R⟦X⟧) := by
  obtain ⟨g, hg0, hfg⟩ := hf.exists_eq_X_pow_add_C_coeff_zero_mul hmo hdeg
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ
    (hf.irreducible_coeff_zero hdeg)
  have hQ : IsUnit (PowerSeries.C (w : R) * (g : R⟦X⟧)) := by
    simp [PowerSeries.isUnit_iff_constantCoeff, hg0]
  refine ⟨hQ.unit⁻¹, ?_⟩
  have hfeq : (f : R⟦X⟧) = PowerSeries.X ^ f.natDegree + PowerSeries.C ϖ * (hQ.unit : R⟦X⟧) := by
    have hcoe := congrArg (Polynomial.coeToPowerSeries.ringHom (R := R)) hfg
    simpa [← hw, hQ.unit_spec, mul_assoc] using hcoe
  rw [hfeq]
  linear_combination -PowerSeries.C ϖ * hQ.unit.inv_mul

end Polynomial.IsEisensteinAt
