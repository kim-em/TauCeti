/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.Basic
public import TauCeti.RingTheory.LaurentSeries.LocalField
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalized additive Haar measure and character on $`F(\!(X)\!)`

This module specializes {module}`TauCeti.NumberTheory.LocalField.Haar.Basic` to the
equal-characteristic nonarchimedean local field $`F(\!(X)\!)` over a finite field $`F`:
{name}`TauCeti.localAddHaar` on $`F(\!(X)\!)` assigns mass one to the power-series subring
$`F[\![X]\!]`, and the uniformizer $`X` ({name}`TauCeti.LaurentSeries.unitX`) has distributive Haar
character {forward_lean}`(Nat.card F : NNReal)⁻¹` and pushes every
additive Haar measure $`\mu` forward to $`(\operatorname{Nat.card} F) \cdot \mu`.

## Main results

* {forward}`TauCeti.LaurentSeries.localAddHaar_range_ofPowerSeries`: {name}`TauCeti.localAddHaar` on
  $`F(\!(X)\!)` gives the power-series subring (the range of {name}`HahnSeries.ofPowerSeries`)
  mass one.
* {forward}`TauCeti.LaurentSeries.distribHaarChar_unitX`:
  {name}`MeasureTheory.distribHaarChar` on $`F(\!(X)\!)` takes the value
  $`(\operatorname{Nat.card} F)^{-1}` at {name}`TauCeti.LaurentSeries.unitX`.
* {forward}`TauCeti.LaurentSeries.map_unitX_mul_left_addHaar`: left multiplication by $`X` pushes
  every additive Haar measure $`\mu` on $`F(\!(X)\!)` forward to
  $`(\operatorname{Nat.card} F) \cdot \mu`.
-/

public section

open MeasureTheory
open scoped LaurentSeries NNReal ValuativeRel

namespace TauCeti.LaurentSeries

variable (F : Type*) [Field F] [Finite F]

/-- The normalized additive Haar measure on {lean}`F⸨X⸩` gives the power-series subring
{lean}`Set.range (HahnSeries.ofPowerSeries ℤ F)` mass one. -/
@[simp, grind =]
theorem localAddHaar_range_ofPowerSeries [MeasurableSpace F⸨X⸩] [BorelSpace F⸨X⸩] :
    localAddHaar F⸨X⸩ (Set.range (HahnSeries.ofPowerSeries ℤ F)) = 1 := by
  have h : Set.range (HahnSeries.ofPowerSeries ℤ F) = (𝒪[F⸨X⸩] : Set F⸨X⸩) := by
    rw [integer_eq_powerSeries_as_subring F]
    simp [_root_.LaurentSeries.powerSeries_as_subring]
  rw [h, localAddHaar_integer]

/-- *Equal-characteristic uniformizer character.* For the equal-characteristic local field
{lean}`F⸨X⸩` over a finite field {lean}`F`, the uniformizer $`X` has distributive Haar character
{lean}`(Nat.card F : ℝ≥0)⁻¹`. -/
@[simp, grind =]
theorem distribHaarChar_unitX :
    distribHaarChar F⸨X⸩ (unitX : F⸨X⸩ˣ) = (Nat.card F : ℝ≥0)⁻¹ := by
  rw [distribHaarChar_of_isUniformizer (isUniformizer_unitX F), natCard_residueField]

/-- In {lean}`F⸨X⸩` over a finite field {lean}`F`, left multiplication by $`X` pushes every additive
Haar measure {lean}`μ` forward to {lean}`(Nat.card F) • μ`. -/
theorem map_unitX_mul_left_addHaar [MeasurableSpace F⸨X⸩] [BorelSpace F⸨X⸩]
    (μ : Measure F⸨X⸩) [μ.IsAddHaarMeasure] :
    Measure.map (((unitX : F⸨X⸩ˣ) : F⸨X⸩) * ·) μ = (Nat.card F : ℝ≥0) • μ := by
  rw [Measure.map_mul_left_addHaar_of_isUniformizer μ (isUniformizer_unitX F), natCard_residueField]

end TauCeti.LaurentSeries
