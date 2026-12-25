/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import TauCeti.RingTheory.Localization.DenIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Denominators of quadratic exponents

{forward}`TauCeti.HabiroNahmSeries.HasQuadraticDenominator` records when a positive integer clears
the denominators of Nahm-sum exponents, using {name}`Algebra.denIdeal` pointwise on integer tuples.
{forward}`TauCeti.HabiroNahmSeries.HasQuadraticDenominator.of_dvd` shows that any positive multiple
of a denominator is again a denominator.
{forward}`TauCeti.HabiroNahmSeries.hasQuadraticDenominator_iff` rewrites the predicate as positivity
and pointwise membership in the denominator ideals.
-/

public section

namespace TauCeti.HabiroNahmSeries

/-- A positive integer {lean}`d` is a denominator for {lean}`Q` if $`d \cdot Q(x)` is integral for
every integer tuple $`x`. This condition uses only the values of {lean}`Q`; it does not
require a particular representation of the quadratic exponent. See Garoufalidis–Zagier,
_Asymptotics of Nahm sums at roots of unity_, §3, before (16). -/
structure HasQuadraticDenominator {ι : Type*} (Q : (ι → ℤ) → ℚ) (d : ℤ) : Prop where
  /-- The denominator {lean}`d` is positive. -/
  pos : 0 < d
  /-- For each {lean}`x`, the integer {lean}`d` belongs to the denominator ideal of {lean}`Q x`. -/
  mem_denIdeal (x : ι → ℤ) : d ∈ Algebra.denIdeal ℚ (Q x)

/-- {lean}`d` is a denominator for {lean}`Q` exactly when it is positive and belongs to the
{name}`Algebra.denIdeal` of every value of {lean}`Q`. -/
@[simp] theorem hasQuadraticDenominator_iff {ι : Type*} {Q : (ι → ℤ) → ℚ} {d : ℤ} :
    HasQuadraticDenominator Q d ↔ 0 < d ∧ ∀ x, d ∈ Algebra.denIdeal ℚ (Q x) :=
  ⟨fun h ↦ ⟨h.pos, h.mem_denIdeal⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A positive multiple {lean}`D` of a denominator {lean}`d` for {lean}`Q` is again a denominator
for {lean}`Q`. -/
theorem HasQuadraticDenominator.of_dvd {ι : Type*} {Q : (ι → ℤ) → ℚ} {d D : ℤ}
    (hd : HasQuadraticDenominator Q d) (hD : 0 < D) (hdvd : d ∣ D) :
    HasQuadraticDenominator Q D :=
  ⟨hD, fun x ↦ Ideal.mem_of_dvd _ hdvd (hd.mem_denIdeal x)⟩

end TauCeti.HabiroNahmSeries
