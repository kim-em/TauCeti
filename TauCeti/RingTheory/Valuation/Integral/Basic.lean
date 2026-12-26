/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.RingTheory.Valuation.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# Rings of integers of a valuation are integrally closed in the ambient ring

Let $`v` be a valuation on a commutative ring $`R` and $`O` a ring of integers for $`v`
({name}`Valuation.Integers` of $`v` and $`O`). Mathlib proves that the integral closure of $`O`
in $`R` is $`\bot` ({name}`Valuation.Integers.integralClosure`); this file records the same
content as {name}`IsIntegrallyClosedIn` for $`O` in $`R`, the form the integral-closure API
consumes, and registers the instance for the canonical ring of integers
{name}`Valuation.integer` of $`v`.

Mathlib's {name}`Valuation.Integers.isIntegrallyClosed` is a different statement:
{name}`IsIntegrallyClosed` for $`O` is a condition on the _fraction field_ of $`O`, and it is
available only for a valuation of a field. Over a general commutative ring $`R` the statement
below is the one that holds.

The instance makes {name}`Subring.integralClosure_le_iff` usable at
{name}`Valuation.integer` of $`v`: a bound $`v \le 1` on a subring of $`R` becomes a bound on
the whole integral closure of that subring in $`R`.

## Main results

* {forward}`Valuation.Integers.isIntegrallyClosedIn`: a ring of integers $`O` of $`v` is integrally
  closed in $`R`.
* {forward}`Valuation.integer.isIntegrallyClosedIn`: the instance for
  {name}`Valuation.integer` of $`v`.
* {forward}`Valuation.isIntegral_algebraMap_iff_le_one`: for a valuation $`v` of a field $`F` and an
  $`F`-algebra $`E`, the image of $`a \in F` in $`E` is integral over the valuation ring of $`v`
  exactly when $`v a \le 1`.

-/

public section

namespace Valuation

variable {R : Type*} [CommRing R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- *A ring of integers of a valuation is integrally closed in the ambient ring*: if {lean}`O` is a
ring of integers for the valuation {lean}`v` on {lean}`R`, every element of {lean}`R` integral over
{lean}`O` lies in the image of {lean}`O`. -/
theorem Integers.isIntegrallyClosedIn {v : Valuation R Γ₀} {O : Type*} [CommRing O]
    [Algebra O R] (hv : v.Integers O) : IsIntegrallyClosedIn O R :=
  (IsIntegrallyClosedIn.integralClosure_eq_bot_iff R hv.hom_inj).mp hv.integralClosure

/-- *The integers of a valuation are integrally closed in the ambient ring*: an element of {lean}`R`
integral over {lean}`v.integer` lies in {lean}`v.integer`.

This is an instance so that {name}`Subring.integralClosure_le_iff` applies at {lean}`v.integer` with
no side goal; that is how a bound on a generating subring is upgraded to a bound on its integral
closure in {lean}`R`. -/
instance integer.isIntegrallyClosedIn (v : Valuation R Γ₀) :
    IsIntegrallyClosedIn v.integer R :=
  (integer.integers v).isIntegrallyClosedIn

/-- For a valuation {lean}`v` of a field {lean}`F` and a nontrivial {lean}`F`-algebra {lean}`E`, the
image in {lean}`E` of an element {lean}`a` of {lean}`F` is integral over the valuation ring of
{lean}`v` exactly when {lean}`v a ≤ 1`. -/
theorem isIntegral_algebraMap_iff_le_one {F : Type*} [Field F] (v : Valuation F Γ₀)
    {E : Type*} [Ring E] [Nontrivial E] [Algebra F E] {a : F} :
    IsIntegral v.valuationSubring (algebraMap F E a) ↔ v a ≤ 1 := by
  rw [isIntegral_algebraMap_iff, (valuationSubring.integers v).isIntegral_iff_v_le_one]

end Valuation

end
