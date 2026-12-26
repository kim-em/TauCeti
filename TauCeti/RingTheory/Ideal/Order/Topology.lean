/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.Ideal.Order.Basic
import TauCeti.RingTheory.LocalRing.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# Local order at the closed point of a local ring

In a local ring $`R`, {name}`IsLocalRing.closedPoint` of $`R` is the prime
$`\operatorname{maximalIdeal}(R)` in {name}`PrimeSpectrum` of $`R`. This file records the
topological specialization {forward}`Ideal.orderAt_closedPoint`, identifying the order of an ideal
at {name}`IsLocalRing.closedPoint` of $`R` with its {name (full := Ideal.localOrder)}`localOrder`.
-/

public section

namespace Ideal

open IsLocalRing

/-- In a local ring, the order at the closed point agrees with the local order. -/
@[simp]
theorem orderAt_closedPoint {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) :
    I.orderAt (IsLocalRing.closedPoint R) = I.localOrder := by
  let e := IsLocalRing.algEquivLocalizationAtMaximalIdeal R R
  have he : (e.toRingEquiv : R →+* Localization.AtPrime (maximalIdeal R)) = algebraMap R _ :=
    RingHom.ext (IsLocalRing.algEquivLocalizationAtMaximalIdeal_apply R R)
  rw [orderAt_def, closedPoint, ← he]
  exact localOrder_map_equiv I e.toRingEquiv

end Ideal
