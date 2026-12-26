/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Discrete valuation rings of p-adic extensions

{forward (full := TauCeti.integralClosure.isDiscreteValuationRing_padicInt)}`integralClosure.isDiscreteValuationRing_padicInt`
makes the integral closure of the p-adic integers in a finite extension of the p-adic field a DVR.
It uses {name}`TauCeti.integralClosure.isDiscreteValuationRing` with the p-adic field as the
fraction field.
-/

public section

namespace TauCeti.integralClosure

/-- The integral closure of $`\mathbb{Z}_p` in a finite extension of $`\mathbb{Q}_p` is a DVR. -/
instance isDiscreteValuationRing_padicInt {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] :
    IsDiscreteValuationRing (integralClosure ℤ_[p] K) :=
  isDiscreteValuationRing ℤ_[p] ℚ_[p] K

end TauCeti.integralClosure
