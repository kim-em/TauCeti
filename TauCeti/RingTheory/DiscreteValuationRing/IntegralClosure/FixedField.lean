/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.IntegralClosure.FixedField
import TauCeti.RingTheory.DiscreteValuationRing.Invariant
import scripts.DocRoles

set_option doc.verso true

/-!
# Discrete valuation ring instances for integral closures in Galois fixed fields

For a Galois subgroup $`H \le \operatorname{Gal}(L/K)` and a base ring $`A` acting on $`L` through
$`K`, if $`\operatorname{integralClosure}(A, L)` is a discrete valuation ring then so is
{name}`integralClosure` of $`A` in {name}`IntermediateField.fixedField` of $`H`.

## Main results

* {forward}`TauCeti.instIsDiscreteValuationRingIntegralClosureFixedField`: transfers
  {name}`IsDiscreteValuationRing` from $`\operatorname{integralClosure}(A, L)` to
  $`\operatorname{integralClosure}(A, \operatorname{fixedField}(H))`.
-/

public section

namespace TauCeti

/-- If {lean}`integralClosure A L` is a DVR and $`H \le \operatorname{Gal}(L/K)`, then
$`\operatorname{integralClosure}(A, \operatorname{fixedField}(H))` is a DVR. -/
instance instIsDiscreteValuationRingIntegralClosureFixedField {A K L : Type*} [CommRing A]
    [Field K] [Field L] [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [_root_.IsDiscreteValuationRing (integralClosure A L)] {H : Subgroup (L ≃ₐ[K] L)} :
    _root_.IsDiscreteValuationRing (integralClosure A (IntermediateField.fixedField H)) :=
  have : Algebra.IsIntegral (FixedPoints.subalgebra A (integralClosure A L) H)
      (integralClosure A L) := Algebra.IsIntegral.tower_top A
  have := isDiscreteValuationRing_fixedPoints_subalgebra_of_isIntegral
    (A := A) (B := integralClosure A L) (G := H)
  _root_.IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (fixedPointsSubalgebraIntegralClosureEquiv A H)

end TauCeti
