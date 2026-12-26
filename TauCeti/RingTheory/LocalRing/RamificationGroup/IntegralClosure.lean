/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.FixedField
public import TauCeti.RingTheory.LocalRing.FixedPoints.Basic
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral-closure and fixed-field transport of lower ramification groups

This module transports the lower ramification filtration along algebra equivalences of
{name}`integralClosure` ({name}`AlgEquiv.autCongr`) and along Galois fixed fields
({name}`IsGalois.normalAutEquivQuotient`).

## Main results

* {forward}`AlgEquiv.ramificationGroup_integralClosure_eq_comap_autCongr`: a $`K`-algebra
  equivalence $`e` from $`E` to $`E'` ({name}`AlgEquiv`) over $`A` pulls back lower ramification
  groups on {name}`integralClosure`.
* {forward}`TauCeti.IsLocalRing.ramificationGroup_fixedPoints_integralClosure_eq_comap`:
  {name}`IsGalois.normalAutEquivQuotient` applied to $`H` pulls back lower ramification groups from
  {name}`integralClosure` of $`A` in {name}`IntermediateField.fixedField` $`H` to
  {name}`FixedPoints.subalgebra` over $`A` of the {name}`integralClosure` of $`A` in $`L`, fixed by
  $`H`.
-/

public section

open IsLocalRing

namespace TauCeti.IsLocalRing

/-- {lean}`e : E ≃ₐ[K] E'` over {lean}`A` pulls back lower ramification groups on
{name}`integralClosure`. -/
theorem _root_.AlgEquiv.ramificationGroup_integralClosure_eq_comap_autCongr {A K E E' : Type*}
    [CommRing A] [CommRing K] [CommRing E] [CommRing E'] [Algebra A K] [Algebra K E] [Algebra A E]
    [IsScalarTower A K E] [Algebra K E'] [Algebra A E'] [IsScalarTower A K E']
    [IsLocalRing (integralClosure A E)] [IsLocalRing (integralClosure A E')] (e : E ≃ₐ[K] E')
    (i : ℤ) : ramificationGroup (E ≃ₐ[K] E) (integralClosure A E) i =
      (ramificationGroup (E' ≃ₐ[K] E') (integralClosure A E') i).comap
        (e.autCongr : (E ≃ₐ[K] E) →* (E' ≃ₐ[K] E')) :=
  ramificationGroup_eq_comap_of_ringEquiv
    (e := (e.restrictScalars A).mapIntegralClosure.toRingEquiv)
    (fun _ _ ↦ Subtype.ext <| by simp [AlgEquiv.smul_def, AlgEquiv.autCongr_apply]) i

open _root_.IntermediateField in
/-- {lean}`IsGalois.normalAutEquivQuotient H` pulls back lower ramification groups from
{lean}`integralClosure A (fixedField H)` to
{lean}`FixedPoints.subalgebra A (integralClosure A L) H`. -/
theorem ramificationGroup_fixedPoints_integralClosure_eq_comap (A : Type*) {K L : Type*}
    [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
    [IsLocalRing (integralClosure A L)] (H : Subgroup (L ≃ₐ[K] L)) [H.Normal] (i : ℤ) :
    ramificationGroup ((L ≃ₐ[K] L) ⧸ H) (FixedPoints.subalgebra A (integralClosure A L) H) i =
      (ramificationGroup (fixedField H ≃ₐ[K] fixedField H) (integralClosure A (fixedField H))
        i).comap (IsGalois.normalAutEquivQuotient H : _ →* _) :=
  ramificationGroup_eq_comap_of_ringEquiv
    (e := (TauCeti.fixedPointsSubalgebraIntegralClosureEquiv A H).toRingEquiv)
    (TauCeti.fixedPointsSubalgebraIntegralClosureEquiv_smul A H) i

end TauCeti.IsLocalRing
