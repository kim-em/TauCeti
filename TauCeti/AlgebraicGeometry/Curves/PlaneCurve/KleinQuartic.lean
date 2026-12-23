/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Genus
public import TauCeti.FieldTheory.FunctionField.PlaneCurve.KleinQuartic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import scripts.DocRoles

set_option doc.verso true

/-!
# The Klein quartic as a smooth projective curve

Let $`k` be a field in which $`7 \ne 0`. The *Klein quartic* $`C` is the projective plane curve

$`X_0^3 X_1 + X_1^3 X_2 + X_2^3 X_0 = 0`

over $`k`, the scheme {name}`TauCeti.AlgebraicGeometry.projectivePlaneCurve` of the homogeneous
quartic {name}`TauCeti.kleinQuartic`, the projective closure of the affine curve
$`x^3 y + y^3 + x = 0`. This file shows that $`C` is a smooth projective curve over $`k` of genus
$`3 = (4 - 1)(4 - 2) / 2`:

* $`C` is smooth of relative dimension one over $`k`, because its equation is nonsingular away from
  characteristic $`7` ({name}`TauCeti.forall_exists_aeval_pderiv_kleinQuartic_ne_zero`);
* $`C` is an integral proper curve over $`k`, because a nonsingular plane equation is irreducible
  ({name}`TauCeti.irreducible_kleinQuartic`);
* $`k` is the exact constant field of the function field of $`C`, which has genus $`3`, and the
  genus $`\dim_k H^1(C, \mathcal{O}_C)` of the scheme is $`3`.

These are the general statements for smooth projective plane curves in
{module}`TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Smooth` and
{module}`TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Genus`, specialized to the Klein quartic. In
characteristic $`7` the curve is singular at the point $`(1 : 2 : 4)`
({name}`TauCeti.forall_exists_aeval_pderiv_kleinQuartic_ne_zero_iff`).

## Main results

All in the namespace {name}`TauCeti.AlgebraicGeometry.projectivePlaneCurve`:

* {forward (full := TauCeti.AlgebraicGeometry.projectivePlaneCurve.smoothOfRelativeDimension_kleinQuartic)}`smoothOfRelativeDimension_kleinQuartic`:
  the Klein quartic is smooth of relative dimension one.
* {forward (full := TauCeti.AlgebraicGeometry.projectivePlaneCurve.isCurveOver_kleinQuartic)}`isCurveOver_kleinQuartic`:
  the Klein quartic is a curve over $`k`.
* {forward (full := TauCeti.AlgebraicGeometry.projectivePlaneCurve.isIntegrallyClosedIn_functionField_kleinQuartic)}`isIntegrallyClosedIn_functionField_kleinQuartic`:
  $`k` is the exact constant field of its function field.
* {forward (full := TauCeti.AlgebraicGeometry.projectivePlaneCurve.genus_functionField_kleinQuartic)}`genus_functionField_kleinQuartic`:
  its function field has genus $`3`.
* {forward (full := TauCeti.AlgebraicGeometry.projectivePlaneCurve.genus_kleinQuartic)}`genus_kleinQuartic`:
  *the Klein quartic has genus $`3`*, $`\dim_k H^1(C, \mathcal{O}_C) = 3`.

## References

* F. Klein, _Ueber die Transformation siebenter Ordnung der elliptischen Functionen_, Math. Ann.
  14 (1878), 428–471.
* W. Fulton, _Algebraic Curves_, Sections 5.1 and 8.3.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectivePlaneCurve

variable {k : Type u} [Field k]

/-- *The Klein quartic is smooth away from characteristic $`7`*: if $`7 \ne 0` in {lean}`k`, the
projective plane curve $`X_0^3 X_1 + X_1^3 X_2 + X_2^3 X_0 = 0` is smooth of relative dimension one
over {lean}`k`. -/
theorem smoothOfRelativeDimension_kleinQuartic (h7 : (7 : k) ≠ 0) :
    SmoothOfRelativeDimension 1
      (projectivePlaneCurve (isHomogeneous_kleinQuartic k) ↘ Spec (.of k)) :=
  smoothOfRelativeDimension _
    (forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure k) h7)

/-- If $`7 \ne 0` in {lean}`k`, the Klein quartic is an integral proper curve over {lean}`k`. -/
theorem isCurveOver_kleinQuartic (h7 : (7 : k) ≠ 0) :
    (projectivePlaneCurve (isHomogeneous_kleinQuartic k)).IsCurveOver k :=
  have : Fact (Irreducible (kleinQuartic k)) := ⟨irreducible_kleinQuartic h7⟩
  isCurveOver _ (forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure k) h7)

/-- If $`7 \ne 0` in {lean}`k`, then {lean}`k` is the exact constant field of the function field of
the Klein quartic. -/
theorem isIntegrallyClosedIn_functionField_kleinQuartic (h7 : (7 : k) ≠ 0) :
    haveI := isCurveOver_kleinQuartic h7
    IsIntegrallyClosedIn k (projectivePlaneCurve (isHomogeneous_kleinQuartic k)).functionField :=
  have : Fact (Irreducible (kleinQuartic k)) := ⟨irreducible_kleinQuartic h7⟩
  isIntegrallyClosedIn_functionField _
    (forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure k) h7)

/-- If $`7 \ne 0` in {lean}`k`, the function field of the Klein quartic has genus $`3`. -/
theorem genus_functionField_kleinQuartic (h7 : (7 : k) ≠ 0) :
    haveI := isCurveOver_kleinQuartic h7
    genus k (projectivePlaneCurve (isHomogeneous_kleinQuartic k)).functionField = 3 :=
  have : Fact (Irreducible (kleinQuartic k)) := ⟨irreducible_kleinQuartic h7⟩
  genus_functionField _ (forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure k) h7)

/-- *The Klein quartic has genus three*: if $`7 \ne 0` in {lean}`k`, the genus
$`\dim_k H^1(C, \mathcal{O}_C)` of the Klein quartic $`C : X_0^3 X_1 + X_1^3 X_2 + X_2^3 X_0 = 0` is
$`3 = (4 - 1)(4 - 2) / 2`. -/
theorem genus_kleinQuartic (h7 : (7 : k) ≠ 0) :
    haveI := isCurveOver_kleinQuartic h7
    haveI := isDiscreteValuationRing_stalk (isHomogeneous_kleinQuartic k)
      (forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure k) h7)
    haveI := finiteDimensional_cohomology_one_trivial_of_isProper k
      (X := projectivePlaneCurve (isHomogeneous_kleinQuartic k))
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
    (projectivePlaneCurve (isHomogeneous_kleinQuartic k)).genus k = 3 :=
  have : Fact (Irreducible (kleinQuartic k)) := ⟨irreducible_kleinQuartic h7⟩
  genus_eq _ (forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure k) h7)

end TauCeti.AlgebraicGeometry.projectivePlaneCurve
