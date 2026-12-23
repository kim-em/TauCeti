/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
import scripts.DocRoles

set_option doc.verso true

/-!
# The sum of a degree-zero divisor as a point

A degree-zero divisor of $`F(W)` has a divisor class, and
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class` identifies the
degree-zero classes with the points of $`W`. Composing the two gives the sum map $`\sigma`, which
reads a degree-zero divisor as a point, and the principal divisors are exactly those it sends to
$`O`.

That last statement is the principal-divisor characterisation: $`\Sigma n_i (P_i)` is the divisor of
a function exactly when $`\Sigma n_i = 0` and $`\Sigma [n_i] P_i = O`. It is where the divisor
calculus meets the group law, and it is the existence criterion the divisor construction of the Weil
pairing uses to produce its functions.

## Main definitions

* {forward}`WeierstrassCurve.Affine.divisorSum`: *the sum of a degree-zero divisor*, as a point of
  $`W`. It is {name}`TauCeti.Divisor.degreeZeroClassHom` followed by the identification of the
  degree-zero classes with the points.

## Main results

* {forward}`WeierstrassCurve.Affine.divisorSum_pointPlace_sub_infinity`: $`\sigma((P) - (O)) = P`,
  the computation rule that fixes {forward (full := WeierstrassCurve.Affine.divisorSum)}`divisorSum`
  on the divisors it is read off from.
* {forward}`WeierstrassCurve.Affine.divisorSum_ofPoint_sub_ofPoint`: $`\sigma((P) - (Q)) = P - Q`,
  read through the point--place dictionary.
* {forward}`WeierstrassCurve.Affine.divisorSum_eq_zero_iff`: *a degree-zero divisor is principal
  exactly when its sum is $`O`.*
* {forward}`WeierstrassCurve.Affine.exists_principal_eq_sum_zsmul_iff`: a divisor
  $`\sum n_i ((P_i) - (O))` on rational points is principal exactly when $`\sum n_i P_i = O`.
* {forward}`WeierstrassCurve.Affine.exists_principal_eq_ofPoint_add_sub`: the divisor
  $`(P + Q) - (P) - ((Q) - (O))` is principal; a function with this divisor is the reciprocal of
  Miller's addition function for $`P` and $`Q`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.3.4 and III.3.5.
* {cite "stichtenoth2009"}[H. Stichtenoth, _Algebraic Function Fields and Codes_], I.4.

## Provenance

The principality criterion was previously formalized in the AINTLIB HasseWeil project (Chris
Birkbeck), Apache-2.0, at commit a302aeacd86053f9d5f991fbbf664e1cc1051d08, as the source's
principality lemma for degree-zero divisors of sum zero and its torsion specialization the source's
Weil-function existence lemma, both in the project's file HasseBound/WeilPairing/WeilFunction.lean.
Those are stated for the projective divisors of a smooth plane curve and are derived from a
linear-equivalence reduction $`D \sim (\sigma D) - (O)`;
{forward (full := WeierstrassCurve.Affine.divisorSum_eq_zero_iff)}`divisorSum_eq_zero_iff` below is
the function-field statement, obtained from the degree-zero class group instead.
-/

public section

namespace WeierstrassCurve.Affine

open TauCeti AlgebraicGeometry IsDedekindDomain

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

section Dedekind

variable [IsDedekindDomain W.CoordinateRing] [DecidableEq F]

/-- *The sum of a degree-zero divisor*, as a point of {lean}`W`: the point whose class is the class
of the divisor. On $`(P) - (O)` it is $`P`, and it is additive, so on $`\Sigma n_i (P_i)` it is
$`\Sigma [n_i] P_i`. -/
noncomputable def divisorSum :
    (Divisor.degree (k := F) (F := W.FunctionField)).ker →+ W.Point :=
  (W.pointEquivDegreeZeroDivisorClass.symm.toAddMonoidHom).comp
    (Divisor.degreeZeroClassHom W.isFunctionField)

/-- The defining formula for {name}`divisorSum`: the degree-zero class map, read back as a point.

Not {attr}`@[simp]`: the characterisation {forward}`divisorSum_eq_zero_iff` below is the
{tactic}`simp` form, and unfolding the composite first would keep it from firing. -/
theorem divisorSum_apply (D : (Divisor.degree (k := F) (F := W.FunctionField)).ker) :
    W.divisorSum D =
      W.pointEquivDegreeZeroDivisorClass.symm (Divisor.degreeZeroClassHom W.isFunctionField D) :=
  (rfl)

/-- *$`\sigma((P) - (O)) = P`.* -/
@[simp]
theorem divisorSum_pointPlace_sub_infinity {x y : F} (h : W.Nonsingular x y) :
    W.divisorSum ⟨WeilDivisor.ofPoint
          (Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h.left)) -
        WeilDivisor.ofPoint (Place.infinity W), by
      simpa only [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] using
        W.degreeClass_divisorClass_pointPlace_sub_infinity h.left⟩ = Point.some x y h := by
  rw [divisorSum_apply, AddEquiv.symm_apply_eq]
  exact Subtype.ext (by
    rw [Divisor.coe_degreeZeroClassHom_apply]
    exact (W.val_pointEquivDegreeZeroDivisorClass_some h).symm)

/-- *A degree-zero divisor is principal exactly when its sum is $`O`* (Silverman III.3.5). -/
@[simp]
theorem divisorSum_eq_zero_iff {D : (Divisor.degree (k := F) (F := W.FunctionField)).ker} :
    W.divisorSum D = 0 ↔ ∃ z : W.FunctionFieldˣ,
      Divisor.principal W.isFunctionField z = (D : Divisor F W.FunctionField) := by
  rw [divisorSum_apply, AddEquiv.map_eq_zero_iff]
  exact Divisor.degreeZeroClassHom_eq_zero_iff W.isFunctionField

end Dedekind

section Dictionary

variable [W.IsElliptic]

/-- The divisor $`(P) - (Q)` of two points has degree zero. -/
theorem ofPoint_sub_ofPoint_mem_ker_degree (P Q : W.Point) :
    WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace P).val -
        WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace Q).val ∈
      (Divisor.degree (k := F) (F := W.FunctionField)).ker := by
  rw [AddMonoidHom.mem_ker, map_sub, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
    (W.pointEquivDegreeOnePlace P).property, (W.pointEquivDegreeOnePlace Q).property, sub_self]

variable [DecidableEq F]

/-- *$`\sigma((P) - (Q)) = P - Q`*, for the places the point--place dictionary attaches to {lean}`P`
and {lean}`Q`. -/
@[simp]
theorem divisorSum_ofPoint_sub_ofPoint (P Q : W.Point) :
    W.divisorSum ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree P Q⟩ = P - Q := by
  have hO (R : W.Point) : W.divisorSum ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree R 0⟩ = R := by
    rcases R with _ | ⟨x, y, h⟩
    · exact (congrArg _ (Subtype.ext (sub_self _))).trans (map_zero _)
    · convert W.divisorSum_pointPlace_sub_infinity h using 3
      rw [coe_pointEquivDegreeOnePlace_some, Point.zero_def, coe_pointEquivDegreeOnePlace_zero]
  have hsplit : (⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree P Q⟩ :
      (Divisor.degree (k := F) (F := W.FunctionField)).ker) =
      ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree P 0⟩ -
        ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree Q 0⟩ :=
    Subtype.ext (sub_sub_sub_cancel_right _ _ _).symm
  rw [hsplit, map_sub, hO, hO]

/-- *The principal-divisor criterion on rational points* (Silverman III.3.5): the divisor
$`\sum n_i ((P_i) - (O))` is the divisor of a function exactly when $`\sum n_i P_i = O`. -/
theorem exists_principal_eq_sum_zsmul_iff {ι : Type*} (s : Finset ι) (n : ι → ℤ)
    (P : ι → W.Point) :
    (∃ z : W.FunctionFieldˣ, Divisor.principal W.isFunctionField z =
      ∑ i ∈ s, n i • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (P i)).val -
        WeilDivisor.ofPoint (Place.infinity W))) ↔ ∑ i ∈ s, n i • P i = 0 := by
  rw [← coe_pointEquivDegreeOnePlace_zero]
  have h := W.divisorSum_eq_zero_iff
    (D := ∑ i ∈ s, n i • ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree (P i) .zero⟩)
  simp only [map_sum, map_zsmul, divisorSum_ofPoint_sub_ofPoint, ← Point.zero_def, sub_zero,
    AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_zsmul] at h
  exact h.symm

/-- *$`(P + Q) - (P) - ((Q) - (O))` is the divisor of a function*, its sum being
$`(P + Q) - P - Q = O` (Silverman III.3.5). Such a function is the reciprocal $`v / \mathcal{l}` of
Miller's addition function $`\mathcal{l} / v`, for $`\mathcal{l}` the line through {lean}`P` and
{lean}`Q` (the tangent line if $`P = Q`) and $`v` the vertical line through $`P + Q`. -/
theorem exists_principal_eq_ofPoint_add_sub (P Q : W.Point) :
    ∃ z : W.FunctionFieldˣ, Divisor.principal W.isFunctionField z =
      WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (P + Q)).val -
        WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace P).val -
        (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace Q).val -
          WeilDivisor.ofPoint (Place.infinity W)) := by
  rw [← coe_pointEquivDegreeOnePlace_zero]
  exact W.divisorSum_eq_zero_iff (D := ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree (P + Q) P⟩ -
    ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree Q .zero⟩) |>.1
    (by rw [map_sub, divisorSum_ofPoint_sub_ofPoint, divisorSum_ofPoint_sub_ofPoint,
      ← Point.zero_def, sub_zero, add_sub_cancel_left, sub_self])

end Dictionary

end WeierstrassCurve.Affine

end
