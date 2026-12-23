/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Image.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Splitting
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree image and quotient at a weight-one base point

This file gives the weight-one counterparts of the general degree-image and degree-quotient results
of {module}`TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Image.Basic`, using the splitting theory of
{module}`TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Splitting`. These corollaries specialise to a
weight-one base point: the range statement restates the surjectivity proved in
{module}`TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Splitting` as an equality of subgroups, and
the inverse of
{name (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.classGroupQuotientPicZeroEquivInt)}`classGroupQuotientPicZeroEquivInt`
at a weight-one base point is computed explicitly as $`n \mapsto [n \cdot x_0]` using the splitting
section.

{module}`TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Image.Basic` computes the image of the
descended weighted degree unconditionally, the range of
{name (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.weightedDegreeClass)}`weightedDegreeClass`
$`w, h` is {name}`AddSubgroup.closure` of {name}`Set.range` $`w`, and identifies the degree quotient
$`\operatorname{Cl}(X) / \operatorname{Pic}^0` with that image. Those results are independent of the
weight-one splitting; this file adds the corollaries that _do_ use it.
{module}`TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Splitting` shows that a weight-one base point
makes the descended weighted degree _surjective_, with the degree section $`n \mapsto n \cdot [x_0]`
as an explicit right inverse. So:

* {forward (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.weightedDegreeClass_range_eq_top_of_weight_one)}`weightedDegreeClass_range_eq_top_of_weight_one`
  restates surjectivity at the {name}`AddSubgroup` level as
  $`\operatorname{range}(\operatorname{weightedDegreeClass}(w, h)) = \top`, the weight-one special
  case of the general
  {name (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.weightedDegreeClass_range_eq_top)}`weightedDegreeClass_range_eq_top`;
* {forward (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.classGroupQuotientPicZeroEquivInt_symm_apply_of_weight_one)}`classGroupQuotientPicZeroEquivInt_symm_apply_of_weight_one`
  computes the inverse of the degree quotient
  {name (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.classGroupQuotientPicZeroEquivInt)}`classGroupQuotientPicZeroEquivInt`
  $`: \operatorname{Cl}(X) / \operatorname{Pic}^0 \simeq_{+} \mathbb{Z}` at a weight-one base
  point through that right inverse: it sends $`n` to the class of $`n \cdot [x_0]`.

This file reuses
{name (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.classGroupQuotientPicZeroEquivInt)}`classGroupQuotientPicZeroEquivInt`
and
{name (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.classGroupQuotientPicZeroEquivInt_mk)}`classGroupQuotientPicZeroEquivInt_mk`
from {module}`TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Image.Basic`, together with
{name (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.degreeSection)}`degreeSection`,
{name (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.weightedDegreeClass_surjective)}`weightedDegreeClass_surjective`
and
{name (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.weightedDegreeClass_degreeSection_of_weight_one)}`weightedDegreeClass_degreeSection_of_weight_one`
from {module}`TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Splitting`.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

variable {X : Type*} {G : Type*} [AddCommGroup G] (S : OrderSystem X G)

namespace OrderSystem

/-- With a weight-one base point the descended weighted degree hits all of $`\mathbb{Z}`; this is
the weight-one specialization of {name}`weightedDegreeClass_range_eq_top`. -/
lemma weightedDegreeClass_range_eq_top_of_weight_one (w : X → ℤ) (h : S.IsWeightedDegreeZero w)
    {x₀ : X} (hx₀ : w x₀ = 1) : (weightedDegreeClass w h).range = ⊤ := by
  exact AddMonoidHom.range_eq_top.mpr (S.weightedDegreeClass_surjective w h hx₀)

/-- *The degree quotient at a weight-one base point.* With a weight-one base point the degree
section $`n \mapsto n \cdot [x_0]` is a right inverse of the descended weighted degree, so the
inverse of {name}`classGroupQuotientPicZeroEquivInt`
$`: \operatorname{Cl}(X) / \operatorname{Pic}^0 \simeq_{+} \mathbb{Z}` sends {lean}`n` to the class
of $`n \cdot [x_0]`. -/
lemma classGroupQuotientPicZeroEquivInt_symm_apply_of_weight_one (w : X → ℤ)
    (h : S.IsWeightedDegreeZero w) {x₀ : X} (hx₀ : w x₀ = 1) (n : ℤ) :
    (S.classGroupQuotientPicZeroEquivInt w h (S.weightedDegreeClass_surjective w h hx₀)).symm n =
      QuotientAddGroup.mk (S.degreeSection x₀ n) := by
  rw [AddEquiv.symm_apply_eq, classGroupQuotientPicZeroEquivInt_mk,
    S.weightedDegreeClass_degreeSection_of_weight_one w h hx₀ n]

end OrderSystem

end WeilDivisor

end AlgebraicGeometry

end TauCeti
