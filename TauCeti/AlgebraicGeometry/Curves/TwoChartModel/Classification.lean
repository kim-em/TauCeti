/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AlgHom
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import scripts.DocRoles

set_option doc.verso true

/-!
# Every regular proper curve is the two-chart model of its function field

Let $`X` be a curve over a field $`k` (an integral scheme, proper and of dimension one over $`k`)
which is regular, in the sense that its local rings away from the generic point are discrete
valuation rings, and let $`K = k(X)` be its function field. For any $`x \in K` transcendental over
$`k`, the two-chart model $`M = \operatorname{twoChartModel}(hF, hx)` of $`K`, glued from the
normalizations of $`k[x]` and $`k[x^{-1}]` in $`K`, is a regular proper curve over $`k` with
function field $`K`. This file proves that *$`X` is isomorphic to $`M`* over $`k`, by the unique
isomorphism whose pullback of rational functions is the identification $`k(M) \simeq_{k} K` (an
isomorphism of $`k`-algebras) ({name}`TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv`).

Both $`X` and $`M` are integral, have valuation rings as local rings (the function field at the
generic point, a discrete valuation ring elsewhere), and are proper over $`k`. So the morphism
$`\operatorname{Spec} K \longrightarrow M` through the generic point extends uniquely to a
$`k`-morphism $`X \longrightarrow M`, and the morphism $`\operatorname{Spec} K \longrightarrow X`
through the generic point extends uniquely to a $`k`-morphism $`M \longrightarrow X`
({name}`AlgebraicGeometry.Scheme.homOfFunctionField`). Both composites restrict to the identity at
the generic point, and a morphism into a separated scheme is determined there, so they are inverse
isomorphisms ({name}`AlgebraicGeometry.Scheme.isoOfFunctionFieldAlgEquiv`).

Thus every regular proper curve over $`k` is, up to a canonical isomorphism, the normalization of
the projective line in its function field. This is the object half of the correspondence between
function fields of one variable and regular proper curves; the morphism half, for two-chart
models, is {name}`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom`.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.isoTwoChartModel`: the isomorphism of a regular proper curve
  $`X` over $`k` with the two-chart model of $`k(X)` built from a transcendental $`x \in k(X)`.

## Main results

* the instances that the hom of {forward}`AlgebraicGeometry.Scheme.isoTwoChartModel` for $`X` is
  over $`\operatorname{Spec} k`, and that its inv is over $`\operatorname{Spec} k` too.
* {forward}`AlgebraicGeometry.Scheme.functionFieldMap_isoTwoChartModel_hom`: the pullback of
  rational functions along the isomorphism $`X \longrightarrow M` is the identification
  $`k(M) \simeq_{k} k(X)` (an isomorphism of $`k`-algebras), and
  {forward}`AlgebraicGeometry.Scheme.functionFieldMap_isoTwoChartModel_inv` the same for its
  inverse.
* {forward}`AlgebraicGeometry.Scheme.eq_isoTwoChartModel_hom_iff`: a dominant $`k`-morphism
  $`X \longrightarrow M` is this isomorphism exactly when its pullback of rational functions is that
  identification.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Theorem I.6.9 and
  Corollary I.6.12.
* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Appendix B.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]
  {x : X.functionField} (hx : x ≠ 0) (hxt : Transcendental k x)

variable [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

/-- *A regular proper curve is the two-chart model of its function field*: for a curve {lean}`X`
over {lean}`k` whose codimension-one local rings are discrete valuation rings and $`x \in k(X)`
transcendental over {lean}`k`, the isomorphism of {lean}`X` with the two-chart model of $`k(X)`
built from {lean}`x`. It is the unique dominant {lean}`k`-morphism whose pullback of rational
functions is the identification of the function field of the model with $`k(X)`
({forward}`eq_isoTwoChartModel_hom_iff`). -/
noncomputable def isoTwoChartModel :
    X ≅ twoChartModel (IsCurveOver.isFunctionField (k := k) (X := X)) hx :=
  isoOfFunctionFieldAlgEquiv (IsCurveOver.valuationRing_stalk k X)
    (twoChartModel.valuationRing_stalk) (twoChartModel.functionFieldEquiv hxt)

/-- The isomorphism $`X \longrightarrow M` of {name}`isoTwoChartModel` is a morphism over {lean}`k`.
-/
instance : (X.isoTwoChartModel hx hxt).hom.IsOver (Spec (.of k)) := by
  rw [isoTwoChartModel]
  infer_instance

/-- The isomorphism $`M \longrightarrow X` of {name}`isoTwoChartModel` is a morphism over {lean}`k`.
-/
instance : (X.isoTwoChartModel hx hxt).inv.IsOver (Spec (.of k)) := by
  rw [isoTwoChartModel]
  infer_instance

/-- *The pullback of rational functions along $`X \cong M` is the identification of function
fields*: under the identification the $`k`-algebra isomorphism $`k(M) \simeq k(X)` of the function
field of the two-chart model of $`k(X)`, the pullback along the isomorphism $`X \longrightarrow M`
of {name}`isoTwoChartModel` is the identity. -/
@[simp]
theorem functionFieldMap_isoTwoChartModel_hom (z : X.functionField) :
    (X.isoTwoChartModel hx hxt).hom.functionFieldMap
      ((twoChartModel.functionFieldEquiv hxt).symm z) = z := by
  simp [isoTwoChartModel]

/-- The pullback of rational functions along the isomorphism $`M \longrightarrow X` of
{name}`isoTwoChartModel` is the identification the $`k`-algebra isomorphism $`k(X) \simeq k(M)` of
$`k(X)` with the function field of the two-chart model. -/
@[simp]
theorem functionFieldMap_isoTwoChartModel_inv (z : X.functionField) :
    (X.isoTwoChartModel hx hxt).inv.functionFieldMap z =
      (twoChartModel.functionFieldEquiv hxt).symm z := by
  simp [isoTwoChartModel]

/-- *A regular proper curve is the two-chart model of its function field in exactly one way*: a
dominant {lean}`k`-morphism $`f : X \longrightarrow M` to the two-chart model of $`k(X)` is the
isomorphism of {name}`isoTwoChartModel` exactly when, under the identification
$`k(M) \simeq_{k} k(X)` (an isomorphism of $`k`-algebras), its pullback of rational functions is the
identity. -/
theorem eq_isoTwoChartModel_hom_iff
    (f : X ⟶ twoChartModel (IsCurveOver.isFunctionField (k := k) (X := X)) hx)
    [f.IsOver (Spec (.of k))] [IsDominant f] :
    f = (X.isoTwoChartModel hx hxt).hom ↔
      ∀ z, f.functionFieldMap ((twoChartModel.functionFieldEquiv hxt).symm z) = z := by
  refine ⟨fun h ↦ h ▸ functionFieldMap_isoTwoChartModel_hom X hx hxt, fun h ↦ ?_⟩
  refine Hom.ext_of_functionFieldMap_eq (Spec (.of k)) ?_
  ext a
  obtain ⟨z, rfl⟩ := (twoChartModel.functionFieldEquiv hxt).symm.surjective a
  rw [h, functionFieldMap_isoTwoChartModel_hom]

end AlgebraicGeometry.Scheme
