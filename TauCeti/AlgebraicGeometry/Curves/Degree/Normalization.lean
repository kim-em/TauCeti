/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Modification
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of a line bundle on the normalization of a curve

Let $`X` be an integral proper curve over a field $`k`, possibly singular, and let
$`\nu : X' \longrightarrow X` be its normalization in its function field. Then pulling back along
$`\nu` preserves the Euler-characteristic degree of every line-bundle class:

$`\deg_k(\nu^* L) = \deg_k L`

({forward}`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_fromNormalization`). Thus
degrees on a singular integral curve can be computed on its regular model $`X'`.

The normalization is finite over $`X` because fields are universally Japanese
({name (full := TauCeti.AlgebraicGeometry.isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType)}`isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType`),
hence a modification
({name (full := TauCeti.AlgebraicGeometry.isModification_fromNormalization_fromSpecStalk_genericPoint)}`isModification_fromNormalization_fromSpecStalk_genericPoint`),
and degrees are invariant under finite modifications
({name}`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isModification`).

This adapts the normalization pullback degree lemma of QPainleve
({url}`https://github.com/q-painleve-lean/QPainleve`, Apache 2.0), which computes the same degree
through the cokernel of $`\mathcal{O}_X \longrightarrow \nu_* \mathcal{O}_{X'}`.

## References

* [The Stacks Project, Section 33.44](https://stacks.math.columbia.edu/tag/0AYQ): degrees on
  proper curves.
* Q. Liu, _Algebraic Geometry and Arithmetic Curves_, Section 7.3 (the degree of the pullback of
  a divisor along a finite morphism of curves).
-/

public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [((X.fromSpecStalk (genericPoint X)).normalization).Over (Spec (.of k))]
  [((X.fromSpecStalk (genericPoint X)).fromNormalization).IsOver (Spec (.of k))]

/-- *The degree on the normalization.* For an integral proper curve {lean}`X` over a field
{lean}`k`, possibly singular, the pullback of a line-bundle class to the normalization of {lean}`X`
in its function field has the same Euler-characteristic degree over {lean}`k`. -/
@[simp]
theorem eulerDegree_pullback_fromNormalization (a : LineBundleClass X) :
    eulerDegree k (pullback (X.fromSpecStalk (genericPoint X)).fromNormalization a) =
      eulerDegree k a := by
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  exact eulerDegree_pullback_of_isModification k _ a

end TauCeti.AlgebraicGeometry.LineBundleClass
