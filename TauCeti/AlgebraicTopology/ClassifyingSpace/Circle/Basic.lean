/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
public import TauCeti.AlgebraicTopology.ClassifyingSpace.FirstHomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.AlgebraicTopology.EilenbergMacLane.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
public import TauCeti.Topology.CWComplex.Classical.Circle
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The circle is the classifying space of $`\mathbb{Z}`

Milnor's classifying space {forward_lean (ns := TauCeti)}`classifyingSpace (Multiplicative ℤ)` is
homotopy equivalent to the circle, by a homotopy equivalence that induces the identity of
$`\mathbb{Z}` under the identifications of both fundamental groups with $`\mathbb{Z}`.

The equivalence is the map
{forward (full := TauCeti.circleToClassifyingSpace)}`circleToClassifyingSpace`, which wraps the
circle once around a loop at the base point of the classifying space representing the generator
$`\operatorname{ofAdd}(1)` of $`\mathbb{Z}`. Under the isomorphisms
{name}`Circle.fundamentalGroupMulEquiv`, the degree of a loop in the circle, and
{forward_lean (ns := TauCeti)}`classifyingSpaceFundamentalGroupMulEquiv`, the map induces the
identity of $`\mathbb{Z}`
({forward (full := TauCeti.classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_circleToClassifyingSpace)}`classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_circleToClassifyingSpace`):
both sides are homomorphisms out of $`\mathbb{Z}` that agree on the counterclockwise loop. Both
spaces are aspherical, so the map is a weak homotopy equivalence
({name}`TauCeti.IsAspherical.isWeakHomotopyEquivalence_iff`), and both are CW complexes, so
Whitehead's theorem makes it a homotopy equivalence.

The equivalence identifies the singular homology of the circle with coefficients in a commutative
ring $`k` with the group homology of $`\mathbb{Z}` with trivial coefficients $`k`, in every degree
({forward}`TauCeti.circleSingularHomologyIsoGroupHomology`). On integral first homology, the map
induced by {forward (full := TauCeti.circleToClassifyingSpace)}`circleToClassifyingSpace`, read
through {name}`TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology`, sends the Hurewicz class
of a loop of degree $`d` to the class of the $`1`-cycle at $`\operatorname{ofAdd}(d)`; in particular
the counterclockwise loop goes to the class of the generator $`\operatorname{ofAdd}(1)`
({forward}`TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology_map_circleToClassifyingSpace_expLoop`).

## Main definitions

* {forward}`TauCeti.circleToClassifyingSpace`: the based map from the circle to the classifying
  space of $`\mathbb{Z}` around a loop representing the generator.
* {forward}`TauCeti.circleHomotopyEquivClassifyingSpace`: the homotopy equivalence
  $`\operatorname{Circle} \simeq_h \operatorname{classifyingSpace}(\operatorname{Multiplicative}(\mathbb{Z}))`
  whose forward map is
  {forward (full := TauCeti.circleToClassifyingSpace)}`circleToClassifyingSpace`.
* {forward}`TauCeti.circleSingularHomologyIsoGroupHomology`: the isomorphism
  $`H_n(S^1; k) \cong H_n(\mathbb{Z}, k)`.

## Main results

* {forward}`TauCeti.classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_circleToClassifyingSpace`: the
  map induces the identity of $`\mathbb{Z}` on fundamental groups.
* {forward}`TauCeti.isWeakHomotopyEquivalence_circleToClassifyingSpace`: it is a weak homotopy
  equivalence.
* {forward}`FundamentalGroup.classifyingSpaceFirstHomologyAddEquiv_map_circleToClassifyingSpace` and
  {forward}`FundamentalGroup.classifyingSpaceFirstHomologyAddEquivGroupHomology_map_circleToClassifyingSpace`
  state that on integral first homology the class of a loop goes to the class of its degree, in
  $`\mathbb{Z}^{\mathrm{ab}}` and in $`H_1(\mathbb{Z}, \mathbb{Z})` respectively.
* {forward}`TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology_map_circleToClassifyingSpace_expLoop`:
  the counterclockwise loop goes to the class of the generator in $`H_1(\mathbb{Z}, \mathbb{Z})`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 1.B, Theorem 1B.8.
* K. S. Brown, _Cohomology of Groups_, GTM 87, Springer, 1982, Section II.4.
* J. Milnor, _Construction of universal bundles, II_, Ann. of Math. 63 (1956), 430--436.
-/

public section

noncomputable section

namespace TauCeti

open scoped Topology Topology.Homotopy
open CategoryTheory TauCeti.HurewiczOne

/-- The based map from the circle to the classifying space of $`\mathbb{Z}` that goes once around a
loop at the base point representing the generator $`\operatorname{ofAdd}(1)` of $`\mathbb{Z}`. The
point $`\exp(2\pi i t)` goes to the value of the loop at $`t`. -/
def circleToClassifyingSpace : C(Circle, classifyingSpace (Multiplicative ℤ)) :=
  (Quotient.out (FundamentalGroup.toPath
    ((classifyingSpaceFundamentalGroupMulEquiv (Multiplicative ℤ)).symm
      (Multiplicative.ofAdd 1)))).toCircle

/-- The map from the circle preserves the base points. -/
@[simp]
theorem circleToClassifyingSpace_one :
    circleToClassifyingSpace 1 = classifyingSpaceBasepoint (Multiplicative ℤ) :=
  Path.toCircle_one _

/-- *The map from the circle induces the identity of $`\mathbb{Z}` on fundamental groups*, under the
identification {name}`Circle.fundamentalGroupMulEquiv` of $`\pi_1(S^1)` with $`\mathbb{Z}` by the
degree, and the identification {name}`classifyingSpaceFundamentalGroupMulEquiv` of the fundamental
group of the classifying space with $`\mathbb{Z}`. -/
@[simp]
theorem classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_circleToClassifyingSpace
    (γ : FundamentalGroup Circle 1) :
    classifyingSpaceFundamentalGroupMulEquiv (Multiplicative ℤ)
        (FundamentalGroup.mapOfEq circleToClassifyingSpace circleToClassifyingSpace_one γ) =
      Circle.fundamentalGroupMulEquiv 1 γ :=
  Circle.apply_mapOfEq_toCircle_of_apply_eq_ofAdd_one
    (classifyingSpaceFundamentalGroupMulEquiv (Multiplicative ℤ)).toMonoidHom _
    (by rw [MulEquiv.coe_toMonoidHom, FundamentalGroup.fromPath_mk_out,
      MulEquiv.apply_symm_apply]) γ

/-- *The map from the circle to the classifying space of $`\mathbb{Z}` is a weak homotopy
equivalence.* Both spaces are aspherical and the map induces an isomorphism of fundamental groups.
-/
theorem isWeakHomotopyEquivalence_circleToClassifyingSpace :
    circleToClassifyingSpace.IsWeakHomotopyEquivalence := by
  refine ((IsAspherical.mk inferInstance fun _ ↦ inferInstance).isWeakHomotopyEquivalence_iff
    (isEilenbergMacLaneSpaceOne_classifyingSpace (Multiplicative ℤ)).isAspherical
    circleToClassifyingSpace_one).2
    (Circle.bijective_mapOfEq_toCircle_of_apply_eq_ofAdd_one _ _
      (by rw [FundamentalGroup.fromPath_mk_out, MulEquiv.apply_symm_apply]))

/-- *The circle is homotopy equivalent to the classifying space of $`\mathbb{Z}`*, by Whitehead's
theorem applied to {name}`circleToClassifyingSpace`. Its forward map induces the identity of
$`\mathbb{Z}` on fundamental groups
({name}`classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_circleToClassifyingSpace`). -/
def circleHomotopyEquivClassifyingSpace :
    ContinuousMap.HomotopyEquiv Circle (classifyingSpace (Multiplicative ℤ)) :=
  isWeakHomotopyEquivalence_circleToClassifyingSpace.homotopyEquiv

/-- The forward map of the homotopy equivalence is {name}`circleToClassifyingSpace`. -/
@[simp]
theorem circleHomotopyEquivClassifyingSpace_toFun :
    circleHomotopyEquivClassifyingSpace.toFun = circleToClassifyingSpace :=
  isWeakHomotopyEquivalence_circleToClassifyingSpace.homotopyEquiv_toFun

/-! ### Homology -/

/-- *The homology of the circle is the group homology of $`\mathbb{Z}`.* For every commutative ring
{lean}`k`, the singular homology $`H_n(S^1; k)` is Mathlib's group homology $`H_n(\mathbb{Z}, k)` of
the trivial representation: the map induced by {name}`TauCeti.circleHomotopyEquivClassifyingSpace`
followed by {name}`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. -/
def circleSingularHomologyIsoGroupHomology (k : Type) [CommRing k] (n : ℕ) :
    ((singularChains k).obj (TopCat.of Circle)).homology n ≅
      groupHomology (Rep.trivial k (Multiplicative ℤ) k) n :=
  circleHomotopyEquivClassifyingSpace.singularHomologyIso (ModuleCat.of k k) n ≪≫
    classifyingSpaceSingularHomologyIsoGroupHomology k (Multiplicative ℤ) n

/-- The identification {name}`TauCeti.circleSingularHomologyIsoGroupHomology` is the map induced on
homology by {name}`TauCeti.circleToClassifyingSpace`, followed by
{name}`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. -/
theorem circleSingularHomologyIsoGroupHomology_hom (k : Type) [CommRing k] (n : ℕ) :
    (circleSingularHomologyIsoGroupHomology k n).hom =
      HomologicalComplex.homologyMap ((singularChains k).map
          (TopCat.ofHom circleToClassifyingSpace)) n ≫
        (classifyingSpaceSingularHomologyIsoGroupHomology k (Multiplicative ℤ) n).hom := by
  rw [← circleHomotopyEquivClassifyingSpace_toFun]
  -- `Iso.trans_hom` does not rewrite here: the two isomorphisms are composed along a
  -- definitional equality of `singularHomologyFunctor` with the homology of `singularChains`.
  exact congrArg (· ≫ (classifyingSpaceSingularHomologyIsoGroupHomology k (Multiplicative ℤ) n).hom)
    (circleHomotopyEquivClassifyingSpace.singularHomologyIso_hom (ModuleCat.of k k) n)

end TauCeti

namespace FundamentalGroup

open CategoryTheory TauCeti TauCeti.HurewiczOne

/-- On integral first homology, {name}`TauCeti.circleToClassifyingSpace` sends the Hurewicz class of
a loop at $`1` to the class in $`\mathbb{Z}^{\mathrm{ab}}` of its degree, read through
{name}`Circle.fundamentalGroupMulEquiv`. -/
theorem classifyingSpaceFirstHomologyAddEquiv_map_circleToClassifyingSpace
    (γ : FundamentalGroup Circle 1) :
    classifyingSpaceFirstHomologyAddEquiv (Multiplicative ℤ)
      ((HomologicalComplex.homologyMap ((singularChains ℤ).map
        (TopCat.ofHom circleToClassifyingSpace)) 1).hom
          (hurewiczHomologyAddEquiv (X := TopCat.of Circle) 1 (.refl ℤ)
            (Additive.ofMul (Group.Abelianization.of γ)))) =
      Additive.ofMul (Group.Abelianization.of (Circle.fundamentalGroupMulEquiv 1 γ)) := by
  rw [homologyMap_hurewiczHomologyAddEquiv_mapOfEq _ circleToClassifyingSpace_one, toMul_ofMul,
    Group.Abelianization.map_of, classifyingSpaceFirstHomologyAddEquiv_hurewiczHomologyAddEquiv]
  -- `TopCat.ofHom circleToClassifyingSpace` has underlying continuous map
  -- `circleToClassifyingSpace` by `TopCat.hom_ofHom`, which `rw` cannot reach under the dependent
  -- base point proof.
  simp only [TopCat.hom_ofHom,
    classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_circleToClassifyingSpace]

/-- *The first homology of the circle agrees with the first group homology of $`\mathbb{Z}`.* Under
{name}`TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology`, the map induced by
{name}`TauCeti.circleToClassifyingSpace` sends the Hurewicz class of a loop {lean}`γ` at $`1` to the
class in $`H_1(\mathbb{Z}, \mathbb{Z})` of the $`1`-cycle, with coefficient $`1`, at the degree of
{lean}`γ`. -/
theorem classifyingSpaceFirstHomologyAddEquivGroupHomology_map_circleToClassifyingSpace
    (γ : FundamentalGroup Circle 1) :
    classifyingSpaceFirstHomologyAddEquivGroupHomology (Multiplicative ℤ)
      ((HomologicalComplex.homologyMap ((singularChains ℤ).map
        (TopCat.ofHom circleToClassifyingSpace)) 1).hom
          (hurewiczHomologyAddEquiv (X := TopCat.of Circle) 1 (.refl ℤ)
            (Additive.ofMul (Group.Abelianization.of γ)))) =
      groupHomology.H1π (Rep.trivial ℤ (Multiplicative ℤ) ℤ)
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial ℤ (Multiplicative ℤ) ℤ)).inv
          (Finsupp.single (Circle.fundamentalGroupMulEquiv 1 γ) 1)) := by
  rw [classifyingSpaceFirstHomologyAddEquivGroupHomology_apply,
    classifyingSpaceFirstHomologyAddEquiv_map_circleToClassifyingSpace,
    TensorProduct.rid_symm_apply, groupHomology.H1AddEquivOfIsTrivial_symm_tmul]

end FundamentalGroup

namespace TauCeti

open CategoryTheory _root_.FundamentalGroup TauCeti.HurewiczOne

/-- The counterclockwise loop {name}`Circle.expLoop` corresponds, under
{name}`TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology`, to the class in
$`H_1(\mathbb{Z}, \mathbb{Z})` of the $`1`-cycle at the generator $`\operatorname{ofAdd}(1)` with
coefficient $`1`. -/
theorem classifyingSpaceFirstHomologyAddEquivGroupHomology_map_circleToClassifyingSpace_expLoop :
    classifyingSpaceFirstHomologyAddEquivGroupHomology (Multiplicative ℤ)
      ((HomologicalComplex.homologyMap ((singularChains ℤ).map
        (TopCat.ofHom circleToClassifyingSpace)) 1).hom
          (hurewiczHomologyAddEquiv (X := TopCat.of Circle) 1 (.refl ℤ)
            (Additive.ofMul (Group.Abelianization.of
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)))))) =
      groupHomology.H1π (Rep.trivial ℤ (Multiplicative ℤ) ℤ)
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial ℤ (Multiplicative ℤ) ℤ)).inv
          (Finsupp.single (Multiplicative.ofAdd 1) 1)) := by
  rw [classifyingSpaceFirstHomologyAddEquivGroupHomology_map_circleToClassifyingSpace,
    Circle.fundamentalGroupMulEquiv_expLoop]

end TauCeti
