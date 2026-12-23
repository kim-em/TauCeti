/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Circle.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.LocalCoefficients
import TauCeti.AlgebraicTopology.ClassifyingSpace.Monodromy
import TauCeti.AlgebraicTopology.Cohomology.Twisted.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
public import TauCeti.RepresentationTheory.Cyclic.IntSign
public import TauCeti.RepresentationTheory.Homological.GroupHomology.InfiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InfiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.GroupHomology.LowDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# Homology and cohomology of the circle with local coefficients

A representation $`A` of $`\mathbb{Z}` over a commutative ring $`k` gives a local coefficient system
on the circle ({forward}`TauCeti.circleLocalSystem` of $`A`): the system
{name}`TauCeti.classifyingSpaceLocalSystem` of $`k` and $`A` on Milnor's classifying space of
$`\mathbb{Z}`, pulled back along the homotopy equivalence
{name}`TauCeti.circleHomotopyEquivClassifyingSpace`. On the classifying space this system has
monodromy {name}`Rep.ρ` of $`A` ({name}`TauCeti.classifyingSpaceLocalSystem_map_comp_basepointIso`),
and the map from the circle induces the identity of $`\mathbb{Z}` on fundamental groups
({name}`TauCeti.classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_circleToClassifyingSpace`), so the
monodromy of the pulled back system around the circle is $`T = \rho_A(\operatorname{ofAdd}(1))`
({forward}`TauCeti.circleLocalSystem_map_comp_basepointIso`).

A homotopy equivalence induces isomorphisms on homology with local coefficients, and the homology of
the classifying space with these coefficients is group homology, so
$`H_n(S^1; A) \cong H_n(\mathbb{Z}, A)` ({forward}`TauCeti.circleTwistedHomologyIsoGroupHomology`).
The group homology of the infinite cyclic group
({module}`TauCeti.RepresentationTheory.Homological.GroupHomology.InfiniteCyclic`) then computes it:

* $`H_0(S^1; A) \cong A / (T - 𝟙) A` ({forward}`TauCeti.circleTwistedHomologyIso₀`);
* $`H_1(S^1; A) \cong \ker(T - 𝟙)` ({forward}`TauCeti.circleTwistedHomologyIso₁`);
* $`H_n(S^1; A) = 0` for $`n \ge 2` ({forward}`TauCeti.isZero_circleTwistedHomology_add_two`).

This agrees with the homology of the cellular complex of the circle with one vertex and one edge,
whose differential compares the coefficient transported once around the edge with the coefficient at
its start. That cellular complex is computed separately, on the circle as a wedge of one circle, in
{module -checked}`TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.WedgeCircles`: its
differential is $`𝟙 - T` with the coefficient of the edge read at its tail
({name (scope := "TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.WedgeCircles")}`TauCeti.WedgeSum.circleOneChain_comp_twistedCellularDifferential_zero`),
and $`T^{-1} - 𝟙` read at its head. Both have the same kernel and image as $`T - 𝟙`, so the homology
is the one above.

For the rank-one integral system of monodromy $`-1`, coming from the sign representation
{name}`TauCeti.intSignRep` ({module}`TauCeti.RepresentationTheory.Cyclic.IntSign`), $`T - 𝟙` is
$`-2`; the cellular differential is $`2` read at the tail of the edge and $`-2` read at its head.
Its homology is $`H_0 = \mathbb{Z} / 2`
({forward}`TauCeti.circleTwistedHomologyIntSignRepIso₀ZMod`), $`H_1 = 0`
({forward}`TauCeti.isZero_circleTwistedHomology_one_intSignRep`) and zero above, although the circle
with constant integral coefficients has $`H_0 = H_1 = \mathbb{Z}`: a cycle running twice around the
circle has coefficient $`a + (-1) a = 0`. This local system is the orientation system of the Möbius
line bundle over the circle, the simplest nonorientable line bundle; in Morse–Bott homology such
systems are the coefficients carried by critical circles whose negative normal bundle is a Möbius
line.

Dually, the cochains of the circle with coefficients in {forward}`TauCeti.circleLocalSystem` of $`A`
and values in a $`k`-module $`N` are the maps from its twisted chains to $`N`. A homotopy
equivalence also induces isomorphisms on this cohomology, with no hypothesis on $`A`
({name}`ContinuousMap.HomotopyEquiv.isIso_twistedCohomologyMap`), so it is the group cohomology of
$`\mathbb{Z}` with coefficients in $`\operatorname{Hom}_k(A, N)`
({forward}`TauCeti.circleTwistedCohomologyIsoGroupCohomology`). The generator acts on
$`\operatorname{Hom}_k(A, N)` through precomposition with $`T`, so this is the cohomology of the
dual complex
$`\operatorname{Hom}_k(A, N) --(\varphi \mapsto \varphi \circ (T - 𝟙))-\to \operatorname{Hom}_k(A, N)`:

* $`H^0(S^1; A, N) \cong \{\varphi \mid \varphi \circ (T - 𝟙) = 0\}`
  ({forward}`TauCeti.circleTwistedCohomologyIso₀`);
* $`H^1(S^1; A, N) \cong \operatorname{Hom}_k(A, N) / \{\varphi \circ (T - 𝟙)\}`
  ({forward}`TauCeti.circleTwistedCohomologyIso₁`);
* $`H^n(S^1; A, N) = 0` for $`n \ge 2` ({forward}`TauCeti.isZero_circleTwistedCohomology_add_two`).

For the sign system with values in $`\mathbb{Z}`, precomposition with $`T - 𝟙 = -2` is
multiplication by $`-2` on $`\operatorname{Hom}(\mathbb{Z}, \mathbb{Z}) \cong \mathbb{Z}`, so
$`H^0 = 0` ({forward}`TauCeti.isZero_circleTwistedCohomology_zero_intSignRep`) and
$`H^1 = \mathbb{Z} / 2` ({forward}`TauCeti.circleTwistedCohomologyIntSignRepIso₁ZMod`): the torsion
of $`H_0` reappears in $`H^1`, as the universal coefficient theorem predicts.

## Main definitions

* {forward}`TauCeti.circleLocalSystem`: the local system on the circle of a representation of
  $`\mathbb{Z}`.
* {forward}`TauCeti.circleLocalSystemBasepointIso`: its fibre at the base point is $`A`.
* {forward}`TauCeti.circleTwistedHomologyIsoGroupHomology`: $`H_n(S^1; A) \cong H_n(\mathbb{Z}, A)`.
* {forward}`TauCeti.circleTwistedHomologyIso₀`, {forward}`TauCeti.circleTwistedHomologyIso₁`: the
  homology in degrees $`0` and $`1`.
* {forward}`TauCeti.circleTwistedHomologyIntSignRepIso₀ZMod`:
  $`H_0(S^1; \mathbb{Z}^-) \cong \mathbb{Z} / 2`.
* {forward}`TauCeti.circleTwistedCohomologyIsoGroupCohomology`:
  $`H^n(S^1; A, N) \cong H^n(\mathbb{Z}, \operatorname{Hom}_k(A, N))`.
* {forward}`TauCeti.circleTwistedCohomologyIso₀`, {forward}`TauCeti.circleTwistedCohomologyIso₁`:
  the cohomology in degrees $`0` and $`1`.
* {forward}`TauCeti.circleTwistedCohomologyIntSignRepIso₁ZMod`:
  $`H^1(S^1; \mathbb{Z}^-, \mathbb{Z}) \cong \mathbb{Z} / 2`.

## Main results

* {forward}`TauCeti.circleLocalSystem_map_comp_basepointIso`: transport around a loop acts through
  its degree.
* {forward}`TauCeti.isZero_circleTwistedHomology_add_two`: $`H_n(S^1; A) = 0` for $`n \ge 2`.
* {forward}`TauCeti.isZero_circleTwistedHomology_one_intSignRep`: $`H_1(S^1; \mathbb{Z}^-) = 0`.
* {forward}`TauCeti.isZero_circleTwistedCohomology_add_two`: $`H^n(S^1; A, N) = 0` for $`n \ge 2`.
* {forward}`TauCeti.isZero_circleTwistedCohomology_zero_intSignRep`:
  $`H^0(S^1; \mathbb{Z}^-, \mathbb{Z}) = 0`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.H (homology with
  local coefficients, and its cellular computation).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (orientation local systems of the negative
  bundles in Morse–Bott homology).
-/

public section

noncomputable section

open CategoryTheory TauCeti.LocalCoefficientSystem

namespace TauCeti

variable {k : Type} [CommRing k] (A : Rep k (Multiplicative ℤ))

/-- The local coefficient system on the circle associated to a representation {lean}`A` of
$`\mathbb{Z}`: the system of {lean}`A` on the classifying space of $`\mathbb{Z}`, pulled back to the
circle. Its monodromy around the circle is {lean}`A.ρ (Multiplicative.ofAdd 1)`
({forward}`TauCeti.circleLocalSystem_map_comp_basepointIso`). -/
abbrev circleLocalSystem : LocalCoefficientSystem k (TopCat.of Circle) :=
  (pullback (TopCat.ofHom circleHomotopyEquivClassifyingSpace.toFun).hom).obj
    (classifyingSpaceLocalSystem k A)

/-- Identify the fibre of {lean}`circleLocalSystem A` at the base point $`1` with {lean}`A`: the
circle's base point goes to the base point of the classifying space, whose fibre is {lean}`A` by
{name}`TauCeti.classifyingSpaceLocalSystemBasepointIso`. -/
def circleLocalSystemBasepointIso :
    (circleLocalSystem A).obj (FundamentalGroupoid.mk 1) ≅ ModuleCat.of k A :=
  eqToIso (show (circleLocalSystem A).obj (FundamentalGroupoid.mk 1) =
      (classifyingSpaceLocalSystem k A).obj
        (FundamentalGroupoid.mk (classifyingSpaceBasepoint (Multiplicative ℤ))) from
    congrArg (classifyingSpaceLocalSystem k A).obj (congrArg FundamentalGroupoid.mk (by simp))) ≪≫
    classifyingSpaceLocalSystemBasepointIso k A

/-- *The monodromy of {lean}`circleLocalSystem A`*: under {name}`circleLocalSystemBasepointIso`,
transport around a loop at $`1` is the action of its degree, so the loop going once around the
circle acts by {lean}`A.ρ (Multiplicative.ofAdd 1)`. -/
@[reassoc]
theorem circleLocalSystem_map_comp_basepointIso (γ : FundamentalGroup Circle 1) :
    (circleLocalSystem A).map γ.asHom ≫ (circleLocalSystemBasepointIso A).hom =
      (circleLocalSystemBasepointIso A).hom ≫
        ModuleCat.ofHom (A.ρ (Circle.fundamentalGroupMulEquiv 1 γ)) := by
  have h : (TopCat.ofHom circleHomotopyEquivClassifyingSpace.toFun).hom 1 =
      classifyingSpaceBasepoint (Multiplicative ℤ) := by
    simp
  rw [circleLocalSystemBasepointIso, Iso.trans_hom, eqToIso.hom,
    pullback_obj_map_comp_eqToHom_assoc _ h, classifyingSpaceLocalSystem_map_comp_basepointIso]
  simp [classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_circleToClassifyingSpace]

/-- *The homology of the circle with local coefficients is the group homology of $`\mathbb{Z}`*: the
map induced by the homotopy equivalence with the classifying space of $`\mathbb{Z}`, followed by
{name}`TauCeti.classifyingSpaceTwistedHomologyIsoGroupHomology`. -/
def circleTwistedHomologyIsoGroupHomology (n : ℕ) :
    twistedHomology (circleLocalSystem A) n ≅ groupHomology A n :=
  have := circleHomotopyEquivClassifyingSpace.isIso_twistedHomologyMap
    (classifyingSpaceLocalSystem k A) n
  asIso (twistedHomologyMap (TopCat.ofHom circleHomotopyEquivClassifyingSpace.toFun)
    (classifyingSpaceLocalSystem k A) n) ≪≫ classifyingSpaceTwistedHomologyIsoGroupHomology k A n

/-- *The zeroth homology of the circle with local coefficients* in a representation {lean}`A` of
$`\mathbb{Z}` is the module of coinvariants $`A / (T - 𝟙) A` of the monodromy
$`T = \rho_A(\operatorname{ofAdd}(1))`. -/
def circleTwistedHomologyIso₀ :
    twistedHomology (circleLocalSystem A) 0 ≅
      ModuleCat.of k (A ⧸ LinearMap.range (A.ρ (Multiplicative.ofAdd 1) - LinearMap.id)) :=
  circleTwistedHomologyIsoGroupHomology A 0 ≪≫
    TauCeti.groupHomology.H0IsoOfForallMemZpowers A Int.mem_zpowers_ofAdd_one

/-- *The first homology of the circle with local coefficients* in a representation {lean}`A` of
$`\mathbb{Z}` is the module of invariants $`\ker (T - 𝟙)` of the monodromy
$`T = \rho_A(\operatorname{ofAdd}(1))`. -/
def circleTwistedHomologyIso₁ :
    twistedHomology (circleLocalSystem A) 1 ≅
      ModuleCat.of k (LinearMap.ker (A.ρ (Multiplicative.ofAdd 1) - LinearMap.id)) :=
  circleTwistedHomologyIsoGroupHomology A 1 ≪≫
    Rep.InfiniteCyclicGroup.groupHomologyIso₁ A Int.mem_zpowers_ofAdd_one
      Int.not_isOfFinOrder_ofAdd_one

/-- *The homology of the circle with local coefficients vanishes in degrees at least $`2`.* -/
theorem isZero_circleTwistedHomology_add_two (n : ℕ) :
    Limits.IsZero (twistedHomology (circleLocalSystem A) (n + 2)) :=
  (Rep.InfiniteCyclicGroup.isZero_groupHomology_add_two A Int.mem_zpowers_ofAdd_one
    Int.not_isOfFinOrder_ofAdd_one n).of_iso
    (circleTwistedHomologyIsoGroupHomology A (n + 2))

/-- *The circle with integral coefficients of monodromy $`-1` has $`H_0 = \mathbb{Z} / 2`.* -/
def circleTwistedHomologyIntSignRepIso₀ZMod :
    twistedHomology (circleLocalSystem intSignRep) 0 ≅ ModuleCat.of ℤ (ZMod 2) :=
  circleTwistedHomologyIso₀ intSignRep ≪≫
    (Submodule.quotEquivOfEq _ _
        (range_intSignRep_ρ_ofAdd_one_sub_id.trans (by rw [Nat.cast_ofNat])) ≪≫ₗ
      (Int.quotientSpanNatEquivZMod 2).toAddEquiv.toIntLinearEquiv).toModuleIso

/-- *The circle with integral coefficients of monodromy $`-1` has $`H_1 = 0`*: no nonzero integer
is fixed by $`-1`. -/
theorem isZero_circleTwistedHomology_one_intSignRep :
    Limits.IsZero (twistedHomology (circleLocalSystem intSignRep) 1) := by
  refine Limits.IsZero.of_iso ?_ (circleTwistedHomologyIso₁ intSignRep)
  have h : LinearMap.ker (intSignRep.ρ (Multiplicative.ofAdd 1) - LinearMap.id) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro (x : ℤ) hx
    rw [intSignRep_ρ_ofAdd_one_sub_id_apply] at hx
    linarith
  rw [h]
  exact ModuleCat.isZero_of_subsingleton _

section Cohomology

variable (N : Type) [AddCommGroup N] [Module k N]

/-- *The cohomology of the circle with local coefficients is the group cohomology of $`\mathbb{Z}`*:
with coefficients in {lean}`circleLocalSystem A` and values in a {lean}`k`-module {lean}`N`, it is
the group cohomology of $`\mathbb{Z}` with coefficients in $`\operatorname{Hom}_k(A, N)`. This is
the inverse of the map induced by the homotopy equivalence with the classifying space of
$`\mathbb{Z}`, followed by {name}`TauCeti.classifyingSpaceTwistedCohomologyIsoGroupCohomology`. -/
def circleTwistedCohomologyIsoGroupCohomology (n : ℕ) :
    (circleLocalSystem A).twistedCohomology k (ModuleCat.of k N) n ≅
      groupCohomology ((Rep.ihom A).obj (Rep.trivial k (Multiplicative ℤ) N)) n :=
  have := circleHomotopyEquivClassifyingSpace.isIso_twistedCohomologyMap k (ModuleCat.of k N)
    (classifyingSpaceLocalSystem k A) n
  (asIso (twistedCohomologyMap k (ModuleCat.of k N)
    (TopCat.ofHom circleHomotopyEquivClassifyingSpace.toFun) (classifyingSpaceLocalSystem k A)
      n)).symm ≪≫ classifyingSpaceTwistedCohomologyIsoGroupCohomology k A N n

/-- *The zeroth cohomology of the circle with local coefficients* in a representation {lean}`A` of
$`\mathbb{Z}` and values in {lean}`N` is the module of the {lean}`k`-linear maps
$`\varphi : A \to N` with $`\varphi \circ T = \varphi`, the kernel of
$`\varphi \mapsto \varphi \circ (T - 𝟙)`, for the monodromy $`T = \rho_A(\operatorname{ofAdd}(1))`.
-/
def circleTwistedCohomologyIso₀ :
    (circleLocalSystem A).twistedCohomology k (ModuleCat.of k N) 0 ≅
      ModuleCat.of k (LinearMap.ker
        (LinearMap.lcomp k N (A.ρ (Multiplicative.ofAdd 1) - LinearMap.id))) :=
  circleTwistedCohomologyIsoGroupCohomology A N 0 ≪≫
    TauCeti.groupCohomology.H0IsoOfForallMemZpowers _
      (fun x ↦ by rw [Subgroup.zpowers_inv]; exact Int.mem_zpowers_ofAdd_one x) ≪≫
    (LinearEquiv.ofEq _ _
      (congrArg LinearMap.ker (Rep.ihom_obj_trivial_ρ_inv_sub_id A N _))).toModuleIso

/-- *The first cohomology of the circle with local coefficients* in a representation {lean}`A` of
$`\mathbb{Z}` and values in {lean}`N` is $`\operatorname{Hom}_k(A, N)` modulo the maps
$`\varphi \circ (T - 𝟙)`, for the monodromy $`T = \rho_A(\operatorname{ofAdd}(1))`. -/
def circleTwistedCohomologyIso₁ :
    (circleLocalSystem A).twistedCohomology k (ModuleCat.of k N) 1 ≅
      ModuleCat.of k ((A →ₗ[k] N) ⧸ LinearMap.range
        (LinearMap.lcomp k N (A.ρ (Multiplicative.ofAdd 1) - LinearMap.id))) :=
  circleTwistedCohomologyIsoGroupCohomology A N 1 ≪≫
    Rep.InfiniteCyclicGroup.groupCohomologyIso₁ _
      (fun x ↦ by rw [Subgroup.zpowers_inv]; exact Int.mem_zpowers_ofAdd_one x)
      (isOfFinOrder_inv_iff.not.2 Int.not_isOfFinOrder_ofAdd_one) ≪≫
    (Submodule.quotEquivOfEq _ _
      (congrArg LinearMap.range (Rep.ihom_obj_trivial_ρ_inv_sub_id A N _))).toModuleIso

/-- *The cohomology of the circle with local coefficients vanishes in degrees at least $`2`.* -/
theorem isZero_circleTwistedCohomology_add_two (n : ℕ) :
    Limits.IsZero ((circleLocalSystem A).twistedCohomology k (ModuleCat.of k N) (n + 2)) :=
  (Rep.InfiniteCyclicGroup.isZero_groupCohomology_add_two _ Int.mem_zpowers_ofAdd_one
    Int.not_isOfFinOrder_ofAdd_one n).of_iso (circleTwistedCohomologyIsoGroupCohomology A N (n + 2))

end Cohomology

/-- *The circle with integral coefficients of monodromy $`-1` has $`H^0 = 0`* for the cochains with
values in $`\mathbb{Z}`: a map $`\varphi : \mathbb{Z} \to \mathbb{Z}` with
$`\varphi \circ (-1) = \varphi` vanishes. -/
theorem isZero_circleTwistedCohomology_zero_intSignRep :
    Limits.IsZero ((circleLocalSystem intSignRep).twistedCohomology ℤ (ModuleCat.of ℤ ℤ) 0) := by
  refine Limits.IsZero.of_iso ?_ (circleTwistedCohomologyIso₀ intSignRep ℤ)
  have h : LinearMap.ker
      (LinearMap.lcomp ℤ ℤ (intSignRep.ρ (Multiplicative.ofAdd 1) - LinearMap.id)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro φ hφ
    rw [lcomp_intSignRep_ρ_ofAdd_one_sub_id_apply] at hφ
    exact (smul_eq_zero.1 hφ).resolve_left (by norm_num)
  rw [h]
  exact ModuleCat.isZero_of_subsingleton _

/-- *The circle with integral coefficients of monodromy $`-1` has $`H^1 = \mathbb{Z} / 2`* for the
cochains with values in $`\mathbb{Z}`:
$`\operatorname{Hom}(\mathbb{Z}, \mathbb{Z}) \cong \mathbb{Z}`, and precomposition with
$`T - 𝟙 = -2` is multiplication by $`-2`. -/
def circleTwistedCohomologyIntSignRepIso₁ZMod :
    (circleLocalSystem intSignRep).twistedCohomology ℤ (ModuleCat.of ℤ ℤ) 1 ≅
      ModuleCat.of ℤ (ZMod 2) :=
  circleTwistedCohomologyIso₁ intSignRep ℤ ≪≫
    (Submodule.Quotient.equiv _ _ (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ)
        (map_range_lcomp_intSignRep_ρ_ofAdd_one_sub_id.trans (by rw [Nat.cast_ofNat])) ≪≫ₗ
      (Int.quotientSpanNatEquivZMod 2).toAddEquiv.toIntLinearEquiv).toModuleIso

end TauCeti
