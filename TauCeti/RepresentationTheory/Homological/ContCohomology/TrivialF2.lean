/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.RepresentationTheory.Continuous.Restriction
public import TauCeti.RepresentationTheory.Continuous.TopRep.EqToHom
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Restriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The trivial F₂ coefficient representation

This file defines a trivial object of $`\operatorname{TopRep}(\mathbb{Z}, G)` whose carrier is a
universe lift of {lean}`ZMod 2`. It is stable under restriction and is smooth discrete, as needed
for continuous cohomology with trivial $`\mathbb{F}_2` coefficients.

The homomorphism and isomorphism maps follow the
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp")}`TauCeti.cohomFpMap`
and
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp")}`TauCeti.cohomFpLinearEquiv`
construction in
{module -checked}`TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp`, with
$`\mathbb{Z}` as the scalar ring used by the all-degree cup product.

For $`G` of type {forward_lean}`Type u`, Mathlib's continuous-cohomology resolution requires the
coefficient module to live in {forward_lean}`Type u`. The carrier of {forward}`TauCeti.trivialF2`
applied to $`G` is therefore {forward_lean}`ULift.{u} (ZMod 2)`, not {lean}`ZMod 2`. The action is
trivial, and restriction along a monoid homomorphism gives the corresponding trivial coefficient
object for its source. Coefficient transport needs no group topology; continuity is required for the
induced cohomology maps.

## Main definitions

* {forward}`TauCeti.trivialF2`: trivial $`\mathbb{F}_2` coefficients over an arbitrary
  universe.
* {forward}`TauCeti.DiscreteRep.trivialF2`: the same coefficient object in the equivalent category
  of discrete continuous representations.
* {forward}`TauCeti.cohomF2`: continuous cohomology with trivial $`\mathbb{F}_2` coefficients, with
  its canonical {lean}`ZMod 2`-module structure {forward}`TauCeti.cohomF2.instModule`.
* {forward}`TauCeti.trivialF2ResMap`: restriction on continuous cohomology with trivial
  $`\mathbb{F}_2` coefficients.
* {forward}`TauCeti.trivialF2CoeffHom`: the identification of the trivial $`\mathbb{F}_2`
  coefficients of two monoids, with {forward}`TauCeti.trivialF2CoeffHom_smul` its equivariance along
  a monoid homomorphism, and {forward}`TauCeti.trivialF2_map_smul` the equivariance of every carrier
  map along every map of monoids in independent universes.
* {forward}`TauCeti.trivialF2Map`: pullback along any continuous group homomorphism with trivial
  $`\mathbb{F}_2` coefficients, and {forward}`TauCeti.trivialF2Iso` for a topological group
  isomorphism.
* {forward}`TauCeti.trivialF2QuotientEquivFixedPoints`: trivial $`\mathbb{F}_2` coefficients on a
  quotient $`G / N`, identified with the $`N`-fixed points of the ambient trivial $`\mathbb{F}_2`
  coefficients.

## Main results

* {forward}`TauCeti.trivialF2_V`: the carrier is {lean}`ULift (ZMod 2)`.
* {forward}`TauCeti.trivialF2Equiv`: the additive equivalence that crosses the universe lift, with
  {forward}`TauCeti.trivialF2Equiv_cast` its invariance under casts between the carriers of two
  groups.
* {forward}`TauCeti.trivialF2_ρ_apply_apply`: every monoid element acts trivially.
* {forward}`TauCeti.trivialF2_two_nsmul_eq_zero`, {forward}`TauCeti.cohomF2.two_nsmul_eq_zero`: the
  coefficients, and hence every cohomology class, are killed by $`2`.
* {forward}`TauCeti.trivialF2_add_self`: every coefficient is its own additive inverse.
* The carrier has its lifted {name}`CommRing` structure, and the trivial action preserves it;
  {forward}`TauCeti.trivialF2Equiv_mul` and {forward}`TauCeti.trivialF2Equiv_one` identify its
  multiplication and unit.
* {forward}`TauCeti.trivialF2RingEquiv`: {forward}`TauCeti.trivialF2Equiv` as a ring equivalence.
* {forward}`TauCeti.trivialF2Pairing`: multiplication in $`\mathbb{F}_2` as a biadditive pairing on
  the lifted carrier, with {forward}`TauCeti.trivialF2Pairing_eq_mul` identifying it with the ring
  multiplication and {forward}`TauCeti.trivialF2Pairing_smul_smul` its equivariance.
* {forward}`TauCeti.ofDiscreteModule_trivialF2`: the coefficient dictionary recovers
  {forward_lean (ns := TauCeti.DiscreteRep)}`trivialF2`, with
  {forward}`TauCeti.eqToHom_ofDiscreteModule_trivialF2_apply` and
  {forward}`TauCeti.eqToHom_ofDiscreteModule_trivialF2_symm_apply` its carrier-level reading.
* {forward}`TauCeti.res_trivialF2_hom`: restriction preserves the coefficient object on the nose.
* {forward}`TauCeti.smoothResFunctor_trivialF2`: smooth restriction along a continuous monoid
  homomorphism preserves trivial $`\mathbb{F}_2` coefficients, with
  {forward}`TauCeti.eqToHom_smoothResFunctor_trivialF2_apply` its value rule.
* {forward}`TauCeti.trivialF2Map_subgroupSubtype`: the general pullback recovers subgroup
  restriction.
* {forward}`TauCeti.trivialF2Map_id`, {forward}`TauCeti.trivialF2Map_comp`: the functoriality laws.
* {forward}`TauCeti.trivialF2Map_eq_of_conj`: over a locally compact target, pullbacks along two
  homomorphisms that differ by an inner automorphism agree.
* {forward}`TauCeti.trivialF2ResMap_injective_of_index_eq_one`: restriction to a subgroup of index
  one is injective.
* {forward}`TauCeti.eqToHom_comp_trivialF2Map`: read in discrete models of the coefficients, the
  pullback is the compatible-pair map of any coefficient map that is the identity of
  $`\mathbb{F}_2`.
* {forward}`TauCeti.isSmoothDiscrete_trivialF2`: the coefficient object is smooth discrete.
* {forward}`TauCeti.continuousSMul_trivialF2`: the action on the carrier is continuous.
* {forward}`TauCeti.trivialF2QuotientEquivFixedPoints_smul`: that identification is equivariant for
  the $`G / N`-actions, with
  {forward}`TauCeti.trivialF2Equiv_apply_trivialF2QuotientEquivFixedPoints` its value rule.
-/

public section

namespace TauCeti

universe u v

section Monoid

variable (G : Type u) [Monoid G]

/-- Trivial $`\mathbb{F}_2` coefficients as an object of {lean}`TopRep ℤ G` in the universe of
{lean}`G`.

The lift is forced by the universe of Mathlib's continuous-cohomology resolution. -/
noncomputable def trivialF2 : TopRep ℤ G :=
  TopRep.of (ContRepresentation.trivial ℤ G (ULift.{u} (ZMod 2)))

/-- The carrier of {lean}`trivialF2 G` is the universe lift of {lean}`ZMod 2`. -/
@[simp] theorem trivialF2_V : (trivialF2 G).V = ULift.{u} (ZMod 2) := (rfl)

/-- The additive equivalence from the lifted carrier of {lean}`trivialF2 G` to {lean}`ZMod 2`. -/
noncomputable def trivialF2Equiv : (trivialF2 G).V ≃+ ZMod 2 :=
  -- The carrier is `ULift.{u} (ZMod 2)` by `trivialF2_V`; that equality is definitional but is an
  -- equality of types, so it cannot be rewritten into the statement of the equivalence, and
  -- `AddEquiv.ulift` is elaborated against the unfolded carrier instead.
  AddEquiv.ulift

/-- {name}`trivialF2Equiv` sends a lifted element to its underlying value. -/
@[simp]
theorem trivialF2Equiv_apply (x : ULift.{u} (ZMod 2)) :
    trivialF2Equiv G (cast (trivialF2_V G).symm x) = x.down :=
  -- `(rfl)`, not `rfl`: the body of `trivialF2Equiv` is hidden, and this lemma is its public
  -- application rule.
  (rfl)

/-- The inverse of {name}`trivialF2Equiv` lifts a value. -/
@[simp]
theorem trivialF2Equiv_symm_apply (x : ZMod 2) :
    (trivialF2Equiv G).symm x = cast (trivialF2_V G).symm (ULift.up x) :=
  -- As above, the parenthesized proof keeps the hidden definition out of downstream reduction.
  (rfl)

/-- The carriers of the trivial $`\mathbb{F}_2` objects of two monoids are the same lifted
{lean}`ZMod 2`, and a cast between them does not change the underlying value. This is how an element
transported along an equality of coefficient objects, such as {name}`CategoryTheory.eqToHom` in
{name}`TopRep`, is read back. -/
theorem trivialF2Equiv_cast {H : Type u} [Monoid H] (h : (trivialF2 G).V = (trivialF2 H).V)
    (x : (trivialF2 G).V) :
    trivialF2Equiv H (cast h x) = trivialF2Equiv G x := by
  obtain ⟨y, rfl⟩ : ∃ y, cast (trivialF2_V G).symm y = x :=
    ⟨cast (trivialF2_V G) x, cast_cast _ _ x⟩
  rw [cast_cast, trivialF2Equiv_apply]
  exact (trivialF2Equiv_apply G y).symm

/-- The lifted carrier of {lean}`trivialF2 G` has the discrete topology. -/
instance : DiscreteTopology (trivialF2 G).V :=
  inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod 2)))

/-- The trivial coefficient carrier has the ring structure of the lifted field $`\mathbb{F}_2`. -/
noncomputable instance : CommRing (trivialF2 G).V := by
  let R : CommRing (trivialF2 G).V := inferInstanceAs (CommRing (ULift.{u} (ZMod 2)))
  -- Keep the coefficient object's existing additive operations visible to instance search.
  exact { R with toAddCommGroup := (trivialF2 G).hV1 }

/-- The coefficient identification preserves multiplication. -/
@[simp]
theorem trivialF2Equiv_mul (x y : (trivialF2 G).V) :
    trivialF2Equiv G (x * y) = trivialF2Equiv G x * trivialF2Equiv G y := (rfl)

/-- The coefficient identification preserves the multiplicative unit. -/
@[simp]
theorem trivialF2Equiv_one : trivialF2Equiv G 1 = 1 := (rfl)

/-- The ring equivalence from the lifted carrier of {lean}`trivialF2 G` to {lean}`ZMod 2`, whose
underlying additive equivalence is {name}`trivialF2Equiv`. -/
noncomputable def trivialF2RingEquiv : (trivialF2 G).V ≃+* ZMod 2 :=
  { trivialF2Equiv G with map_mul' := trivialF2Equiv_mul G }

/-- The ring equivalence {name}`trivialF2RingEquiv` is the function {name}`trivialF2Equiv`. -/
@[simp]
theorem coe_trivialF2RingEquiv : ⇑(trivialF2RingEquiv G) = trivialF2Equiv G := (rfl)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- Applying the discrete coefficient dictionary to the carrier of {name}`trivialF2` recovers the
coefficient object itself.

Comparisons between explicit cocycle groups and continuous cohomology are stated for the coefficient
object $`\operatorname{ofDiscreteModule}(\mathbb{Z}, G, M)` attached to a discrete module $`M`.
Taking $`M` taken to be {lean}`(trivialF2 G).V`, this equality identifies that object with
{lean}`trivialF2 G`, so such a comparison carries a class computed from explicit cochains into
continuous cohomology with trivial $`\mathbb{F}_2` coefficients. -/
@[simp]
theorem ofDiscreteModule_trivialF2 :
    ofDiscreteModule ℤ G (trivialF2 G).V = trivialF2 G :=
  ofDiscreteModule_eq_self (trivialF2 G)

/-- *The transported identity of {name}`TauCeti.ofDiscreteModule_trivialF2` acts as the identity on
carriers*: {lean}`CategoryTheory.eqToHom (TauCeti.ofDiscreteModule_trivialF2 G)` is the morphism
{lean}`CategoryTheory.eqToIso (TauCeti.ofDiscreteModule_trivialF2 G)` read by
{name}`CategoryTheory.eqToIso.hom`, so it is the identity on the carrier of {lean}`trivialF2 G`. -/
@[simp]
theorem eqToHom_ofDiscreteModule_trivialF2_apply (x : (trivialF2 G).V) :
    (CategoryTheory.eqToHom (ofDiscreteModule_trivialF2 G)) x = x := by
  rw [CategoryTheory.eqToHom]
  rfl

/-- *The transported inverse of {name}`TauCeti.ofDiscreteModule_trivialF2` acts as the identity on
carriers*: {lean}`CategoryTheory.eqToHom (TauCeti.ofDiscreteModule_trivialF2 G).symm` is the inverse
morphism {lean}`CategoryTheory.eqToIso (TauCeti.ofDiscreteModule_trivialF2 G)` read by
{name}`CategoryTheory.eqToIso.inv`, so it too is the identity on the carrier of
{lean}`trivialF2 G`. -/
-- Not `@[simp]`: `TopRep.eqToHom_hom_apply` rewrites the left-hand side to a cast first.
theorem eqToHom_ofDiscreteModule_trivialF2_symm_apply (x : (trivialF2 G).V) :
    (CategoryTheory.eqToHom (ofDiscreteModule_trivialF2 G).symm) x = x := by
  rw [CategoryTheory.eqToHom]
  rfl

/-- Every monoid element acts trivially on {lean}`trivialF2 G`.

This is the public action rule of the object, in the same role as
{name}`TauCeti.ofDiscreteModule_ρ_apply_apply`: the body of {name}`trivialF2` is not exposed, so a
consumer cannot reach {name}`ContRepresentation.trivial_apply` through it. -/
@[simp]
theorem trivialF2_ρ_apply_apply (g : G) (x : (trivialF2 G).V) :
    (trivialF2 G).ρ g x = x :=
  ContRepresentation.trivial_apply g x

/-- The trivial coefficient action preserves the ring operations of $`\mathbb{F}_2`. -/
noncomputable instance : MulSemiringAction G (trivialF2 G).V where
  __ := TopRep.distribMulAction (trivialF2 G)
  smul_mul g x y := by simp
  smul_one g := by simp

/-- Multiplication in $`\mathbb{F}_2` on the lifted carrier of {lean}`trivialF2 G`, as a biadditive
pairing. It is the coefficient pairing of the $`\mathbb{F}_2`-valued cup products and of the
identities of the Evens norm. -/
noncomputable def trivialF2Pairing : (trivialF2 G).V →+ (trivialF2 G).V →+ (trivialF2 G).V :=
  AddMonoidHom.mul

/-- The pairing is the ring multiplication of the carrier. -/
theorem trivialF2Pairing_eq_mul (x y : (trivialF2 G).V) : trivialF2Pairing G x y = x * y :=
  (rfl)

/-- The pairing multiplies the underlying values in {lean}`ZMod 2`. -/
@[simp]
theorem trivialF2Pairing_apply (x y : (trivialF2 G).V) :
    trivialF2Pairing G x y =
      (trivialF2Equiv G).symm (trivialF2Equiv G x * trivialF2Equiv G y) :=
  (rfl)

/-- The pairing is {lean}`G`-equivariant, the action being trivial. -/
theorem trivialF2Pairing_smul_smul (g : G) (x y : (trivialF2 G).V) :
    trivialF2Pairing G (g • x) (g • y) = g • trivialF2Pairing G x y := by
  simp

/-- Every element of the trivial $`\mathbb{F}_2` coefficient object is killed by $`2`. -/
theorem trivialF2_two_nsmul_eq_zero (x : (trivialF2 G).V) : 2 • x = 0 :=
  (trivialF2Equiv G).injective (by rw [map_nsmul, map_zero, two_nsmul, CharTwo.add_self_eq_zero])

/-- Every element of the trivial $`\mathbb{F}_2` coefficient object is its own additive inverse. -/
theorem trivialF2_add_self (x : (trivialF2 G).V) : x + x = 0 := by
  simpa only [two_nsmul] using trivialF2_two_nsmul_eq_zero G x

variable [TopologicalSpace G]

/-- The trivial $`\mathbb{F}_2` coefficient object is smooth discrete. -/
theorem isSmoothDiscrete_trivialF2 : IsSmoothDiscrete ℤ (trivialF2 G) :=
  isSmoothDiscrete_trivial ℤ (ULift.{u} (ZMod 2))

/-- The trivial action on the carrier of {lean}`trivialF2 G` is continuous, for any topology on
{lean}`G`. -/
instance continuousSMul_trivialF2 : ContinuousSMul G (trivialF2 G).V where
  continuous_smul := by
    simpa only [TopRep.distribMulAction_smul, trivialF2_ρ_apply_apply] using
      (continuous_snd : Continuous fun p : G × (trivialF2 G).V ↦ p.2)

end Monoid

section Transport

variable {G H : Type u} [Group G] [Monoid H]

/-- Restriction along a monoid homomorphism preserves trivial $`\mathbb{F}_2` coefficients. -/
@[simp]
theorem res_trivialF2_hom (φ : H →* G) :
    TopRep.res φ (trivialF2 G) = trivialF2 H :=
  congrArg TopRep.of (ContRepresentation.restrict_trivial ℤ G (ULift.{u} (ZMod 2)) φ)

end Transport

section Group

variable (G : Type u) [Group G]

open CategoryTheory _root_.ContinuousCohomology

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The canonical trivial $`\mathbb{F}_2` coefficient object, read in the equivalent category of
discrete continuous representations. -/
noncomputable abbrev DiscreteRep.trivialF2 : DiscreteRep.{0, u, u} ℤ G :=
  (ofSmoothDiscrete ℤ G).obj ⟨TauCeti.trivialF2 G, isSmoothDiscrete_trivialF2 G⟩

/-- Smooth restriction along a continuous monoid homomorphism preserves the canonical trivial
$`\mathbb{F}_2` coefficient object. -/
-- Not a simp lemma: `smoothResFunctor_obj` rewrites the left-hand side first.
theorem smoothResFunctor_trivialF2 {H : Type u} [Monoid H] [TopologicalSpace H]
    (φ : H →* G) (hφ : Continuous φ) :
    (smoothResFunctor ℤ φ hφ).obj ⟨trivialF2 G, isSmoothDiscrete_trivialF2 G⟩ =
      ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩ := (rfl)

/-- The smooth restriction identification preserves the underlying $`\mathbb{F}_2` value. -/
theorem eqToHom_smoothResFunctor_trivialF2_apply {H : Type u} [Monoid H] [TopologicalSpace H]
    (φ : H →* G) (hφ : Continuous φ) (x : (trivialF2 G).V) :
    trivialF2Equiv H ((CategoryTheory.eqToHom
      (smoothResFunctor_trivialF2 G φ hφ)).hom.hom x) = trivialF2Equiv G x := (rfl)

/-- Restriction on continuous cohomology with trivial $`\mathbb{F}_2` coefficients. This is the
generic restriction map followed by the on-the-nose identification {name}`res_trivialF2_hom`. -/
noncomputable def trivialF2ResMap (S : Subgroup G) (n : ℕ) :
    continuousCohomology n (trivialF2 G) ⟶ continuousCohomology n (trivialF2 S) :=
  ContinuousCohomology.res S (trivialF2 G) n ≫
    eqToHom (congrArg (continuousCohomology n) (res_trivialF2_hom S.subtype))

/-- The defining equation of restriction with trivial $`\mathbb{F}_2` coefficients. -/
theorem trivialF2ResMap_def (S : Subgroup G) (n : ℕ) :
    trivialF2ResMap G S n = ContinuousCohomology.res S (trivialF2 G) n ≫
      eqToHom (congrArg (continuousCohomology n) (res_trivialF2_hom S.subtype)) :=
  (rfl)

/-- Continuous cohomology with trivial $`\mathbb{F}_2` coefficients, indexed by its degree. It is
the $`\mathbb{Z}`-coefficient counterpart of
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp")}`TauCeti.cohomFp`.
-/
noncomputable abbrev cohomF2 (n : ℕ) : Type u :=
  continuousCohomology n (trivialF2 G)

/-- Every class of continuous cohomology with trivial $`\mathbb{F}_2` coefficients is killed by
$`2`. -/
theorem cohomF2.two_nsmul_eq_zero (n : ℕ) (x : cohomF2 G n) : 2 • x = 0 :=
  ContinuousCohomology.nsmul_continuousCohomology_eq_zero (trivialF2_two_nsmul_eq_zero G) n x

/-- The canonical {lean}`ZMod 2`-module structure on continuous cohomology with trivial
$`\mathbb{F}_2` coefficients, which is killed by $`2` ({name}`TauCeti.cohomF2.two_nsmul_eq_zero`).
-/
noncomputable instance cohomF2.instModule (n : ℕ) : Module (ZMod 2) (cohomF2 G n) :=
  AddCommGroup.zmodModule (cohomF2.two_nsmul_eq_zero G n)

end Group

section CoeffHom

variable {G : Type u} {H : Type v} [Monoid G] [Monoid H]

attribute [local instance] TopRep.distribMulAction

/-- The identification of the trivial $`\mathbb{F}_2` coefficients of {lean}`G` with those of
{lean}`H`. -/
noncomputable def trivialF2CoeffHom : (trivialF2 G).V →+ (trivialF2 H).V :=
  ((trivialF2Equiv G).trans (trivialF2Equiv H).symm).toAddMonoidHom

/-- The coefficient identification is the additive map underlying the composite of the
identifications of both coefficient objects with {lean}`ZMod 2`. -/
theorem trivialF2CoeffHom_def :
    (trivialF2CoeffHom : (trivialF2 G).V →+ (trivialF2 H).V) =
      ((trivialF2Equiv G).trans (trivialF2Equiv H).symm).toAddMonoidHom :=
  (rfl)

/-- The coefficient identification sends an element to the one with the same underlying value. -/
@[simp]
theorem trivialF2CoeffHom_apply (m : (trivialF2 G).V) :
    trivialF2CoeffHom m = (trivialF2Equiv H).symm (trivialF2Equiv G m) :=
  (rfl)

/-- The identification {name}`trivialF2CoeffHom` is equivariant along every monoid homomorphism. -/
theorem trivialF2CoeffHom_smul (φ : H →* G) (h : H) (m : (trivialF2 G).V) :
    trivialF2CoeffHom (φ h • m) = h • (trivialF2CoeffHom m : (trivialF2 H).V) := by
  simp only [TopRep.distribMulAction_smul, trivialF2_ρ_apply_apply]

/-- Every map between the carriers of two trivial $`\mathbb{F}_2` objects is equivariant along every
map of the monoids, both actions being trivial. The monoids may lie in independent universes. -/
theorem trivialF2_map_smul {G : Type u} [Monoid G] {H : Type v} [Monoid H] (φ : H → G)
    (f : (trivialF2 G).V → (trivialF2 H).V) (h : H) (m : (trivialF2 G).V) :
    f (φ h • m) = h • f m := by
  simp only [TopRep.distribMulAction_smul, trivialF2_ρ_apply_apply]

end CoeffHom

section Hom

open CategoryTheory

variable {G H J : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]

/-- Contravariant continuous cohomology with trivial $`\mathbb{F}_2` coefficients along a continuous
group homomorphism. -/
noncomputable def trivialF2Map (φ : H →ₜ* G) (n : ℕ) :
    continuousCohomology n (trivialF2 G) ⟶ continuousCohomology n (trivialF2 H) :=
  _root_.ContinuousCohomology.resMap φ (eqToHom (res_trivialF2_hom φ.toMonoidHom)) n

/-- The trivial-coefficient map is Mathlib's compatible-pair map with the canonical coefficient
identification. -/
theorem trivialF2Map_def (φ : H →ₜ* G) (n : ℕ) :
    trivialF2Map φ n =
      _root_.ContinuousCohomology.resMap φ (eqToHom (res_trivialF2_hom φ.toMonoidHom)) n :=
  (rfl)

/-- Pullback along a subgroup inclusion is the named restriction map. -/
@[simp]
theorem trivialF2Map_subgroupSubtype (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (S : Subgroup G) (n : ℕ) :
    trivialF2Map (ContinuousMonoidHom.subgroupSubtype S) n =
      trivialF2ResMap G S n := by
  have hcoeff := res_trivialF2_hom S.subtype
  have hmap : eqToHom
      (res_trivialF2_hom (ContinuousMonoidHom.subgroupSubtype S).toMonoidHom) =
      𝟙 (trivialF2 S) := eqToHom_refl _ _
  have hres : eqToHom (congrArg (continuousCohomology n) (res_trivialF2_hom S.subtype)) =
      𝟙 (continuousCohomology n (trivialF2 S)) := eqToHom_refl _ _
  have hcomparison :
      _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype S)
        (𝟙 (trivialF2 S)) n =
      _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype S)
        (𝟙 (TopRep.res (S.subtype : S →* G) (trivialF2 G))) n := by
    have hmaps : HEq (𝟙 (trivialF2 S))
        (𝟙 (TopRep.res (S.subtype : S →* G) (trivialF2 G))) := by
      cases hcoeff
      rfl
    exact TauCeti.ContinuousCohomology.map_congr rfl hmaps n
  calc
    trivialF2Map (ContinuousMonoidHom.subgroupSubtype S) n =
        _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype S)
          (𝟙 (trivialF2 S)) n := by
      rw [trivialF2Map_def, hmap]
    _ = _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype S)
          (𝟙 (TopRep.res (S.subtype : S →* G) (trivialF2 G))) n ≫
          𝟙 (continuousCohomology n (trivialF2 S)) :=
      hcomparison.trans (Category.comp_id _).symm
    _ = trivialF2ResMap G S n := by
      rw [trivialF2ResMap_def, TauCeti.ContinuousCohomology.res_def, hres]

/-- The map induced by the identity group homomorphism is the identity. -/
@[simp]
theorem trivialF2Map_id (n : ℕ) :
    trivialF2Map (ContinuousMonoidHom.id G) n = 𝟙 _ := by
  have h : eqToHom (res_trivialF2_hom (ContinuousMonoidHom.id G).toMonoidHom) =
      𝟙 (trivialF2 G) := eqToHom_refl _ _
  simpa only [trivialF2Map, h] using
    (_root_.ContinuousCohomology.resMap_id (trivialF2 G) n)

/-- Trivial-coefficient maps compose contravariantly. -/
@[simp]
theorem trivialF2Map_comp (φ : H →ₜ* G) (ψ : J →ₜ* H) (n : ℕ) :
    trivialF2Map (φ.comp ψ) n = trivialF2Map φ n ≫ trivialF2Map ψ n := by
  have hφ : eqToHom (res_trivialF2_hom φ.toMonoidHom) = 𝟙 (trivialF2 H) := eqToHom_refl _ _
  have hψ : eqToHom (res_trivialF2_hom ψ.toMonoidHom) = 𝟙 (trivialF2 J) := eqToHom_refl _ _
  have hcomp : eqToHom (res_trivialF2_hom (φ.comp ψ).toMonoidHom) =
      𝟙 (trivialF2 J) := eqToHom_refl _ _
  unfold trivialF2Map
  rw [← _root_.ContinuousCohomology.resMap_comp]
  exact TauCeti.ContinuousCohomology.map_congr rfl
    (heq_of_eq (by simpa only [hφ, hψ, hcomp, Functor.map_id,
      Category.id_comp] :
        (TopRep.resFunctor (ψ : J →* H)).map (eqToHom (res_trivialF2_hom φ.toMonoidHom)) ≫
          eqToHom (res_trivialF2_hom ψ.toMonoidHom) =
            eqToHom (res_trivialF2_hom (φ.comp ψ).toMonoidHom)).symm) n

/-- *Pullback is invariant under inner automorphisms of the target*: if two continuous homomorphisms
{lean}`φ` and {lean}`ψ` of type {lean}`H →ₜ* G` differ by conjugation by $`g : G`, they induce the
same map on continuous cohomology with trivial $`\mathbb{F}_2` coefficients, in every degree: inner
automorphisms act trivially on $`H^n(G, \mathbb{F}_2)`
({name}`TauCeti.ContinuousCohomology.map_eq_id_of_inner`). -/
theorem trivialF2Map_eq_of_conj [LocallyCompactSpace G] (φ ψ : H →ₜ* G) (g : G)
    (h : ∀ x, ψ x = g * φ x * g⁻¹) (n : ℕ) : trivialF2Map ψ n = trivialF2Map φ n := by
  let c : G →ₜ* G := ContinuousMonoidHom.ofClass (ContinuousAut.conj g)
  have hψ : ψ = c.comp φ := ContinuousMonoidHom.ext fun x => by simp [c, h]
  have hc : trivialF2Map c n = 𝟙 _ := by
    rw [trivialF2Map_def]
    exact ContinuousCohomology.map_eq_id_of_inner g⁻¹ c (fun x => by simp [c]) _
      (fun v => by rw [TopRep.eqToHom_hom_apply, trivialF2_ρ_apply_apply, cast_eq]) n
  rw [hψ, trivialF2Map_comp, hc, Category.id_comp]

/-- *Restriction to a subgroup of index one is injective*, with trivial $`\mathbb{F}_2`
coefficients. -/
theorem trivialF2ResMap_injective_of_index_eq_one {S : Subgroup G} (hS : S.index = 1) (n : ℕ) :
    Function.Injective (trivialF2ResMap G S n) := by
  intro a b h
  rw [trivialF2ResMap_def, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact ContinuousCohomology.res_injective_of_index_eq_one hS _ n
    ((ConcreteCategory.bijective_of_isIso
      (eqToHom (congrArg (continuousCohomology n) (res_trivialF2_hom S.subtype)))).1 h)

/-- A topological group isomorphism induces an equivalence on continuous cohomology with trivial
$`\mathbb{F}_2` coefficients. The cohomology map runs along the inverse group isomorphism. -/
noncomputable def trivialF2Iso (e : G ≃ₜ* H) (n : ℕ) :
    continuousCohomology n (trivialF2 G) ≅ continuousCohomology n (trivialF2 H) := by
  let f : H →ₜ* G := ContinuousMonoidHom.ofClass e.symm
  let g : G →ₜ* H := ContinuousMonoidHom.ofClass e
  have hfg : f.comp g = ContinuousMonoidHom.id G := by
    ext x
    exact e.symm_apply_apply x
  have hgf : g.comp f = ContinuousMonoidHom.id H := by
    ext x
    exact e.apply_symm_apply x
  exact
    { hom := trivialF2Map f n
      inv := trivialF2Map g n
      hom_inv_id := by rw [← trivialF2Map_comp, hfg, trivialF2Map_id]
      inv_hom_id := by rw [← trivialF2Map_comp, hgf, trivialF2Map_id] }

/-- The forward cohomology transport is pullback along the inverse group isomorphism. -/
@[simp]
theorem trivialF2Iso_hom (e : G ≃ₜ* H) (n : ℕ) :
    (trivialF2Iso e n).hom =
      trivialF2Map (ContinuousMonoidHom.ofClass e.symm) n :=
  (rfl)

/-- The inverse cohomology transport is pullback along the group isomorphism. -/
@[simp]
theorem trivialF2Iso_inv (e : G ≃ₜ* H) (n : ℕ) :
    (trivialF2Iso e n).inv =
      trivialF2Map (ContinuousMonoidHom.ofClass e) n :=
  (rfl)

variable {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M]
  {N : Type u} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction H N]

/-- *{name}`trivialF2Map` in a discrete model of the coefficients.* Suppose the discrete
{lean}`G`-module {lean}`M` and the discrete {lean}`H`-module {lean}`N` are models of the trivial
$`\mathbb{F}_2` objects, {lean}`hM` and {lean}`hN`, and {lean}`f : M →+ N` is compatible with
{lean}`φ : H →ₜ* G` and is the identity of $`\mathbb{F}_2` read in the two models. Then pullback
{lean}`trivialF2Map φ n`, read in the models, is the compatible-pair map of {lean}`φ` and {lean}`f`.
This is what lets pullback on trivial $`\mathbb{F}_2` coefficients be computed on explicit cocycles
valued in {lean}`M`. -/
theorem eqToHom_comp_trivialF2Map (φ : H →ₜ* G)
    (hM : ofDiscreteModule ℤ G M = trivialF2 G) (hN : ofDiscreteModule ℤ H N = trivialF2 H)
    (f : M →+ N) (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (hfM : ∀ m : M,
      trivialF2Equiv H ((eqToHom hN).hom (f m)) = trivialF2Equiv G ((eqToHom hM).hom m))
    (n : ℕ) :
    eqToHom (congrArg (continuousCohomology n) hM) ≫ trivialF2Map φ n =
      _root_.ContinuousCohomology.resMap φ
          (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap hf) n ≫
        eqToHom (congrArg (continuousCohomology n) hN) := by
  -- Generalize both trivial objects, so that their identifications with the discrete models can
  -- be substituted away; the claim is then that the coefficient morphism is the compatible pair.
  have key : ∀ (T : TopRep ℤ G) (hT : ofDiscreteModule ℤ G M = T) (S : TopRep ℤ H)
      (hS : ofDiscreteModule ℤ H N = S) (g : TopRep.res (φ : H →* G) T ⟶ S),
      (∀ m : M, g.hom ((eqToHom hT).hom m) = (eqToHom hS).hom (f m)) →
      eqToHom (congrArg (continuousCohomology n) hT) ≫ _root_.ContinuousCohomology.resMap φ g n =
        _root_.ContinuousCohomology.resMap φ
            (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap hf) n ≫
          eqToHom (congrArg (continuousCohomology n) hS) := by
    rintro T rfl S rfl g hg
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
      ofDiscreteModulePair_eq_of_hom_apply (φ : H →* G) f.toIntLinearMap hf g (fun m => hg m)]
  rw [trivialF2Map_def]
  refine key _ hM _ hN _ fun m => (trivialF2Equiv H).injective ?_
  rw [hfM, TopRep.eqToHom_hom_apply]
  exact trivialF2Equiv_cast G _ _

end Hom

section Quotient

variable {G : Type u} [Group G] (N : Subgroup G) [N.Normal]

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- Trivial $`\mathbb{F}_2` coefficients on $`G / N` are additively equivalent to the
{lean}`N`-fixed points of the ambient trivial coefficients. -/
noncomputable def trivialF2QuotientEquivFixedPoints :
    (trivialF2 (G ⧸ N)).V ≃+ FixedPoints.addSubgroup N (trivialF2 G).V where
  toFun x := ⟨(trivialF2Equiv G).symm (trivialF2Equiv (G ⧸ N) x), by
    rw [FixedPoints.mem_addSubgroup]
    intro n
    simp only [Subgroup.smul_def, TopRep.distribMulAction_smul, trivialF2_ρ_apply_apply]⟩
  invFun x := (trivialF2Equiv (G ⧸ N)).symm (trivialF2Equiv G x.val)
  left_inv x := by simp
  right_inv x := by ext; simp
  map_add' x y := by
    apply Subtype.ext
    apply (trivialF2Equiv G).injective
    simp

/-- The coefficient equivalence does not change the underlying {lean}`ZMod 2` value. -/
@[simp]
theorem trivialF2Equiv_apply_trivialF2QuotientEquivFixedPoints
    (x : (trivialF2 (G ⧸ N)).V) :
    trivialF2Equiv G (trivialF2QuotientEquivFixedPoints N x : (trivialF2 G).V) =
      trivialF2Equiv (G ⧸ N) x := by
  simp [trivialF2QuotientEquivFixedPoints]

/-- The coefficient equivalence is equivariant for the quotient actions. -/
theorem trivialF2QuotientEquivFixedPoints_smul (q : G ⧸ N)
    (x : (trivialF2 (G ⧸ N)).V) :
    trivialF2QuotientEquivFixedPoints N (q • x) =
      q • trivialF2QuotientEquivFixedPoints N x := by
  apply Subtype.ext
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply (trivialF2Equiv G).injective
    rw [coe_quotient_smul_fixedPoints_addSubgroup,
      coe_smul_fixedPoints_addSubgroup]
    simp

end Quotient

end TauCeti
