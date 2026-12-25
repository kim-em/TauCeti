/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.FieldTheory.GaloisCohomology.DiscreteGalRep
public import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
public import TauCeti.FieldTheory.GaloisCohomology.Inflation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Brauer group as continuous cohomology, and its finite layers

For a field $`F` with absolute Galois group $`G_F` = {name}`Field.absoluteGaloisGroup` $`F`, this
file defines the coefficient object {forward (full := TauCeti.ClassFieldTheory.unitsRep)}`unitsRep`
$`F` of the units $`(F^s)^x` of a separable closure, written additively, and the *Brauer group*

$`\operatorname{Br} F = H^2(G_F, (F^s)^x)`

on Mathlib's continuous cohomology {name}`continuousCohomology`, the carrier on which the local
invariant is to be defined. The group $`G_F` acts on $`(F^s)^x` through the restriction isomorphism
{name}`TauCeti.absoluteGaloisGroupRestrictEquiv`, a continuous multiplicative isomorphism
$`G_F \simeq_{t*} \operatorname{Gal}(F^s/F)`, exactly as for the roots of unity
{name (scope := "TauCeti.NumberTheory.ClassFieldTheory.MuNRep")}`TauCeti.ClassFieldTheory.muNRep`,
and {forward (full := TauCeti.ClassFieldTheory.unitsRepH2Equiv)}`unitsRepH2Equiv` identifies
$`\operatorname{Br} F` with the explicit $`H^2(\operatorname{Gal}(F^s/F), (F^s)^x)` of
{name}`TauCeti.UnitsCoeff` $`F`, the group whose $`n`-torsion is described by
{name (scope := "TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion")}`TauCeti.h2KummerToUnits_range`.

The Brauer group is the union of its finite layers. For an open normal subgroup $`U` of
$`\operatorname{Gal}(F^s/F)`, {forward (full := TauCeti.ClassFieldTheory.brLevelInfl)}`brLevelInfl`
$`U` is inflation $`H^2(\operatorname{Gal}(F^s/F) / U, ((F^s)^x)^U) \to \operatorname{Br} F`. Every
Brauer class is inflated from some level
({forward (full := TauCeti.ClassFieldTheory.exists_brLevelInfl_eq)}`exists_brLevelInfl_eq`), and, by
Hilbert 90 for $`U`, each inflation is injective
({forward (full := TauCeti.ClassFieldTheory.brLevelInfl_injective)}`brLevelInfl_injective`). For a
finite normal extension $`L/K` embedded in $`K^s` by $`\sigma`, the level of
$`\operatorname{Gal}(K^s/\sigma(L))` is identified with Mathlib's group cohomology
$`H^2(\operatorname{Gal}(L/K), L^x)` of the relative Brauer group
({forward (full := TauCeti.ClassFieldTheory.relBrLevelEquiv)}`relBrLevelEquiv`), which gives the
injection
$`\operatorname{relBrInfl}(K, L, \sigma) : H^2(\operatorname{Gal}(L/K), L^x) \to \operatorname{Br} K`;
every Brauer class comes from a finite Galois subextension of $`K^s`
({forward (full := TauCeti.ClassFieldTheory.exists_relBrInfl_eq)}`exists_relBrInfl_eq`), and these
inflations are compatible with towers $`K \subseteq L \subseteq M`
({forward (full := TauCeti.ClassFieldTheory.relBrInfl_map)}`relBrInfl_map`). A class inflated from a
finite normal $`E/K` is inflated from another one $`L/K` exactly when its restriction to $`L`
vanishes, the restriction being computed in any finite normal $`M/K` in $`K^s` containing both
({forward (full := TauCeti.ClassFieldTheory.relBrInfl_mem_range_relBrInfl_iff)}`relBrInfl_mem_range_relBrInfl_iff`).
This finite-layer description is what an invariant defined on the finite layers, such as the
unramified invariant
{name (scope := "TauCeti.NumberTheory.ClassFieldTheory.Brauer.Unramified")}`TauCeti.ClassFieldTheory.unramifiedInv`
on $`H^2(\operatorname{Gal}(L/K), L^x)`, has to be carried along to reach $`\operatorname{Br} K`.

$`\operatorname{Br} F` is the cohomological Brauer group. Its comparison with the Brauer group
{name (scope := "Mathlib.Algebra.BrauerGroup.Defs")}`BrauerGroup` $`F` of central simple algebras is
not made here.

## Implementation notes

{forward (full := TauCeti.ClassFieldTheory.relBrLevelEquiv)}`relBrLevelEquiv` compares with
Mathlib's {name}`groupCohomology`, whose comparison with the explicit model,
{name}`TauCeti.ContCohomology.explicitH2IsoGroupCohomology`, asks for the group and the module in
{lean}`Type`; the fields $`K` and $`L` of the relative statements therefore live in {lean}`Type`, as
do those of
{name (scope := "TauCeti.NumberTheory.ClassFieldTheory.Brauer.Unramified")}`TauCeti.ClassFieldTheory.unramifiedInv`.
The level $`\operatorname{galoisOpenNormalSubgroup}(K, L, \sigma)` has underlying subgroup the
fixing subgroup of $`\sigma(L)` by definition, which is what lets
{forward (full := TauCeti.ClassFieldTheory.relBrLevelEquiv)}`relBrLevelEquiv` pass between the two
descriptions of the same quotient and invariants.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.unitsRep` $`F`: the units $`(F^s)^x` as a coefficient object
  for $`G_F`.
* {forward}`TauCeti.ClassFieldTheory.Br` $`F`: the Brauer group $`H^2(G_F, (F^s)^x)`.
* {forward}`TauCeti.ClassFieldTheory.unitsRepH2Equiv`: an additive isomorphism
  $`H^2(\operatorname{Gal}(F^s/F), (F^s)^x) \simeq_{+} \operatorname{Br} F`.
* {forward}`TauCeti.ClassFieldTheory.subsingleton_Br_of_isSepClosed`: the Brauer group of a
  separably closed field is trivial.
* {forward}`TauCeti.ClassFieldTheory.brLevelInfl`: inflation from the level of an open normal
  subgroup.
* {forward}`TauCeti.ClassFieldTheory.relBrLevelEquiv`: $`H^2(\operatorname{Gal}(L/K), L^x)` as the
  level of the subgroup fixing $`\sigma(L)`.
* {forward}`TauCeti.ClassFieldTheory.relBrInfl`: inflation
  $`H^2(\operatorname{Gal}(L/K), L^x) \to \operatorname{Br} K`.
* {forward}`TauCeti.ClassFieldTheory.relBrCocycle`: the cocycle on $`G_K` obtained from a relative
  Brauer cocycle, with {forward (full := TauCeti.ClassFieldTheory.relBrInfl_H2π)}`relBrInfl_H2π`
  identifying its class with {forward (full := TauCeti.ClassFieldTheory.relBrInfl)}`relBrInfl`;
  conversely, a cocycle on $`G_K` read off $`\operatorname{Gal}(L/K)` with values in $`\sigma(L^x)`
  is one of them
  ({forward (full := TauCeti.ClassFieldTheory.exists_relBrCocycle_eq)}`exists_relBrCocycle_eq`).

## Main results

* {forward}`TauCeti.ClassFieldTheory.brLevelInfl_injective`,
  {forward}`TauCeti.ClassFieldTheory.relBrInfl_injective`: inflation into the Brauer group is
  injective.
* {forward}`TauCeti.ClassFieldTheory.exists_brLevelInfl_eq`,
  {forward}`TauCeti.ClassFieldTheory.exists_relBrInfl_eq`: every Brauer class is inflated from a
  finite layer.
* {forward}`TauCeti.ClassFieldTheory.brLevelInfl_explicitFiniteQuotientTransition2`: inflations from
  different levels are compatible.
* {forward}`TauCeti.ClassFieldTheory.relBrInfl_map`: inflation from
  $`H^2(\operatorname{Gal}(L/K), L^x)` into $`\operatorname{Br} K` factors through inflation to
  $`H^2(\operatorname{Gal}(M/K), M^x)` for every finite normal $`M \supseteq L`.
* {forward}`TauCeti.ClassFieldTheory.relBrInfl_mem_range_relBrInfl_iff`: a Brauer class split by
  $`E` is split by $`L` exactly when its restriction to $`L` vanishes.

## References

* J.-P. Serre, _Local Fields_, Chapter X, §4 and §5.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (6.3.4).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

universe u

variable (F : Type u) [Field F]

/-! ### The coefficient object $`(F^s)^x` and the Brauer group -/

/-- *The units $`(F^s)^x` of a separable closure, written additively, as a coefficient object.* An
automorphism of the algebraic closure acts through its restriction to the separable closure,
{name}`TauCeti.absoluteGaloisGroupRestrictEquiv`; {lean}`galRepOfModuleEquiv ℤ F (UnitsCoeff F)`
identifies the underlying module with {lean}`TauCeti.UnitsCoeff F`. -/
@[expose] def unitsRep : TopRep ℤ (Field.absoluteGaloisGroup F) :=
  galRepOfModule ℤ F (UnitsCoeff F)

/-- $`(F^s)^x` carries the discrete topology. -/
instance : DiscreteTopology (unitsRep F).V :=
  inferInstanceAs (DiscreteTopology (galRepOfModule ℤ F (UnitsCoeff F)).V)

/-- {name}`Fact` instance for {lean}`IsSmoothDiscrete ℤ (unitsRep F)`. -/
instance : Fact (IsSmoothDiscrete ℤ (unitsRep F)) :=
  inferInstanceAs (Fact (IsSmoothDiscrete ℤ (galRepOfModule ℤ F (UnitsCoeff F))))

attribute [local instance] TopRep.distribMulAction in
/-- The action of $`G_F` on $`(F^s)^x` is continuous, $`(F^s)^x` being smooth discrete. -/
instance : ContinuousSMul (Field.absoluteGaloisGroup F) (unitsRep F).V :=
  inferInstanceAs (ContinuousSMul (Field.absoluteGaloisGroup F)
    (galRepOfModule ℤ F (UnitsCoeff F)).V)

/-- *The Brauer group* $`\operatorname{Br} F = H^2(G_F, (F^s)^x)`, on Mathlib's continuous
cohomology. -/
abbrev Br : Type _ :=
  continuousCohomology 2 (unitsRep F)

/-- *$`H^2` of $`(F^s)^x` over $`\operatorname{Gal}(F^s/F)` is the Brauer group*: the degree-two
comparison {lean}`galRepOfModuleH2Equiv ℤ F (UnitsCoeff F)` between explicit
$`H^2(\operatorname{Gal}(F^s/F), (F^s)^x)` and {lean}`Br F`. -/
def unitsRepH2Equiv : H2 (AbsoluteGaloisGroup F) (UnitsCoeff F) ≃+ Br F :=
  galRepOfModuleH2Equiv ℤ F (UnitsCoeff F)

/-- A separably closed field has trivial cohomological Brauer group. -/
instance subsingleton_Br_of_isSepClosed [IsSepClosed F] : Subsingleton (Br F) :=
  (unitsRepH2Equiv F).symm.injective.subsingleton

/-! ### Inflation from the finite levels -/

variable {F}

/-- *Inflation from a finite level into the Brauer group*: for an open normal subgroup {lean}`U` of
$`\operatorname{Gal}(F^s/F)`, inflation
$`H^2(\operatorname{Gal}(F^s/F) / U, ((F^s)^x)^U) \to H^2(\operatorname{Gal}(F^s/F), (F^s)^x)`
followed by {name}`unitsRepH2Equiv`. It is injective ({forward}`brLevelInfl_injective`) and every
Brauer class lies in the image of some level ({forward}`exists_brLevelInfl_eq`). -/
def brLevelInfl (U : OpenNormalSubgroup (AbsoluteGaloisGroup F)) :
    H2 (AbsoluteGaloisGroup F ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup (UnitsCoeff F))
      →+ Br F :=
  (unitsRepH2Equiv F).toAddMonoidHom.comp (explicitInfl2 _ _ U.toSubgroup)

/-- {lean}`brLevelInfl U` is explicit inflation followed by {name}`unitsRepH2Equiv`. -/
theorem brLevelInfl_apply (U : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (y : H2 (AbsoluteGaloisGroup F ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (UnitsCoeff F))) :
    brLevelInfl U y = unitsRepH2Equiv F (explicitInfl2 _ (UnitsCoeff F) U.toSubgroup y) :=
  (rfl)

/-- *Inflation from a finite level into the Brauer group is injective*, by Hilbert 90 for the
open subgroup {lean}`U` ({name}`TauCeti.explicitInfl2_unitsCoeff_injective`). -/
theorem brLevelInfl_injective (U : OpenNormalSubgroup (AbsoluteGaloisGroup F)) :
    Function.Injective (brLevelInfl U) :=
  (unitsRepH2Equiv F).injective.comp
    (explicitInfl2_unitsCoeff_injective F U.toSubgroup U.isClosed)

/-- *Every Brauer class is inflated from a finite level*, by strict descent of continuous
$`2`-cocycles to a finite quotient ({name}`TauCeti.ContCohomology.exists_explicitInfl2_eq`). -/
theorem exists_brLevelInfl_eq (x : Br F) :
    ∃ (U : OpenNormalSubgroup (AbsoluteGaloisGroup F))
      (y : H2 (AbsoluteGaloisGroup F ⧸ U.toSubgroup)
        (FixedPoints.addSubgroup U.toSubgroup (UnitsCoeff F))),
      brLevelInfl U y = x := by
  obtain ⟨U, y, hy⟩ := exists_explicitInfl2_eq ((unitsRepH2Equiv F).symm x)
  exact ⟨U, y, by rw [brLevelInfl_apply, hy, AddEquiv.apply_symm_apply]⟩

/-- *Inflations from different levels are compatible*: for open normal subgroups $`V \le U`,
inflating from the {lean}`U`-level through the {lean}`V`-level is inflating from the {lean}`U`-level
directly. -/
theorem brLevelInfl_explicitFiniteQuotientTransition2
    {U V : OpenNormalSubgroup (AbsoluteGaloisGroup F)} (hVU : V ≤ U)
    (y : H2 (AbsoluteGaloisGroup F ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (UnitsCoeff F))) :
    brLevelInfl V (explicitFiniteQuotientTransition2 _ (UnitsCoeff F) U V hVU y) =
      brLevelInfl U y := by
  rw [brLevelInfl_apply, brLevelInfl_apply, explicitInfl2_explicitFiniteQuotientTransition2]

/-! ### The relative Brauer group of a finite normal extension -/

section Relative

variable (K : Type) [Field K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  [Normal K L] (σ : L →ₐ[K] SeparableClosure K)

/-- *The relative Brauer group $`H^2(\operatorname{Gal}(L/K), L^x)` is the level of
$`\operatorname{Gal}(K^s/\sigma(L))`*: Mathlib's group cohomology of $`L^x` is carried by
{name}`quotientFixingSubgroupFieldRangeEquiv` and {name}`TauCeti.embeddedUnitsEquivInvariants` to
that of $`((K^s)^x)^U` over $`\operatorname{Gal}(K^s/K) / U`, for
$`U = \operatorname{galoisOpenNormalSubgroup}(K, L, \sigma)`, which is the explicit $`H^2` of this
discrete finite level by {name}`TauCeti.ContCohomology.explicitH2IsoGroupCohomology`. -/
def relBrLevelEquiv :
    groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2 ≃+
      H2 (AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K L σ).toSubgroup)
        (FixedPoints.addSubgroup (galoisOpenNormalSubgroup K L σ).toSubgroup (UnitsCoeff K)) :=
  (groupCohomology.mapIso (quotientFixingSubgroupFieldRangeEquiv K L σ).symm
    (embeddedUnitsEquivInvariants K L σ).toIntLinearEquiv (fun τ => by
      obtain ⟨g, rfl⟩ := σ.restrictNormalHom_surjective τ
      refine LinearMap.ext fun b => Subtype.ext ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        (MulEquiv.symm_apply_eq _).2 (quotientFixingSubgroupFieldRangeEquiv_mk K L σ g).symm]
      -- Both sides are the action on the image of `b` in `(Kˢ)ˣ`, the representations acting by
      -- `Rep.ofMulDistribMulAction_ρ_apply_apply` and `Rep.ofDistribMulAction_ρ_apply_apply`, and
      -- `G_K ⧸ U` acting on `((Kˢ)ˣ)^U` through representatives, all of which hold by `rfl`.
      exact embeddedUnitsEquivInvariants_restrictNormalHom_smul K L σ g b)
    2).toLinearEquiv.toAddEquiv.trans
    -- The quotient is named through the level, whose discrete topology and action on the
    -- invariants are the instances of `H2`; for the fixing subgroup itself they are not found.
    (explicitH2IsoGroupCohomology
      (AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K L σ).toSubgroup) _).symm

/-- *Inflation from the relative Brauer group*
$`H^2(\operatorname{Gal}(L/K), L^x) \to \operatorname{Br} K` of a finite normal extension $`L/K`
embedded in $`K^s` by {lean}`σ`: the identification {name}`relBrLevelEquiv` of
$`H^2(\operatorname{Gal}(L/K), L^x)` with the level of $`\operatorname{Gal}(K^s/\sigma(L))`,
followed by {name}`brLevelInfl`. -/
def relBrInfl : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2 →+ Br K :=
  (brLevelInfl (galoisOpenNormalSubgroup K L σ)).comp (relBrLevelEquiv K L σ).toAddMonoidHom

/-- {lean}`relBrInfl K L σ` is {name}`brLevelInfl` after the identification {name}`relBrLevelEquiv`.
-/
theorem relBrInfl_apply (x : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2) :
    relBrInfl K L σ x = brLevelInfl (galoisOpenNormalSubgroup K L σ) (relBrLevelEquiv K L σ x) :=
  (rfl)

/-- *$`H^2(\operatorname{Gal}(L/K), L^x)` injects into the Brauer group of {lean}`K`.* -/
theorem relBrInfl_injective : Function.Injective (relBrInfl K L σ) :=
  (brLevelInfl_injective _).comp (relBrLevelEquiv K L σ).injective

/-- {lean}`relBrInfl K L σ` takes the class corresponding to a level class {lean}`y` to its
inflation. -/
private theorem relBrInfl_relBrLevelEquiv_symm
    (y : H2 (AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K L σ).toSubgroup)
      (FixedPoints.addSubgroup (galoisOpenNormalSubgroup K L σ).toSubgroup (UnitsCoeff K))) :
    relBrInfl K L σ ((relBrLevelEquiv K L σ).symm y) =
      brLevelInfl (galoisOpenNormalSubgroup K L σ) y := by
  rw [relBrInfl_apply, AddEquiv.apply_symm_apply]

variable {K} in
/-- *Every Brauer class splits over a finite Galois subextension of $`K^s`*: it is inflated from
$`H^2(\operatorname{Gal}(E/K), E^x)` for some intermediate field $`E` of $`K^s/K`, finite and normal
over {lean}`K`. -/
theorem exists_relBrInfl_eq (x : Br K) :
    ∃ (E : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K E) (_ : Normal K E)
      (y : groupCohomology (Rep.ofMulDistribMulAction Gal(E/K) Eˣ) 2),
      relBrInfl K E E.val y = x := by
  obtain ⟨U, y, rfl⟩ := exists_brLevelInfl_eq x
  obtain ⟨E, _, _, rfl⟩ := exists_galoisOpenNormalSubgroup_eq U
  exact ⟨E, inferInstance, inferInstance, _, relBrInfl_relBrLevelEquiv_symm K E E.val y⟩

/-- The inflation to $`\operatorname{Gal}(K^s/K) / \operatorname{Gal}(K^s/\sigma(L))` of a
$`2`-cocycle {lean}`c` of $`\operatorname{Gal}(L/K)` with values in $`L^x`: its value at the classes
of $`g` and $`h` is the image under {lean}`σ` of
{lean}`fun g h : AbsoluteGaloisGroup K => c (σ.restrictNormalHom g, σ.restrictNormalHom h)`
({forward}`TauCeti.ClassFieldTheory.relBrLevelCocycle_apply`). -/
private def relBrLevelCocycle
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) :
    Z2 (AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K L σ).toSubgroup)
      (FixedPoints.addSubgroup (galoisOpenNormalSubgroup K L σ).toSubgroup (UnitsCoeff K)) :=
  (Z2AddEquivCocycles₂ _ _).symm (groupCohomology.mapCocycles₂
    (quotientFixingSubgroupFieldRangeEquiv K L σ).symm.symm.toMonoidHom
    (Rep.ofHom ⟨(embeddedUnitsEquivInvariants K L σ).toIntLinearEquiv.toLinearMap, fun τ => by
      induction τ using QuotientGroup.induction_on with
      | _ g =>
      refine LinearMap.ext fun b => Subtype.ext ?_
      -- As in `relBrLevelEquiv`, both sides are the action on the image of `b` in `(Kˢ)ˣ`.
      exact (congrArg (fun τ => (embeddedUnitsEquivInvariants K L σ
        ((Rep.ofMulDistribMulAction Gal(L/K) Lˣ).ρ τ b) : UnitsCoeff K))
          (quotientFixingSubgroupFieldRangeEquiv_mk K L σ g)).trans
        (embeddedUnitsEquivInvariants_restrictNormalHom_smul K L σ g b)⟩) c)

/-- The values of {lean}`relBrLevelCocycle K L σ c`. -/
private theorem relBrLevelCocycle_apply
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ))
    (g h : AbsoluteGaloisGroup K) :
    ((relBrLevelCocycle K L σ c).val (g, h) : UnitsCoeff K) =
      embeddedUnitsEquivInvariants K L σ
        (Rep.toAdditive (c (σ.restrictNormalHom g, σ.restrictNormalHom h))) := by
  rw [relBrLevelCocycle]
  exact (congrArg Subtype.val (congrFun (Z2AddEquivCocycles₂_symm_coe _ _ _)
    ((g : AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K L σ).toSubgroup), (h : _)))).trans
    (congrArg (fun p => ((embeddedUnitsEquivInvariants K L σ (Rep.toAdditive (c p))) :
      UnitsCoeff K)) (Prod.ext (quotientFixingSubgroupFieldRangeEquiv_mk K L σ g)
        (quotientFixingSubgroupFieldRangeEquiv_mk K L σ h)))

/-- *The cocycle on $`G_K` attached to a relative Brauer cocycle.* If
$`c : Z^2(\operatorname{Gal}(L/K), L^x)`, then {lean}`relBrCocycle K L σ c` is the cocycle

$`(g, h) \mapsto \sigma (c (g|_L, h|_L))`

on the absolute Galois group, with multiplicative coefficients written additively. Its class is
the inflation {lean}`relBrInfl K L σ` of the class $`[c]` ({forward}`relBrInfl_H2π`). -/
def relBrCocycle
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) :
    Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K) :=
  cocyclesMap2
    (AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K L σ).toSubgroup)
    (FixedPoints.addSubgroup (galoisOpenNormalSubgroup K L σ).toSubgroup (UnitsCoeff K))
    (AbsoluteGaloisGroup K) (UnitsCoeff K)
    (Subgroup.quotientMkContinuousMonoidHom (galoisOpenNormalSubgroup K L σ).toSubgroup)
    (FixedPoints.addSubgroup (galoisOpenNormalSubgroup K L σ).toSubgroup
      (UnitsCoeff K)).subtype
    (continuous_fixedPoints_addSubgroup_subtype _ _ _)
    (galoisOpenNormalSubgroup K L σ).toSubgroup.fixedPoints_subtype_quotientMk_smul
    (relBrLevelCocycle K L σ c)

/-- The value of the relative Brauer cocycle is the embedded value of the original cocycle at
the restrictions of the two absolute Galois elements. -/
@[simp]
theorem relBrCocycle_apply
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ))
    (g h : AbsoluteGaloisGroup K) :
    ((relBrCocycle K L σ c).val (g, h) : UnitsCoeff K) =
      embeddedUnitsEquivInvariants K L σ
        (Rep.toAdditive (c (σ.restrictNormalHom g, σ.restrictNormalHom h))) := by
  rw [relBrCocycle, cocyclesMap2_apply]
  simpa only [Subgroup.quotientMkContinuousMonoidHom_apply, AddSubgroup.coe_subtype] using
    relBrLevelCocycle_apply K L σ c g h

/-- {lean}`relBrLevelEquiv K L σ` sends the class of a cocycle {lean}`c` to the class of any cocycle
on $`\operatorname{Gal}(K^s/K) / \operatorname{Gal}(K^s/\sigma(L))` whose value at the classes of
$`g` and $`h` is the image under {lean}`σ` of
{lean}`fun g h : AbsoluteGaloisGroup K => c (σ.restrictNormalHom g, σ.restrictNormalHom h)`, such as
{lean}`relBrLevelCocycle K L σ c`. -/
private theorem relBrLevelEquiv_H2π
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ))
    (z : Z2 (AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K L σ).toSubgroup)
      (FixedPoints.addSubgroup (galoisOpenNormalSubgroup K L σ).toSubgroup (UnitsCoeff K)))
    (hz : ∀ g h : AbsoluteGaloisGroup K, (z.val (g, h) : UnitsCoeff K) =
      embeddedUnitsEquivInvariants K L σ
        (Rep.toAdditive (c (σ.restrictNormalHom g, σ.restrictNormalHom h)))) :
    relBrLevelEquiv K L σ (groupCohomology.H2π _ c) = (z : H2 _ _) := by
  -- `relBrLevelEquiv` is the inverse of `explicitH2IsoGroupCohomology` after `mapIso`.
  refine (AddEquiv.symm_apply_eq _).2 ((groupCohomology.H2π_comp_map_apply _ _ c).trans
    (Eq.trans ?_ (explicitH2IsoGroupCohomology_mk _ _ z).symm))
  refine congrArg _ (Subtype.ext (funext fun q => ?_))
  obtain ⟨⟨g⟩, ⟨h⟩⟩ := q
  exact Subtype.ext ((congrArg (fun p => ((embeddedUnitsEquivInvariants K L σ
    (Rep.toAdditive (c p))) : UnitsCoeff K)) (Prod.ext
      (quotientFixingSubgroupFieldRangeEquiv_mk K L σ g)
      (quotientFixingSubgroupFieldRangeEquiv_mk K L σ h))).trans <| (hz g h).symm.trans <|
        congrArg Subtype.val (congrFun (Z2AddEquivCocycles₂_coe _ _ z).symm ((g : _), (h : _))))

/-- *Relative inflation on cocycle classes.* The image under {name}`relBrInfl` of the class of a
relative cocycle {lean}`c` is the Brauer class represented by {lean}`relBrCocycle K L σ c`. -/
@[simp]
theorem relBrInfl_H2π
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) :
    relBrInfl K L σ (groupCohomology.H2π _ c) =
      unitsRepH2Equiv K (relBrCocycle K L σ c : H2 _ _) := by
  rw [relBrInfl_apply,
    relBrLevelEquiv_H2π K L σ c _ (relBrLevelCocycle_apply K L σ c),
    brLevelInfl_apply, explicitInfl2_mk]
  rfl

/-- *A cocycle on $`G_K` read off $`\operatorname{Gal}(L/K)` is a relative Brauer cocycle.* If a
continuous $`2`-cocycle {lean}`z` on $`G_K` with values in $`(K^s)^x` takes at $`(g, h)` the value
$`\sigma (u (g|_L, h|_L))` for some function {lean}`u` on
$`\operatorname{Gal}(L/K) \times \operatorname{Gal}(L/K)` with values in $`L^x`, then {lean}`u` is a
$`2`-cocycle $`c` and $`z = \operatorname{relBrCocycle}(K, L, \sigma, c)`, so that the class of
{lean}`z` is {lean}`relBrInfl K L σ` of the class $`[c]` ({name}`relBrInfl_H2π`). -/
theorem exists_relBrCocycle_eq (z : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K))
    (u : Gal(L/K) × Gal(L/K) → Lˣ)
    (hz : ∀ g h : AbsoluteGaloisGroup K, (z.val (g, h) : UnitsCoeff K) =
      embeddedUnitsEquivInvariants K L σ
        (.ofMul (u (σ.restrictNormalHom g, σ.restrictNormalHom h)))) :
    ∃ c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ),
      (∀ p, (Rep.toAdditive (c p)).toMul = u p) ∧ relBrCocycle K L σ c = z := by
  -- The embedding `Lˣ → (Kˢ)ˣ` by `σ` is injective and equivariant along `σ.restrictNormalHom`,
  -- which is surjective, so the cocycle identity of `z` gives that of `u`.
  let Φ : Rep.ofMulDistribMulAction Gal(L/K) Lˣ →+ UnitsCoeff K :=
    ((AddSubgroup.subtype _).comp (embeddedUnitsEquivInvariants K L σ).toAddMonoidHom).comp
      Rep.toAdditive.toAddMonoidHom
  have hΦ : Function.Injective Φ :=
    Subtype.val_injective.comp ((embeddedUnitsEquivInvariants K L σ).injective.comp
      Rep.toAdditive.injective)
  let f : Gal(L/K) × Gal(L/K) → Rep.ofMulDistribMulAction Gal(L/K) Lˣ :=
    fun p ↦ Rep.toAdditive.symm (.ofMul (u p))
  have hf : f ∈ groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) := by
    rw [groupCohomology.mem_cocycles₂_iff]
    intro s t r
    obtain ⟨g, rfl⟩ := σ.restrictNormalHom_surjective s
    obtain ⟨h, rfl⟩ := σ.restrictNormalHom_surjective t
    obtain ⟨j, rfl⟩ := σ.restrictNormalHom_surjective r
    have hΦf (a b : AbsoluteGaloisGroup K) :
        Φ (f (σ.restrictNormalHom a, σ.restrictNormalHom b)) = z.val (a, b) :=
      (hz a b).symm
    have hΦρ (a : AbsoluteGaloisGroup K) (m : Rep.ofMulDistribMulAction Gal(L/K) Lˣ) :
        Φ ((Rep.ofMulDistribMulAction Gal(L/K) Lˣ).ρ (σ.restrictNormalHom a) m) = a • Φ m :=
      embeddedUnitsEquivInvariants_restrictNormalHom_smul K L σ a (Rep.toAdditive m)
    apply hΦ
    rw [← map_mul, ← map_mul, map_add, map_add, hΦρ, hΦf, hΦf, hΦf, hΦf]
    exact (mem_Z2_iff.1 z.property).2 g h j
  refine ⟨⟨f, hf⟩, fun _ ↦ rfl, Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_)⟩
  exact (relBrCocycle_apply K L σ _ g h).trans (hz g h).symm

section Tower

variable (M : Type) [Field M] [Algebra K M] [FiniteDimensional K M] [Normal K M] [Algebra L M]
  [IsScalarTower K L M] (τ : M →ₐ[K] SeparableClosure K)

/-- *Inflation into the Brauer group is compatible with towers.* For finite normal extensions
$`K \subseteq L \subseteq M` with {lean}`M` embedded in $`K^s` by {lean}`τ`, inflating a class of
$`H^2(\operatorname{Gal}(L/K), L^x)` to $`H^2(\operatorname{Gal}(M/K), M^x)` and then into
{lean}`Br K` is inflating it into {lean}`Br K` directly, {lean}`L` being embedded by the restriction
of {lean}`τ`. -/
@[simp]
theorem relBrInfl_map (x : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2) :
    relBrInfl K M τ
        (groupCohomology.map (AlgEquiv.restrictNormalHom L) (unitsInflationHom K L M) 2 x) =
      relBrInfl K L (τ.comp (IsScalarTower.toAlgHom K L M)) x := by
  set σ := τ.comp (IsScalarTower.toAlgHom K L M)
  -- The level of `M` lies in that of `L`, since `τ(M)` contains `σ(L)`.
  have hVU : galoisOpenNormalSubgroup K M τ ≤ galoisOpenNormalSubgroup K L σ :=
    IntermediateField.fixingSubgroup_le (by
      rintro _ ⟨y, rfl⟩
      exact ⟨algebraMap L M y, rfl⟩)
  -- Restricting to `M` and then to `L` is restricting along `σ`.
  have hres (g : AbsoluteGaloisGroup K) :
      AlgEquiv.restrictNormalHom L (τ.restrictNormalHom g) = σ.restrictNormalHom g :=
    (σ.restrictNormalHom_eq_iff.2 fun x => (τ.restrictNormalHom_commutes g _).symm.trans
      (congrArg τ (AlgEquiv.restrictNormal_commutes (τ.restrictNormalHom g) L x).symm)).symm
  rw [relBrInfl_apply, relBrInfl_apply, ← brLevelInfl_explicitFiniteQuotientTransition2 hVU]
  congr 1
  induction x using groupCohomology.H2_induction_on with
  | h c =>
  -- Both sides are the classes of explicit cocycles on `Gal(Kˢ/K) ⧸ Gal(Kˢ/τ(M))`; compare
  -- their values at the classes of `g` and `h`.
  rw [groupCohomology.H2π_comp_map_apply,
    relBrLevelEquiv_H2π K L σ c _ (relBrLevelCocycle_apply K L σ c),
    explicitFiniteQuotientTransition2_mk]
  refine relBrLevelEquiv_H2π K M τ _ _ fun g h => ?_
  refine (congrArg Subtype.val (cocyclesMap2_apply
    (AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K L σ).toSubgroup)
    (FixedPoints.addSubgroup (galoisOpenNormalSubgroup K L σ).toSubgroup (UnitsCoeff K))
    (AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K M τ).toSubgroup)
    (FixedPoints.addSubgroup (galoisOpenNormalSubgroup K M τ).toSubgroup (UnitsCoeff K))
    _ _ _ _ (relBrLevelCocycle K L σ c) g h)).trans ?_
  refine (coe_fixedPointsInclusion _ _).trans ?_
  refine (congrArg₂ (fun a b => ((relBrLevelCocycle K L σ c).val (a, b) : UnitsCoeff K))
    (continuousFiniteQuotientMap_mk _ hVU g) (continuousFiniteQuotientMap_mk _ hVU h)).trans ?_
  refine (relBrLevelCocycle_apply K L σ c g h).trans ?_
  rw [← hres g, ← hres h]
  have hinfl : Additive.toMul (Rep.toAdditive
      ((groupCohomology.mapCocycles₂ (AlgEquiv.restrictNormalHom L) (unitsInflationHom K L M) c)
        (τ.restrictNormalHom g, τ.restrictNormalHom h))) =
      Units.map (algebraMap L M : L →* M) (Additive.toMul (Rep.toAdditive
        (c (AlgEquiv.restrictNormalHom L (τ.restrictNormalHom g),
          AlgEquiv.restrictNormalHom L (τ.restrictNormalHom h))))) :=
    congrArg (fun x => Additive.toMul (Rep.toAdditive x)) (unitsInflationHom_apply K L M _)
  refine Additive.toMul.injective (Units.ext ?_)
  simp only [embeddedUnitsEquivInvariants_apply, toMul_coe_embeddedUnitsInvariants, hinfl,
    Units.coe_map]
  -- Both sides are `τ (algebraMap L M u)` for the same unit `u` of `L`, as `σ = τ ∘ algebraMap`.
  rfl

end Tower

end Relative

section Splitting

variable (K : Type) [Field K] (E L M : Type) [Field E] [Field L] [Field M] [Algebra K E]
  [Algebra K L] [Algebra K M] [Algebra E M] [Algebra L M] [IsScalarTower K E M]
  [IsScalarTower K L M] [FiniteDimensional K E] [FiniteDimensional K L] [FiniteDimensional K M]
  [Normal K E] [Normal K L] [Normal K M] (ρ : M →ₐ[K] SeparableClosure K)

/-- *A Brauer class is split by {lean}`L` exactly when its restriction to {lean}`L` vanishes.* Let
{lean}`E` and {lean}`L` be finite normal extensions of {lean}`K` inside a finite normal extension
{lean}`M` embedded in $`K^s` by {lean}`ρ`. A class of {lean}`Br K` inflated from
$`y \in H^2(\operatorname{Gal}(E/K), E^x)` is inflated from $`H^2(\operatorname{Gal}(L/K), L^x)`
exactly when the base change of {lean}`y` to $`H^2(\operatorname{Gal}(M/L), M^x)` vanishes. -/
theorem relBrInfl_mem_range_relBrInfl_iff
    (y : groupCohomology (Rep.ofMulDistribMulAction Gal(E/K) Eˣ) 2) :
    relBrInfl K E (ρ.comp (IsScalarTower.toAlgHom K E M)) y ∈
        (relBrInfl K L (ρ.comp (IsScalarTower.toAlgHom K L M))).range ↔
      groupCohomology.map ((AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K E L M) 2 y = 0 := by
  -- `M` is separable over `K`, being embedded in `Kˢ`.
  have : Algebra.IsSeparable K M := Algebra.IsSeparable.of_algHom K (SeparableClosure K) ρ
  have : IsGalois K M := {}
  rw [← map_unitsInflationHom_comp_map_unitsBaseChangeHom, CategoryTheory.comp_apply,
    ← mem_range_map_unitsInflationHom_two_iff, ← relBrInfl_map K E M ρ, AddMonoidHom.mem_range,
    LinearMap.mem_range]
  refine exists_congr fun z => ?_
  rw [← relBrInfl_map K L M ρ]
  exact (relBrInfl_injective K M ρ).eq_iff

end Splitting

end TauCeti.ClassFieldTheory
