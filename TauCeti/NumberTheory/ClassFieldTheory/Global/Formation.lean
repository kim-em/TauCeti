/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Units
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Coefficients
import scripts.DocRoles

set_option doc.verso true

/-!
# The idele formation and the idele-class formation of a number field

For a number field $`K` with separable closure $`K^s` and absolute Galois group $`G_K`, this file
assembles the two global formations on $`G_K`:

* {forward}`TauCeti.ClassFieldTheory.ideleFormation` $`K`, whose coefficient module is the ideles
  $`I_{K^s}` of $`K^s` ({name}`TauCeti.ClassFieldTheory.IdeleCoeff` $`K`);
* {forward}`TauCeti.ClassFieldTheory.globalFormation` $`K`, whose coefficient module is the idele
  classes $`C_{K^s} = I_{K^s} / (K^s)^x` ({name}`TauCeti.ClassFieldTheory.IdeleClassCoeff` $`K`).

Together with the formation {name}`TauCeti.ClassFieldTheory.unitsFormation` $`K` of the
multiplicative group $`(K^s)^x`, they are the three terms of the exact sequence
$`0 \to (K^s)^x \to I_{K^s} \to C_{K^s} \to 0` of discrete $`G_K`-modules given by
{forward_lean (ns := TauCeti.ClassFieldTheory)}`principalIdele` and
{forward_lean (ns := TauCeti.ClassFieldTheory)}`ideleClassMk`. The global class formation lives on
{forward}`TauCeti.ClassFieldTheory.globalFormation` $`K`, while the local invariants are summed on
the second cohomology of the layers of {forward}`TauCeti.ClassFieldTheory.ideleFormation` $`K`.

By Galois descent for ideles
({name (full := TauCeti.ClassFieldTheory.mem_range_ideleCoeffOfIntermediateField_iff)}`mem_range_ideleCoeffOfIntermediateField_iff`),
the level of {forward}`TauCeti.ClassFieldTheory.ideleFormation` $`K` at every open subgroup $`U` is
the idele group $`I_E` of its fixed field $`E`, a finite subextension of $`K^s/K` that need not be
Galois over $`K` ({forward (full := TauCeti.ClassFieldTheory.ideleLevelEquiv)}`ideleLevelEquiv`). An
element of $`G_K` restricting to an automorphism $`e` of $`E` acts on it by transport along $`e`
({forward (full := TauCeti.ClassFieldTheory.ideleLevelEquiv_units_map_adeleEquiv)}`ideleLevelEquiv_units_map_adeleEquiv`);
when $`E` is Galois over $`K`, this is the action of $`\operatorname{Gal}(E/K)`
({forward (full := TauCeti.ClassFieldTheory.ideleLevelEquiv_smul)}`ideleLevelEquiv_smul`). So for a
finite Galois extension $`L/K` inside $`K^s`, the coefficient module of the layer of $`L` is the
$`\operatorname{Gal}(L/K)`-module $`I_L`, and the second cohomology of that layer is
$`H^2(\operatorname{Gal}(L/K), I_L)`; for a layer $`V \triangleleft U` with fixed fields
$`E \supseteq F`, its top and ground levels are $`I_E` and $`I_F`.

Both coefficient modules are discrete with open stabilizers, so the continuous cohomology of $`G_K`
with coefficients in either of them is the colimit of the cohomology of the finite quotients
$`G_K / U` with coefficients in the $`U`-invariants, by the general
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.AllDegreeColimit")}`TauCeti.ContCohomology.continuousFiniteQuotientColimit`.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.ideleFormation` $`K`: the formation of the ideles of $`K^s`.
* {forward}`TauCeti.ClassFieldTheory.globalFormation` $`K`: the formation of the idele classes of
  $`K^s`.
* {forward}`TauCeti.ClassFieldTheory.ideleCoeffEquivIdeleFormation` $`K`,
  {forward}`TauCeti.ClassFieldTheory.ideleClassCoeffEquivGlobalFormation` $`K`: their coefficient
  modules as {name (full := TauCeti.ClassFieldTheory.IdeleCoeff)}`IdeleCoeff` $`K` and
  {name (full := TauCeti.ClassFieldTheory.IdeleClassCoeff)}`IdeleClassCoeff` $`K`.
* {forward}`TauCeti.ClassFieldTheory.ideleLevelEquiv` applied to $`hU`: the level of the idele
  formation at an open subgroup with fixed field $`E` is the idele group $`I_E`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.mem_level_ideleFormation_iff`: the level of the idele formation
  at an open subgroup with fixed field $`E` consists of the ideles of $`E`.
* {forward}`TauCeti.ClassFieldTheory.ideleLevelEquiv_units_map_adeleEquiv`,
  {forward}`TauCeti.ClassFieldTheory.ideleLevelEquiv_smul`:
  {forward (full := TauCeti.ClassFieldTheory.ideleLevelEquiv)}`ideleLevelEquiv` is Galois
  equivariant.

## Implementation notes

As for {forward_lean (ns := TauCeti.ClassFieldTheory)}`unitsFormation`, the bodies of the formations
are not exposed, and their coefficient modules are read through the equivariant dictionaries
{forward (full := TauCeti.ClassFieldTheory.ideleCoeffEquivIdeleFormation)}`ideleCoeffEquivIdeleFormation`
and
{forward (full := TauCeti.ClassFieldTheory.ideleClassCoeffEquivGlobalFormation)}`ideleClassCoeffEquivGlobalFormation`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K]

/-! ### The idele formation -/

/-- *The idele formation of a number field {lean}`K`*: the discrete module $`I_{K^s}` of ideles of
the separable closure, written additively as {lean}`IdeleCoeff K`, over the absolute Galois group
$`G_K`. -/
def ideleFormation : Formation (AbsoluteGaloisGroup K) :=
  ⟨ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (IdeleCoeff K),
    ofDiscreteModule_isSmoothDiscrete ℤ (AbsoluteGaloisGroup K) (IdeleCoeff K)⟩

/-- *The coefficient dictionary* between {lean}`IdeleCoeff K` and the coefficient module of
{lean}`ideleFormation K`. It is equivariant by {forward}`ideleCoeffEquivIdeleFormation_smul`. -/
def ideleCoeffEquivIdeleFormation : IdeleCoeff K ≃+ (ideleFormation K).toRep.V :=
  AddEquiv.refl _

/-- *The coefficient dictionary of the idele formation is equivariant*: $`G_K` acts on the
coefficient module of {lean}`ideleFormation K` as it acts on the ideles of $`K^s`. -/
@[simp]
theorem ideleCoeffEquivIdeleFormation_smul (g : AbsoluteGaloisGroup K) (x : IdeleCoeff K) :
    ideleCoeffEquivIdeleFormation K (g • x) =
      (ideleFormation K).toRep.ρ g (ideleCoeffEquivIdeleFormation K x) :=
  (rfl)

/-! ### The idele-class formation -/

/-- *The idele-class formation of a number field {lean}`K`*: the discrete module $`C_{K^s}` of idele
classes of the separable closure, written additively as {lean}`IdeleClassCoeff K`, over the absolute
Galois group $`G_K`. -/
def globalFormation : Formation (AbsoluteGaloisGroup K) :=
  ⟨ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (IdeleClassCoeff K),
    ofDiscreteModule_isSmoothDiscrete ℤ (AbsoluteGaloisGroup K) (IdeleClassCoeff K)⟩

/-- *The coefficient dictionary* between {lean}`IdeleClassCoeff K` and the coefficient module of
{lean}`globalFormation K`. It is equivariant by {forward}`ideleClassCoeffEquivGlobalFormation_smul`.
-/
def ideleClassCoeffEquivGlobalFormation : IdeleClassCoeff K ≃+ (globalFormation K).toRep.V :=
  AddEquiv.refl _

/-- *The coefficient dictionary of the idele-class formation is equivariant*: $`G_K` acts on the
coefficient module of {lean}`globalFormation K` as it acts on the idele classes of $`K^s`. -/
@[simp]
theorem ideleClassCoeffEquivGlobalFormation_smul (g : AbsoluteGaloisGroup K)
    (x : IdeleClassCoeff K) :
    ideleClassCoeffEquivGlobalFormation K (g • x) =
      (globalFormation K).toRep.ρ g (ideleClassCoeffEquivGlobalFormation K x) :=
  (rfl)

/-! ### The levels of the idele formation -/

section Level

open IntermediateField NumberField

variable {K} {E : IntermediateField K (SeparableClosure K)} [NumberField E]
  {U : OpenSubgroup (AbsoluteGaloisGroup K)} (hU : fixedField U.toSubgroup = E)

include hU in
/-- *The level of the idele formation at an open subgroup with fixed field {lean}`E`* consists of
the ideles of {lean}`E`. -/
theorem mem_level_ideleFormation_iff {x : IdeleCoeff K} :
    (dsimp% only (ideleCoeffEquivIdeleFormation K x ∈ (ideleFormation K).level U)) ↔
      x ∈ (ideleCoeffOfIntermediateField K E).range := by
  rw [Formation.mem_level, mem_range_ideleCoeffOfIntermediateField_iff,
    ← toSubgroup_eq_fixingSubgroup_of_fixedField_eq hU]
  refine forall₂_congr fun u _ ↦ ?_
  rw [← ideleCoeffEquivIdeleFormation_smul, (ideleCoeffEquivIdeleFormation K).injective.eq_iff]

/-- The additive map $`I_E \to (I_{K^s})^U` underlying {forward}`ideleLevelEquiv`. -/
private def ideleLevelHom : Additive (IdeleGroup (𝓞 E) E) →+ (ideleFormation K).level U :=
  AddMonoidHom.codRestrict ((ideleCoeffEquivIdeleFormation K).toAddMonoidHom.comp
      (ideleCoeffOfIntermediateField K E)) _
    fun a ↦ (mem_level_ideleFormation_iff hU).2 ⟨a, rfl⟩

private theorem bijective_ideleLevelHom : Function.Bijective (ideleLevelHom hU) := by
  refine ⟨fun a b hab ↦ ideleCoeffOfIntermediateField_injective
    ((ideleCoeffEquivIdeleFormation K).injective (congrArg Subtype.val hab)), fun z ↦ ?_⟩
  obtain ⟨z, hz⟩ := z
  obtain ⟨x, rfl⟩ := (ideleCoeffEquivIdeleFormation K).surjective z
  obtain ⟨a, rfl⟩ := (mem_level_ideleFormation_iff hU).1 hz
  exact ⟨a, rfl⟩

/-- *The level of the idele formation is the idele group of the fixed field*: if the fixed field of
the open subgroup {lean}`U` is the finite subextension {lean}`E`, then
{name}`ideleCoeffOfIntermediateField` identifies the ideles $`I_E` of {lean}`E` with the level
$`(I_{K^s})^U` of {lean}`ideleFormation K`. Applied to the open normal subgroup fixing a finite
Galois extension $`L/K`, it identifies the top level of the layer of $`L` with $`I_L`. -/
def ideleLevelEquiv : Additive (IdeleGroup (𝓞 E) E) ≃+ (ideleFormation K).level U :=
  AddEquiv.ofBijective (ideleLevelHom hU) (bijective_ideleLevelHom hU)

/-- {lean}`ideleLevelEquiv hU` sends an idele of {lean}`E` to the same idele of $`K^s`. -/
@[simp]
theorem ideleLevelEquiv_apply_coe (a : Additive (IdeleGroup (𝓞 E) E)) :
    (dsimp% only
      ((ideleLevelEquiv hU a : (ideleFormation K).level U) : (ideleFormation K).toRep.V)) =
      ideleCoeffEquivIdeleFormation K (ideleCoeffOfIntermediateField K E a) :=
  (rfl)

/-- *{name}`ideleLevelEquiv` is Galois equivariant*: if $`g \in G_K` restricts on {lean}`E` to the
automorphism {lean}`e` of {lean}`E`, then {lean}`g` acts on the level as {lean}`e` acts on the
ideles of {lean}`E`. -/
theorem ideleLevelEquiv_units_map_adeleEquiv (g : AbsoluteGaloisGroup K) (e : E ≃+* E)
    (he : ∀ x : E, ((e x : E) : SeparableClosure K) = g x) (a : IdeleGroup (𝓞 E) E) :
    (dsimp% only ((ideleLevelEquiv hU
        (.ofMul (Units.map (GlobalNumberFields.adeleEquiv E E e).toMonoidHom a)) :
          (ideleFormation K).level U) : (ideleFormation K).toRep.V)) =
      (ideleFormation K).toRep.ρ g (ideleLevelEquiv hU (.ofMul a)) := by
  rw [ideleLevelEquiv_apply_coe, ideleLevelEquiv_apply_coe,
    ← smul_ideleCoeffOfIntermediateField g e he, ideleCoeffEquivIdeleFormation_smul]

/-- *{name}`ideleLevelEquiv` is Galois equivariant*: if {lean}`E` is normal over {lean}`K`, then
$`g \in G_K` acts on the level as its restriction to $`\operatorname{Gal}(E/K)` acts on the ideles
of {lean}`E`. -/
theorem ideleLevelEquiv_smul [Normal K E] (g : AbsoluteGaloisGroup K) (a : IdeleGroup (𝓞 E) E) :
    (dsimp% only ((ideleLevelEquiv hU
        (.ofMul (Units.map (GlobalNumberFields.adeleGaloisAction K E (g.restrictNormal E)) a)) :
          (ideleFormation K).level U) : (ideleFormation K).toRep.V)) =
      (ideleFormation K).toRep.ρ g (ideleLevelEquiv hU (.ofMul a)) := by
  rw [ideleLevelEquiv_apply_coe, ideleLevelEquiv_apply_coe,
    ← smul_ideleCoeffOfIntermediateField_of_normal, ideleCoeffEquivIdeleFormation_smul]

end Level

end TauCeti.ClassFieldTheory
