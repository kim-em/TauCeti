/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LiftingObstruction
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import scripts.DocRoles

set_option doc.verso true

/-!
# The levels of the idele-class formation

Let $`K` be a number field with separable closure $`K^s` and absolute Galois group $`G_K`, and let
$`U` be an open subgroup of $`G_K` with fixed field $`E`, a finite subextension of $`K^s/K` that
need not be Galois over $`K`. This file identifies the level $`(C_{K^s})^U` of the idele-class
formation $`\operatorname{globalFormation}(K)` with the idele class group $`C_E = I_E / E^x` of $`E`
({forward (full := TauCeti.ClassFieldTheory.ideleClassLevelEquiv)}`ideleClassLevelEquiv`):

```
C_E  ≃  (C_{Kˢ})^U.
```

The map sends the class of an idele $`a` of $`E` to the class of $`a` regarded as an idele of
$`K^s`.

* It is *surjective* by Hilbert 90 for $`U`: an idele class fixed by $`U` is the class of an idele
  fixed by $`U` ({name}`Subgroup.exists_forall_smul_eq_and_ideleClassMk_eq`), which is an idele of
  $`E` by Galois descent for ideles
  ({name (full := TauCeti.ClassFieldTheory.mem_range_ideleCoeffOfIntermediateField_iff)}`mem_range_ideleCoeffOfIntermediateField_iff`).
* It is *injective* because a principal idele of $`K^s` that is an idele of $`E` comes from a unit
  of $`K^s` fixed by $`U`, that is, from a unit of $`E`
  ({name (full := TauCeti.ClassFieldTheory.mem_level_unitsFormation_iff)}`mem_level_unitsFormation_iff`).

The identification is Galois equivariant: an element of $`G_K` restricting to an automorphism $`e`
of $`E` acts on the level as $`e` acts on $`C_E`
({forward (full := TauCeti.ClassFieldTheory.ideleClassLevelEquiv_units_map_adeleEquiv)}`ideleClassLevelEquiv_units_map_adeleEquiv`),
which for $`E` Galois over $`K` is the action of $`\operatorname{Gal}(E/K)`
({forward (full := TauCeti.ClassFieldTheory.ideleClassLevelEquiv_smul)}`ideleClassLevelEquiv_smul`).
It is the map induced on idele classes by the identification
{name (full := TauCeti.ClassFieldTheory.ideleLevelEquiv)}`ideleLevelEquiv` of the corresponding
level of the idele formation with $`I_E`
({forward (full := TauCeti.ClassFieldTheory.ideleClassHom_ideleLevelEquiv)}`ideleClassHom_ideleLevelEquiv`).
For an arbitrary layer $`V \triangleleft U` of $`\operatorname{globalFormation}(K)`, with fixed
fields $`L \supseteq F`, it identifies the coefficient module of the layer with $`C_L`, on which
$`U` acts through its restrictions to $`L`, and its ground level with $`C_F`.

At the ground, $`U = G_K` and $`E` is the bottom subextension, the image of $`K` in $`K^s`; reading
$`C_E` as $`C_K` through extension of ideles gives
{forward}`TauCeti.ClassFieldTheory.globalGroundEquiv` of $`K`, an equivalence
$`C_K \simeq (C_{K^s})^{G_K}` (where Kˢ is $`K^s`), the ground level of every layer
$`V \triangleleft G_K`, that is, of every finite Galois extension of $`K`.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.ideleClassLevelEquiv`: the level of the idele-class formation
  at an open subgroup with fixed field $`E` is the idele class group of $`E`.
* {forward}`TauCeti.ClassFieldTheory.globalGroundEquiv` of $`K`: the ground level of the
  idele-class formation is the idele class group of $`K`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.ideleClassLevelEquiv_mk`: the class of an idele of $`E` goes to
  the class of the same idele of $`K^s`.
* {forward}`TauCeti.ClassFieldTheory.ideleClassLevelEquiv_units_map_adeleEquiv`,
  {forward}`TauCeti.ClassFieldTheory.ideleClassLevelEquiv_smul`:
  {forward (full := TauCeti.ClassFieldTheory.ideleClassLevelEquiv)}`ideleClassLevelEquiv` is Galois
  equivariant.
* {forward}`TauCeti.ClassFieldTheory.ideleClassHom_ideleLevelEquiv`: it is compatible with
  {name (full := TauCeti.ClassFieldTheory.ideleLevelEquiv)}`ideleLevelEquiv` and the quotient map
  from ideles to idele classes.
* {forward}`TauCeti.ClassFieldTheory.globalGroundEquiv_mk`: the class of an idele of $`K` goes to
  the class of its extension to $`K^s`.
* {forward}`TauCeti.ClassFieldTheory.coe_ideleClassLevelEquiv_ideleClassExtension` and
  {forward}`TauCeti.ClassFieldTheory.LayerRestriction.groundInclusion_ideleClassLevelEquiv`:
  extension of idele classes agrees with inclusion of levels.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §2.
-/

public section

noncomputable section

open IntermediateField NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

local notation "Ω" => FiniteGaloisIntermediateField K (SeparableClosure K)

section Level

variable {E : IntermediateField K (SeparableClosure K)} [NumberField E]
  {U : OpenSubgroup (AbsoluteGaloisGroup K)} (hU : fixedField U.toSubgroup = E)

/-- The additive map $`I_E \to (C_{K^s})^U`, sending an idele of {lean}`E` to its idele class in
$`K^s`. It lands in the level because {name}`ideleClassHom` preserves levels. -/
private def ideleToClassLevel : Additive (IdeleGroup (𝓞 E) E) →+ (globalFormation K).level U :=
  AddMonoidHom.codRestrict ((ideleClassCoeffEquivGlobalFormation K).toAddMonoidHom.comp
      ((ideleClassMk K).toAddMonoidHom.comp (ideleCoeffOfIntermediateField K E)))
    _ fun a ↦ by
      have := Formation.map_mem_level (ideleClassHom K) (ideleLevelEquiv hU a).property
      rwa [ideleLevelEquiv_apply_coe, ideleClassHom_hom_apply] at this

private theorem coe_ideleToClassLevel (a : Additive (IdeleGroup (𝓞 E) E)) :
    (ideleToClassLevel hU a : (globalFormation K).toRep.V) =
      ideleClassCoeffEquivGlobalFormation K
        (ideleClassMk K (ideleCoeffOfIntermediateField K E a)) :=
  (rfl)

include hU in
/-- An idele of {lean}`E` whose class in $`K^s` vanishes is principal in {lean}`E`: it is the
principal idele of a unit of $`K^s` fixed by the subgroup fixing {lean}`E`, hence of a unit of
{lean}`E`. -/
private theorem mem_principalSubgroup_of_ideleClassMk_eq_zero {a : IdeleGroup (𝓞 E) E}
    (ha : ideleClassMk K (ideleCoeffOfIntermediateField K E (.ofMul a)) = 0) :
    a ∈ IdeleGroup.principalSubgroup (𝓞 E) E := by
  obtain ⟨y, hy⟩ := ideleClassMk_eq_zero_iff.1 ha
  -- The unit `y` is fixed by `U`, so it lies in the fixed field `E` of `U`.
  have hyU : unitsCoeffEquivUnitsFormation K y ∈ (unitsFormation K).level U := by
    refine (unitsFormation K).mem_level.2 fun u hu ↦ ?_
    rw [← unitsCoeffEquivUnitsFormation_smul]
    refine congrArg _ (principalIdele_injective ?_)
    rw [map_smul, hy, smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup
      (toSubgroup_eq_fixingSubgroup_of_fixedField_eq hU ▸ hu)]
  rw [mem_level_unitsFormation_iff, hU] at hyU
  set e : E := ⟨_, hyU⟩
  have he : e ≠ 0 := fun h ↦ y.toMul.ne_zero (congrArg Subtype.val h)
  refine ⟨Units.mk0 e he, Additive.ofMul.injective (ideleCoeffOfIntermediateField_injective ?_)⟩
  rw [← principalIdele_ofMul_map_algebraMap, ← hy]
  exact congrArg _ (Additive.toMul.injective (Units.ext rfl))

include hU in
private theorem ideleToClassLevel_eq_zero_iff {a : IdeleGroup (𝓞 E) E} :
    ideleToClassLevel hU (.ofMul a) = 0 ↔ a ∈ IdeleGroup.principalSubgroup (𝓞 E) E := by
  rw [← ZeroMemClass.coe_eq_zero, coe_ideleToClassLevel, AddEquiv.map_eq_zero_iff]
  refine ⟨mem_principalSubgroup_of_ideleClassMk_eq_zero hU, ?_⟩
  rintro ⟨u, rfl⟩
  rw [ideleClassMk_eq_zero_iff, ← principalIdele_ofMul_map_algebraMap]
  exact ⟨_, rfl⟩

private theorem ker_ideleToClassLevel :
    (AddMonoidHom.toMultiplicativeRight (ideleToClassLevel hU) :
      IdeleGroup (𝓞 E) E →* Multiplicative ((globalFormation K).level U)).ker =
      IdeleGroup.principalSubgroup (𝓞 E) E := by
  ext a
  exact MonoidHom.mem_ker.trans (ofAdd_eq_one.trans (ideleToClassLevel_eq_zero_iff hU))

private theorem surjective_ideleToClassLevel : Function.Surjective (ideleToClassLevel hU) := by
  rintro ⟨z, hz⟩
  obtain ⟨c, rfl⟩ := (ideleClassCoeffEquivGlobalFormation K).surjective z
  obtain ⟨x, hx, rfl⟩ := Subgroup.exists_forall_smul_eq_and_ideleClassMk_eq U.toSubgroup (c := c)
    fun u hu ↦ (ideleClassCoeffEquivGlobalFormation K).injective <| by
      rw [ideleClassCoeffEquivGlobalFormation_smul]
      exact (globalFormation K).mem_level.1 hz u hu
  obtain ⟨a, rfl⟩ := (mem_level_ideleFormation_iff hU).1 <|
    (ideleFormation K).mem_level.2 fun u hu ↦ by rw [← ideleCoeffEquivIdeleFormation_smul, hx u hu]
  exact ⟨a, rfl⟩

/-- *The level of the idele-class formation is the idele class group of the fixed field*: if the
fixed field of the open subgroup {lean}`U` is the finite subextension {lean}`E`, then sending the
class of an idele of {lean}`E` to its class as an idele of $`K^s` identifies the idele class group
$`C_E = I_E / E^x` with the level $`(C_{K^s})^U` of {lean}`globalFormation K`. Applied to the open
normal subgroup fixing a finite Galois extension $`L/K`, it identifies the top level of the layer of
$`L` with $`C_L`; applied to the two subgroups of an arbitrary layer $`V \triangleleft U`, it
identifies its coefficient module and its ground level with the idele class groups of their fixed
fields. -/
def ideleClassLevelEquiv : Additive (IdeleClassGroup (𝓞 E) E) ≃+ (globalFormation K).level U :=
  MulEquiv.toAdditiveLeft <|
    (QuotientGroup.quotientMulEquivOfEq (ker_ideleToClassLevel hU).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (surjective_ideleToClassLevel hU))

/-- {lean}`ideleClassLevelEquiv hU` sends the class of an idele of {lean}`E` to the class of the
same idele of $`K^s`. -/
@[simp]
theorem ideleClassLevelEquiv_mk (a : IdeleGroup (𝓞 E) E) :
    (dsimp% only ((ideleClassLevelEquiv hU (.ofMul (a : IdeleClassGroup (𝓞 E) E)) :
        (globalFormation K).level U) : (globalFormation K).toRep.V)) =
      ideleClassCoeffEquivGlobalFormation K
        (ideleClassMk K (ideleCoeffOfIntermediateField K E (.ofMul a))) :=
  (rfl)

/-- *{name}`ideleClassLevelEquiv` is Galois equivariant*: if $`g \in G_K` restricts on {lean}`E` to
the automorphism {lean}`e` of {lean}`E`, then {lean}`g` acts on the level as {lean}`e` acts on the
idele classes of {lean}`E`. -/
theorem ideleClassLevelEquiv_units_map_adeleEquiv (g : AbsoluteGaloisGroup K) (e : E ≃+* E)
    (he : ∀ x : E, ((e x : E) : SeparableClosure K) = g x) (a : IdeleGroup (𝓞 E) E) :
    (dsimp% only ((ideleClassLevelEquiv hU (.ofMul
        ((Units.map (GlobalNumberFields.adeleEquiv E E e).toMonoidHom a :
          IdeleGroup (𝓞 E) E) : IdeleClassGroup (𝓞 E) E)) :
          (globalFormation K).level U) : (globalFormation K).toRep.V)) =
      (globalFormation K).toRep.ρ g
        (ideleClassLevelEquiv hU (.ofMul (a : IdeleClassGroup (𝓞 E) E))) := by
  rw [ideleClassLevelEquiv_mk, ideleClassLevelEquiv_mk,
    ← smul_ideleCoeffOfIntermediateField g e he, map_smul,
    ideleClassCoeffEquivGlobalFormation_smul]

/-- *{name}`ideleClassLevelEquiv` is Galois equivariant*: if {lean}`E` is normal over {lean}`K`,
then $`g \in G_K` acts on the level as its restriction to $`\operatorname{Gal}(E/K)` acts on the
idele classes of {lean}`E`. -/
theorem ideleClassLevelEquiv_smul [Normal K E] (g : AbsoluteGaloisGroup K)
    (a : IdeleGroup (𝓞 E) E) :
    (dsimp% only ((ideleClassLevelEquiv hU (.ofMul
        ((Units.map (GlobalNumberFields.adeleGaloisAction K E (g.restrictNormal E)) a :
          IdeleGroup (𝓞 E) E) : IdeleClassGroup (𝓞 E) E)) :
          (globalFormation K).level U) : (globalFormation K).toRep.V)) =
      (globalFormation K).toRep.ρ g
        (ideleClassLevelEquiv hU (.ofMul (a : IdeleClassGroup (𝓞 E) E))) := by
  rw [ideleClassLevelEquiv_mk, ideleClassLevelEquiv_mk,
    ← smul_ideleCoeffOfIntermediateField_of_normal, map_smul,
    ideleClassCoeffEquivGlobalFormation_smul]

/-- *{name}`ideleClassLevelEquiv` is induced by {name}`ideleLevelEquiv`*: the quotient map from
ideles to idele classes sends the idele of $`K^s` attached to an idele {lean}`a` of {lean}`E` to the
class of {lean}`a`. -/
theorem ideleClassHom_ideleLevelEquiv (a : IdeleGroup (𝓞 E) E) :
    (ideleClassHom K).hom (ideleLevelEquiv hU (.ofMul a)) =
      ideleClassLevelEquiv hU (.ofMul (a : IdeleClassGroup (𝓞 E) E)) := by
  rw [ideleLevelEquiv_apply_coe, ideleClassHom_hom_apply, ideleClassLevelEquiv_mk]

end Level

/-- *Extension of idele classes is inclusion of levels.* For finite subextensions $`F \subseteq E`
inside $`K^s`, extending an idele class from {lean}`F` to {lean}`E` does not change its image in the
ambient idele-class formation. -/
theorem coe_ideleClassLevelEquiv_ideleClassExtension
    {F E : IntermediateField K (SeparableClosure K)} [NumberField F] [NumberField E]
    [Algebra F E] [IsScalarTower F E (SeparableClosure K)]
    {U W : OpenSubgroup (AbsoluteGaloisGroup K)}
    (hF : fixedField U.toSubgroup = F) (hE : fixedField W.toSubgroup = E)
    (c : IdeleClassGroup (𝓞 F) F) :
    (ideleClassLevelEquiv hE (.ofMul (GlobalNumberFields.ideleClassExtension F E c)) :
        (globalFormation K).toRep.V) =
      (ideleClassLevelEquiv hF (.ofMul c) : (globalFormation K).toRep.V) := by
  induction c using QuotientGroup.induction_on with | H a => ?_
  rw [GlobalNumberFields.ideleClassExtension_mk, ideleClassLevelEquiv_mk,
    ideleClassLevelEquiv_mk, ideleCoeffOfIntermediateField_ideleExtension]

/-- *The ground inclusion of the idele-class formation is extension of idele classes.* If a layer
restriction raises the ground field from {lean}`F` to {lean}`E`, its ground inclusion is the usual
map $`C_F \to C_E` under the fixed-field level identifications. -/
theorem LayerRestriction.groundInclusion_ideleClassLevelEquiv
    {F E : IntermediateField K (SeparableClosure K)} [NumberField F] [NumberField E]
    [Algebra F E] [IsScalarTower F E (SeparableClosure K)]
    {small big : NormalLayer (AbsoluteGaloisGroup K)} (T : LayerRestriction small big)
    (hF : fixedField big.ground.toSubgroup = F)
    (hE : fixedField small.ground.toSubgroup = E) (c : IdeleClassGroup (𝓞 F) F) :
    T.groundInclusion (globalFormation K) (ideleClassLevelEquiv hF (.ofMul c)) =
      ideleClassLevelEquiv hE (.ofMul (GlobalNumberFields.ideleClassExtension F E c)) := by
  apply Subtype.ext
  rw [groundInclusion_apply_coe, coe_ideleClassLevelEquiv_ideleClassExtension hF hE]

/-! ### The ground level -/

section Ground

variable (K)

/-- *The ground level of the idele-class formation is the idele class group of {lean}`K`*: extension
of ideles from {lean}`K` to $`K^s` identifies $`C_K` with the level $`(C_{K^s})^{G_K}` of
{lean}`globalFormation K`. It is {name}`ideleClassLevelEquiv` at the bottom subextension, read on
$`C_K` through the identification of {lean}`K` with its image in $`K^s`. -/
def globalGroundEquiv :
    Additive (IdeleClassGroup (𝓞 K) K) ≃+ (globalFormation K).level ⊤ :=
  (MulEquiv.ofBijective _ (GlobalNumberFields.ideleClassExtension_bijective K
      ((⊥ : Ω) : IntermediateField K (SeparableClosure K))
      fun x ↦ (mem_bot.1 x.property).imp fun _ hc ↦ Subtype.ext hc)).toAdditive.trans
    (ideleClassLevelEquiv (E := ((⊥ : Ω) : IntermediateField K (SeparableClosure K)))
      (TauCeti.fixedField_toSubgroup_top K))

/-- {lean}`globalGroundEquiv K` sends the class of an idele of {lean}`K` to the class of its
extension to $`K^s`. -/
@[simp]
theorem globalGroundEquiv_mk (a : IdeleGroup (𝓞 K) K) :
    (dsimp% only ((globalGroundEquiv K (.ofMul (a : IdeleClassGroup (𝓞 K) K)) :
        (globalFormation K).level ⊤) : (globalFormation K).toRep.V)) =
      ideleClassCoeffEquivGlobalFormation K (ideleClassMk K (ideleCoeffOf K ⊥
        (.ofMul (GlobalNumberFields.ideleExtension K
          ((⊥ : Ω) : IntermediateField K (SeparableClosure K)) a)))) := by
  simp only [globalGroundEquiv, AddEquiv.trans_apply, MulEquiv.toAdditive_apply_apply,
    toMul_ofMul, MulEquiv.ofBijective_apply, GlobalNumberFields.ideleClassExtension_mk,
    ideleClassLevelEquiv_mk, ideleCoeffOfIntermediateField_coe]

end Ground

end TauCeti.ClassFieldTheory
