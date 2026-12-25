/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The formation of the units of a separable closure

For a field $`K` with separable closure $`K^s` and absolute Galois group
$`G_K = \operatorname{Gal}(K^s/K)`, this file builds the *formation*
{forward}`TauCeti.ClassFieldTheory.unitsFormation` $`K` whose coefficient module is the
multiplicative group $`(K^s)^x`, written additively. Its level at an open subgroup $`U` is the unit
group of the fixed field of $`U`
({forward (full := TauCeti.ClassFieldTheory.mem_level_unitsFormation_iff)}`mem_level_unitsFormation_iff`),
presented as $`E^x` when that fixed field is the image of a $`K`-embedding of $`E`
({forward (full := TauCeti.ClassFieldTheory.unitsLevelEquiv)}`unitsLevelEquiv`), and its finite
normal layers are the finite Galois extensions $`E/F` inside $`K^s`. It is the formation on which
the local class formation is to be built.

For a finite extension $`L/K` embedded in $`K^s`, restriction of this formation from $`G_K` to the
open subgroup identified with $`G_L` is canonically isomorphic to
{forward}`TauCeti.ClassFieldTheory.unitsFormation` $`L`
({forward (full := TauCeti.ClassFieldTheory.localFormationRestrict)}`localFormationRestrict`). On
coefficients this isomorphism is induced by the identification $`L^s \simeq K^s` extending the
chosen embedding.

The first input of the class-formation axioms is proved here, for every field $`K`: *Hilbert 90 on
every finite normal layer*
({forward (full := TauCeti.ClassFieldTheory.subsingleton_h1_unitsFormation)}`subsingleton_h1_unitsFormation`),
$`H^1(U / V, ((K^s)^x)^V) = 0` for open subgroups $`V \triangleleft U`. The finite-layer description
of the Brauer group through this formation is in
{module -checked}`TauCeti.NumberTheory.ClassFieldTheory.Brauer.Formation`.

## Implementation notes

The body of {forward (full := TauCeti.ClassFieldTheory.unitsFormation)}`unitsFormation` is not
exposed; its coefficient module is read through the dictionary
{forward (full := TauCeti.ClassFieldTheory.unitsCoeffEquivUnitsFormation)}`unitsCoeffEquivUnitsFormation`,
as
{name (scope := "TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic")}`TauCeti.ClassFieldTheory.unitsRep`
is read through
{name (scope := "TauCeti.FieldTheory.GaloisCohomology.DiscreteGalRep")}`TauCeti.galRepOfModuleEquiv`.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.unitsFormation` $`K`: the formation of $`(K^s)^x` over $`G_K`.
* {forward}`TauCeti.ClassFieldTheory.unitsCoeffEquivUnitsFormation` $`K`: its coefficient module as
  {name}`TauCeti.UnitsCoeff` $`K`.
* {forward}`TauCeti.ClassFieldTheory.localFormationRestrict` $`K` $`L` $`\sigma`: restriction
  from $`G_K` to $`G_L` as an isomorphism of topological representations.
* {forward}`TauCeti.ClassFieldTheory.localFormationHomInv` $`K` $`L` $`\sigma` $`h`: the inverse
  $`U' \to U` of the embedding $`G_L \to G_K` on a subgroup $`U'` of the image of $`U \le G_L`.
* {forward}`TauCeti.ClassFieldTheory.unitsLevelEquiv` applied to ι and hU: the level of an open
  subgroup $`U` whose fixed field is the image of $`\iota`, a $`K`-algebra homomorphism from $`E` to
  $`K^s` is $`E^x`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.mem_level_unitsFormation_iff`: the level of an open subgroup is
  the unit group of its fixed field.
* {forward}`TauCeti.ClassFieldTheory.subsingleton_h1_unitsFormation`: $`H^1` of every finite normal
  layer vanishes.

## References

* E. Artin and J. Tate, _Class Field Theory_, Chapter XIV, §1.
* J.-P. Serre, _Local Fields_, Chapter X, §1, and Chapter XI, §1.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (6.2.1).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open groupCohomology ContCohomology

variable (K : Type) [Field K]

/-- *The formation of the units of a separable closure*: the discrete module $`(K^s)^x`, written
additively as {lean}`TauCeti.UnitsCoeff K`, over the absolute Galois group
$`G_K = \operatorname{Gal}(K^s/K)`. Its elements are read through
{forward}`unitsCoeffEquivUnitsFormation`, and its level at an open subgroup is the unit group of the
fixed field of that subgroup ({forward}`mem_level_unitsFormation_iff`). -/
def unitsFormation : Formation (AbsoluteGaloisGroup K) :=
  ⟨ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K),
    ofDiscreteModule_isSmoothDiscrete ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K)⟩

/-- *The coefficient dictionary* between {lean}`TauCeti.UnitsCoeff K` and the coefficient module of
{lean}`unitsFormation K`. It is equivariant by {forward}`unitsCoeffEquivUnitsFormation_smul`. -/
def unitsCoeffEquivUnitsFormation : UnitsCoeff K ≃+ (unitsFormation K).toRep.V :=
  AddEquiv.refl _

/-- *The coefficient dictionary is equivariant*: $`G_K` acts on the coefficient module of
{lean}`unitsFormation K` as it acts on $`(K^s)^x`. -/
@[simp]
theorem unitsCoeffEquivUnitsFormation_smul (g : AbsoluteGaloisGroup K) (x : UnitsCoeff K) :
    unitsCoeffEquivUnitsFormation K (g • x) =
      (unitsFormation K).toRep.ρ g (unitsCoeffEquivUnitsFormation K x) :=
  (rfl)

/-! ### Restriction to a finite extension -/

section Restriction

open CategoryTheory

variable (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-- The homomorphism $`G_L \to G_K` obtained by identifying $`G_L` with the subgroup fixing
$`\sigma(L)` and including that subgroup in $`G_K`. -/
def localFormationHom : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K :=
  (TauCeti.galoisSubgroup K L σ).toSubgroup.subtype.comp
    (TauCeti.galoisSubgroupEquiv K L σ).toMulEquiv.toMonoidHom

/-- The embedding $`G_L \to G_K` is {name}`TauCeti.galoisSubgroupEquiv` followed by the inclusion of
the open subgroup fixing $`\sigma(L)`. -/
theorem localFormationHom_apply (g : AbsoluteGaloisGroup L) :
    localFormationHom K L σ g = TauCeti.galoisSubgroupEquiv K L σ g :=
  (rfl)

/-- The image of the embedding $`G_L \to G_K` is the open subgroup of $`G_K` fixing $`\sigma(L)`. -/
theorem range_localFormationHom :
    (localFormationHom K L σ).range = (TauCeti.galoisSubgroup K L σ).toSubgroup := by
  ext g
  refine ⟨?_, fun hg => ⟨(TauCeti.galoisSubgroupEquiv K L σ).symm ⟨g, hg⟩, ?_⟩⟩
  · rintro ⟨h, rfl⟩
    exact (TauCeti.galoisSubgroupEquiv K L σ h).property
  · rw [localFormationHom_apply, ContinuousMulEquiv.apply_symm_apply]

/-- The embedding of absolute Galois groups underlying restriction of the units formation is
continuous. -/
theorem continuous_localFormationHom : Continuous (localFormationHom K L σ) :=
  continuous_subtypeVal.comp (TauCeti.galoisSubgroupEquiv K L σ).continuous_toFun

/-- The embedding of absolute Galois groups underlying restriction of the units formation is
injective. -/
theorem injective_localFormationHom : Function.Injective (localFormationHom K L σ) :=
  Subtype.val_injective.comp (TauCeti.galoisSubgroupEquiv K L σ).injective

/-- The embedding of absolute Galois groups underlying restriction of the units formation is an
open map. -/
theorem isOpenMap_localFormationHom : IsOpenMap (localFormationHom K L σ) :=
  (TauCeti.galoisSubgroup K L σ).isOpen.isOpenMap_subtypeVal.comp
    (TauCeti.galoisSubgroupEquiv K L σ).isOpenMap

/-- *The inverse of the embedding $`G_L \to G_K` on a subgroup of the image of $`U \le G_L`*: the
continuous homomorphism $`U' \to U`, for {lean}`U' ≤ U.map (localFormationHom K L σ)`, given by the
inverse of {name}`TauCeti.galoisSubgroupEquiv` ({forward}`localFormationHom_localFormationHomInv`).
-/
def localFormationHomInv {U : Subgroup (AbsoluteGaloisGroup L)}
    {U' : Subgroup (AbsoluteGaloisGroup K)} (h : U' ≤ U.map (localFormationHom K L σ)) :
    U' →ₜ* U where
  toMonoidHom := ((TauCeti.galoisSubgroupEquiv K L σ).symm.toMulEquiv.toMonoidHom.comp
      (Subgroup.inclusion (h.trans ((Subgroup.map_le_range _ U).trans
        (range_localFormationHom K L σ).le)))).codRestrict U
    fun u => by
      obtain ⟨v, hv, hvu⟩ := h u.property
      have hu : Subgroup.inclusion (h.trans ((Subgroup.map_le_range _ U).trans
          (range_localFormationHom K L σ).le)) u = TauCeti.galoisSubgroupEquiv K L σ v :=
        Subtype.ext (hvu.symm.trans (localFormationHom_apply K L σ v))
      simpa [hu] using hv
  continuous_toFun := ((TauCeti.galoisSubgroupEquiv K L σ).symm.continuous.comp
    (continuous_subtypeVal.subtype_mk _)).subtype_mk _

/-- On underlying elements, {name}`localFormationHomInv` is the inverse of
{name}`TauCeti.galoisSubgroupEquiv`. -/
theorem localFormationHomInv_apply_coe {U : Subgroup (AbsoluteGaloisGroup L)}
    {U' : Subgroup (AbsoluteGaloisGroup K)} (h : U' ≤ U.map (localFormationHom K L σ))
    (u : U') :
    (localFormationHomInv K L σ h u : AbsoluteGaloisGroup L) =
      (TauCeti.galoisSubgroupEquiv K L σ).symm
        ⟨u, (h.trans ((Subgroup.map_le_range _ U).trans (range_localFormationHom K L σ).le))
            u.property⟩ :=
  (rfl)

/-- {name}`localFormationHomInv` is a right inverse of the embedding $`G_L \to G_K`. -/
@[simp]
theorem localFormationHom_localFormationHomInv {U : Subgroup (AbsoluteGaloisGroup L)}
    {U' : Subgroup (AbsoluteGaloisGroup K)} (h : U' ≤ U.map (localFormationHom K L σ))
    (u : U') : localFormationHom K L σ (localFormationHomInv K L σ h u) = u := by
  simp [localFormationHomInv, localFormationHom_apply]

/-- The additive equivalence on the coefficient modules underlying restriction of the units
formation along $`L/K`. It sends a unit of $`K^s` to its image in $`L^s` under the inverse of the
chosen identification $`L^s \simeq K^s`. -/
def localFormationCoeffEquiv : UnitsCoeff K ≃+ UnitsCoeff L :=
  (Units.mapEquiv (separableClosureRingEquiv K L σ).symm.toMulEquiv).toAdditive

omit [FiniteDimensional K L] in
/-- The inverse of the coefficient equivalence sends a unit of $`L^s` to its image in $`K^s` under
the chosen identification $`L^s \simeq K^s`. -/
@[simp↓ high]
theorem toMul_localFormationCoeffEquiv_symm_apply (y : UnitsCoeff L) :
    ((localFormationCoeffEquiv K L σ).symm y).toMul =
      Units.map (separableClosureRingEquiv K L σ).toMonoidHom y.toMul :=
  (rfl)

/-- The coefficient equivalence underlying {forward}`localFormationRestrict` is equivariant for the
embedding $`G_L \to G_K`. -/
@[simp]
theorem localFormationCoeffEquiv_smul (g : AbsoluteGaloisGroup L) (x : UnitsCoeff K) :
    localFormationCoeffEquiv K L σ ((localFormationHom K L σ g) • x) =
      g • localFormationCoeffEquiv K L σ x := by
  refine Additive.toMul.injective (Units.ext ?_)
  simp [localFormationCoeffEquiv, localFormationHom, AlgEquiv.smul_units_def,
    TauCeti.galoisSubgroupEquiv_apply]

/-- *Restriction of the units formation to a finite extension.* A {lean}`K`-embedding $`\sigma`, a
$`K`-algebra homomorphism from $`L` to $`K^s` identifies $`G_L` with the open subgroup of $`G_K`
fixing $`\sigma(L)`. After restricting the $`G_K`-representation $`(K^s)^x` along this embedding,
the inverse of the ring isomorphism {lean}`separableClosureRingEquiv K L σ` $`: L^s \simeq_{+*} K^s`
identifies it with the $`G_L`-representation $`(L^s)^x`. This is the coefficient comparison used
to regard a finite layer over {lean}`L` as a layer of the formation over {lean}`K`. -/
def localFormationRestrict :
    TopRep.res (localFormationHom K L σ) (unitsFormation K).module ≅
      (unitsFormation L).module := by
  let e : UnitsCoeff K ≃ₗ[ℤ] UnitsCoeff L :=
    (localFormationCoeffEquiv K L σ).toIntLinearEquiv
  let ec : UnitsCoeff K ≃L[ℤ] UnitsCoeff L :=
    { e with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let er :
      (TopRep.res (localFormationHom K L σ) (unitsFormation K).module).ρ.Equiv
        (unitsFormation L).module.ρ :=
    ContRepresentation.Equiv.mk ec fun g => ContinuousLinearMap.ext fun x =>
      localFormationCoeffEquiv_smul K L σ g x
  exact
    { hom := TopRep.ofHom er.toContIntertwiningMap
      inv := TopRep.ofHom er.symm.toContIntertwiningMap
      hom_inv_id := by
        apply TopRep.hom_ext
        ext x
        exact er.symm_apply_apply x
      inv_hom_id := by
        apply TopRep.hom_ext
        ext x
        exact er.apply_symm_apply x }

/-- {name}`localFormationRestrict` sends a coefficient $`x \in (K^s)^x` to its image in $`(L^s)^x`
under the inverse identification of separable closures. -/
@[simp]
theorem localFormationRestrict_hom_apply (x : UnitsCoeff K) :
    (dsimp% only
      ((localFormationRestrict K L σ).hom (unitsCoeffEquivUnitsFormation K x) :
        (unitsFormation L).module.V)) =
      unitsCoeffEquivUnitsFormation L (localFormationCoeffEquiv K L σ x) :=
  (rfl)

/-- The inverse of {name}`localFormationRestrict` sends a coefficient $`y \in (L^s)^x` along the
chosen identification $`L^s \simeq K^s`. -/
@[simp]
theorem localFormationRestrict_inv_apply (y : UnitsCoeff L) :
    (dsimp% only
      ((localFormationRestrict K L σ).inv (unitsCoeffEquivUnitsFormation L y) :
        (unitsFormation K).module.V)) =
      unitsCoeffEquivUnitsFormation K ((localFormationCoeffEquiv K L σ).symm y) :=
  (rfl)

end Restriction

variable {K}

/-- *The level of an open subgroup {lean}`U` is the unit group of its fixed field*: a unit of $`K^s`
lies in the level $`((K^s)^x)^U` exactly when it lies in the fixed field of {lean}`U`. Its
{tactic}`simp` priority is high so that {tactic}`simp` uses it in preference to the generic
{name}`Formation.mem_level`. -/
@[simp high]
theorem mem_level_unitsFormation_iff {U : OpenSubgroup (AbsoluteGaloisGroup K)}
    {x : UnitsCoeff K} :
    (dsimp% only (unitsCoeffEquivUnitsFormation K x ∈ (unitsFormation K).level U)) ↔
      ((x.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) ∈
        IntermediateField.fixedField U.toSubgroup := by
  rw [Formation.mem_level, IntermediateField.mem_fixedField_iff]
  refine forall₂_congr fun u _ => ?_
  rw [← unitsCoeffEquivUnitsFormation_smul, (unitsCoeffEquivUnitsFormation K).injective.eq_iff,
    ← Additive.toMul.injective.eq_iff, Units.ext_iff]
  rfl

/-! ### Levels as unit groups of embedded fields -/

section Level

open IntermediateField

variable {E : Type*} [Field E] [Algebra K E]

/-- The image of a {lean}`K`-embedding of a unit of {lean}`E` lies in the level of an open subgroup
whose fixed field is the image of the embedding. -/
private theorem unitsCoeffEquivUnitsFormation_map_mem_level (ι : E →ₐ[K] SeparableClosure K)
    {U : OpenSubgroup (AbsoluteGaloisGroup K)} (hU : fixedField U.toSubgroup = ι.fieldRange)
    (x : Eˣ) :
    unitsCoeffEquivUnitsFormation K (Additive.ofMul (Units.map (ι : E →* SeparableClosure K) x))
      ∈ (unitsFormation K).level U := by
  rw [mem_level_unitsFormation_iff, hU]
  exact ⟨x, rfl⟩

/-- The additive map $`E^x \to ((K^s)^x)^U` underlying {forward}`unitsLevelEquiv`. -/
private def unitsLevelHom (ι : E →ₐ[K] SeparableClosure K)
    {U : OpenSubgroup (AbsoluteGaloisGroup K)} (hU : fixedField U.toSubgroup = ι.fieldRange) :
    Additive Eˣ →+ (unitsFormation K).level U :=
  AddMonoidHom.codRestrict ((unitsCoeffEquivUnitsFormation K).toAddMonoidHom.comp
      (Units.map (ι : E →* SeparableClosure K)).toAdditive) _
    (unitsCoeffEquivUnitsFormation_map_mem_level ι hU)

private theorem coe_unitsLevelHom (ι : E →ₐ[K] SeparableClosure K)
    {U : OpenSubgroup (AbsoluteGaloisGroup K)} (hU : fixedField U.toSubgroup = ι.fieldRange)
    (x : Additive Eˣ) :
    ((unitsLevelHom ι hU x : (unitsFormation K).level U) : (unitsFormation K).toRep.V) =
      unitsCoeffEquivUnitsFormation K
        (Additive.ofMul (Units.map (ι : E →* SeparableClosure K) x.toMul)) :=
  (rfl)

private theorem bijective_unitsLevelHom (ι : E →ₐ[K] SeparableClosure K)
    {U : OpenSubgroup (AbsoluteGaloisGroup K)} (hU : fixedField U.toSubgroup = ι.fieldRange) :
    Function.Bijective (unitsLevelHom ι hU) := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · have h := congrArg Subtype.val h
    rw [coe_unitsLevelHom, coe_unitsLevelHom] at h
    exact Additive.toMul.injective <| Units.map_injective ι.injective <|
      Additive.ofMul.injective ((unitsCoeffEquivUnitsFormation K).injective h)
  · -- The unit underlying `z` lies in the fixed field of `U`, the image of `ι`.
    obtain ⟨z, hz⟩ := z
    obtain ⟨w, rfl⟩ := (unitsCoeffEquivUnitsFormation K).surjective z
    obtain ⟨e, he⟩ : ((w.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) ∈ ι.fieldRange := by
      rw [← hU, ← mem_level_unitsFormation_iff]
      exact hz
    have he0 : e ≠ 0 := fun h0 => w.toMul.ne_zero (by rw [← he, h0, map_zero])
    refine ⟨Additive.ofMul (Units.mk0 e he0), Subtype.ext ?_⟩
    rw [coe_unitsLevelHom]
    exact congrArg _ (Additive.toMul.injective (Units.ext he))

/-- *The level of an open subgroup is the unit group of its fixed field*, presented as $`E^x`: if
the fixed field of {lean}`U` is the image of a {lean}`K`-embedding $`\iota`, a $`K`-algebra
homomorphism from $`E` to $`K^s`, then {lean}`ι` identifies $`E^x` with the level $`((K^s)^x)^U` of
{lean}`unitsFormation K`. Applied to {lean}`K` itself and to a finite Galois extension $`L`, it
identifies the ground and top levels of the layer of $`L` with $`K^x` and $`L^x`. -/
def unitsLevelEquiv (ι : E →ₐ[K] SeparableClosure K) {U : OpenSubgroup (AbsoluteGaloisGroup K)}
    (hU : fixedField U.toSubgroup = ι.fieldRange) :
    Additive Eˣ ≃+ (unitsFormation K).level U :=
  AddEquiv.ofBijective (unitsLevelHom ι hU) (bijective_unitsLevelHom ι hU)

/-- {lean}`unitsLevelEquiv ι hU` sends a unit {lean}`x` of {lean}`E` to the unit $`\iota x` of
$`K^s`. -/
@[simp]
theorem unitsLevelEquiv_apply_coe (ι : E →ₐ[K] SeparableClosure K)
    {U : OpenSubgroup (AbsoluteGaloisGroup K)} (hU : fixedField U.toSubgroup = ι.fieldRange)
    (x : Additive Eˣ) :
    (dsimp% only
      ((unitsLevelEquiv ι hU x : (unitsFormation K).level U) : (unitsFormation K).toRep.V)) =
      unitsCoeffEquivUnitsFormation K
        (Additive.ofMul (Units.map (ι : E →* SeparableClosure K) x.toMul)) :=
  (rfl)

end Level

/-! ### Hilbert 90 on the finite normal layers -/

/-- Read a cocycle on a formation layer as a function valued in the corresponding fixed points
of $`(K^s)^x`. -/
private def unitsCocycle (L : NormalLayer (AbsoluteGaloisGroup K))
    (f : L.Gal → (L.rep (unitsFormation K)).V) :
    L.Gal → FixedPoints.addSubgroup L.relativeTop (UnitsCoeff K) := fun q =>
  L.coeffFixedPointsEquiv (unitsCoeffEquivUnitsFormation K)
    (unitsCoeffEquivUnitsFormation_smul K) (f q)

/-- Reading a layer cocycle through the coefficient dictionary preserves the cocycle identity. -/
private theorem isCocycle₁_unitsCocycle (L : NormalLayer (AbsoluteGaloisGroup K))
    {f : L.Gal → (L.rep (unitsFormation K)).V}
    (hf : ∀ σ τ, f (σ * τ) = (L.rep (unitsFormation K)).ρ σ (f τ) + f σ) :
    IsCocycle₁ (unitsCocycle L f) := fun σ τ => by
  have h := congrArg (L.coeffFixedPointsEquiv (unitsCoeffEquivUnitsFormation K)
    (unitsCoeffEquivUnitsFormation_smul K)) (hf σ τ)
  rw [map_add] at h
  exact h.trans (congrArg (· + _) (L.coeffFixedPointsEquiv_ρ _ _ σ (f τ)))

/-- Hilbert 90 on a finite layer $`U / N` of a closed subgroup {lean}`U` of $`G_K`, in the explicit
form used by inflation. -/
private theorem isCoboundary₁_of_isCocycle₁_quotient (U : Subgroup (AbsoluteGaloisGroup K))
    (hU : IsClosed (U : Set (AbsoluteGaloisGroup K))) (N : Subgroup U) [N.Normal]
    (hN : IsOpen (N : Set U)) {f : U ⧸ N → FixedPoints.addSubgroup N (UnitsCoeff K)}
    (hf : IsCocycle₁ f) : IsCoboundary₁ f := by
  -- Inflation `H¹(U ⧸ N, ((Kˢ)ˣ)^N) → H¹(U, (Kˢ)ˣ)` is injective, and its target vanishes by
  -- Hilbert 90 for the closed subgroup `U`.
  have : DiscreteTopology (U ⧸ N) := QuotientGroup.discreteTopology hN
  have := subsingleton_H1_unitsCoeff_of_isClosed K U hU
  have hz : f ∈ Z1 (U ⧸ N) (FixedPoints.addSubgroup N (UnitsCoeff K)) :=
    mem_Z1_iff.2 ⟨continuous_of_discreteTopology, hf⟩
  exact mem_B1_iff.1 (H1pi_eq_zero_iff.1 (explicitInfl1_injective U (UnitsCoeff K) N
    (a₁ := ((⟨f, hz⟩ : Z1 _ _) : H1 _ _)) (a₂ := 0) (Subsingleton.elim _ _)))

/-- *Hilbert 90 on a finite normal layer* of the formation of units: for open subgroups
$`V \triangleleft U` of $`G_K`, $`H^1(U / V, ((K^s)^x)^V) = 0`. In field notation,
$`H^1(\operatorname{Gal}(E/F), E^x) = 0` for the finite Galois extension $`E/F` of fixed fields of
$`V` and $`U`; this is the first axiom of a class formation. -/
theorem subsingleton_h1_unitsFormation (L : NormalLayer (AbsoluteGaloisGroup K)) :
    Subsingleton (L.H (unitsFormation K) 1) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  induction c using H1_induction_on with
  | h f => ?_
  rw [H1π_eq_zero_iff]
  -- The cocycle `f`, read with values in the fixed points of `V` in `(Kˢ)ˣ`, is a coboundary.
  have : (L.top.toSubgroup.subgroupOf L.ground.toSubgroup).Normal := L.normal
  obtain ⟨m, hm⟩ := isCoboundary₁_of_isCocycle₁_quotient L.ground.toSubgroup L.ground.isClosed
    (L.top.toSubgroup.subgroupOf L.ground.toSubgroup) (L.top.isOpen.preimage continuous_subtypeVal)
    (f := unitsCocycle L f) (isCocycle₁_unitsCocycle L ((mem_cocycles₁_iff f).1 f.property))
  let e := L.coeffFixedPointsEquiv (unitsCoeffEquivUnitsFormation K)
    (unitsCoeffEquivUnitsFormation_smul K)
  refine ⟨e.symm m, funext fun σ => e.injective ?_⟩
  rw [d₀₁_hom_apply, map_sub, NormalLayer.coeffFixedPointsEquiv_ρ, AddEquiv.apply_symm_apply]
  exact hm σ

end TauCeti.ClassFieldTheory
