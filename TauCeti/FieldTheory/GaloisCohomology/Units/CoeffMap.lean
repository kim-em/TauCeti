/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit coefficients along an embedding of fields

For a $`K`-embedding $`\sigma`, a $`K`-algebra homomorphism from $`L` to $`K^s`, the chosen
identification of separable closures
$`\operatorname{separableClosureRingEquiv}(K, L, \sigma) : L^s \simeq_{+*} K^s` carries the units of
$`L^s` to the units of $`K^s` and back. These are the coefficient legs, with unit coefficients, of
corestriction and restriction along $`L/K`; they involve no exponent, Kummer map or Hilbert 90, so
they live here rather than in {module -checked}`TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic`,
which uses them for the Kummer sequence.

## Main definitions

* {forward}`TauCeti.unitsCoeffMapSymm`: the units of $`L^s` as units of $`K^s`.
* {forward}`TauCeti.unitsCoeffMap`: the units of $`K^s` as units of $`L^s`, its inverse.

## Main results

* {forward}`TauCeti.unitsCoeffMapSymm_smul`, {forward}`TauCeti.unitsCoeffMap_smul`: both are
  equivariant along $`G_L \simeq_{t*} \operatorname{Gal}(K^s/\sigma(L))`;
  {forward}`TauCeti.unitsCoeffMap_coe_smul` is the second with $`G_L` acting through $`G_K`.
* {forward}`TauCeti.unitsCoeffMapSymm_unitsCoeffMap`,
  {forward}`TauCeti.unitsCoeffMap_unitsCoeffMapSymm`: they are inverse to each other, also as
  additive maps ({forward}`TauCeti.unitsCoeffMapSymm_comp_unitsCoeffMap`,
  {forward}`TauCeti.unitsCoeffMap_comp_unitsCoeffMapSymm`).
* {forward}`TauCeti.unitsCoeffMapSymm_unitsCoeffPow`,
  {forward}`TauCeti.unitsCoeffMap_unitsCoeffPow`: both commute with the $`n`th power map
  {name}`TauCeti.unitsCoeffPow`.
* {forward}`TauCeti.unitsCoeffMapSymm_coe_baseUnitsEquivInvariants`,
  {forward}`TauCeti.unitsCoeffMap_coe_embeddedUnitsInvariants`,
  {forward}`TauCeti.unitsCoeffMap_coe_baseUnitsEquivInvariants`: their effect on the invariants
  attached to units of $`L` and of $`K`.
-/

public section

noncomputable section

namespace TauCeti

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-- *The units of $`L^s` as units of $`K^s`*, along the identification of separable closures. It is
the ambient coefficient map of the Kummer sequence for which
{name (scope := "TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic")}`TauCeti.kummerCoeffMapSymm` is
the map of $`n`th roots of unity. -/
def unitsCoeffMapSymm : UnitsCoeff L →+ UnitsCoeff K :=
  MonoidHom.toAdditive (Units.map (separableClosureRingEquiv K L σ).toMonoidHom)

/-- {name}`unitsCoeffMapSymm` applies the identification of separable closures to a unit. -/
@[simp]
theorem toMul_unitsCoeffMapSymm (y : UnitsCoeff L) :
    (unitsCoeffMapSymm K L σ y).toMul =
      Units.map (separableClosureRingEquiv K L σ).toMonoidHom y.toMul :=
  (rfl)

/-- *{name}`unitsCoeffMapSymm` is equivariant* along the inverse of
$`G_L \simeq_{t*} \operatorname{Gal}(K^s/\sigma(L))`. -/
@[simp]
theorem unitsCoeffMapSymm_smul (h : ↥σ.fieldRange.fixingSubgroup) (y : UnitsCoeff L) :
    unitsCoeffMapSymm K L σ ((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm h • y) =
      h • unitsCoeffMapSymm K L σ y := by
  refine Additive.toMul.injective ?_
  rw [Subgroup.smul_def (α := UnitsCoeff K), toMul_unitsCoeffMapSymm, Additive.toMul_smul,
    Additive.toMul_smul, toMul_unitsCoeffMapSymm]
  exact Units.ext (by simp [absoluteGaloisGroupEquivFixingSubgroup_symm_apply])

/-- *The units of $`K^s` as units of $`L^s`*, along the inverse of the identification of separable
closures: the inverse of {name}`TauCeti.unitsCoeffMapSymm`
({forward}`unitsCoeffMapSymm_unitsCoeffMap`), and the coefficient leg of restriction with unit
coefficients, as
{name (scope := "TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic")}`TauCeti.kummerCoeffMap` is for
the roots of unity. -/
def unitsCoeffMap : UnitsCoeff K →+ UnitsCoeff L :=
  MonoidHom.toAdditive (Units.map (separableClosureRingEquiv K L σ).symm.toMonoidHom)

/-- {name}`unitsCoeffMap` applies the inverse identification of separable closures to a unit. -/
@[simp]
theorem toMul_unitsCoeffMap (x : UnitsCoeff K) :
    (unitsCoeffMap K L σ x).toMul =
      Units.map (separableClosureRingEquiv K L σ).symm.toMonoidHom x.toMul :=
  (rfl)

/-- *{name}`unitsCoeffMap` is equivariant* along
$`G_L \simeq_{t*} \operatorname{Gal}(K^s/\sigma(L))`: an automorphism {lean}`g` of $`L^s` over
{lean}`L` acts on $`(K^s)^x` through its image in the subgroup of $`G_K` fixing $`\sigma(L)`. -/
@[simp]
theorem unitsCoeffMap_smul (g : AbsoluteGaloisGroup L) (x : UnitsCoeff K) :
    unitsCoeffMap K L σ (absoluteGaloisGroupEquivFixingSubgroup K L σ g • x) =
      g • unitsCoeffMap K L σ x := by
  refine Additive.toMul.injective ?_
  rw [Subgroup.smul_def (α := UnitsCoeff K), toMul_unitsCoeffMap, Additive.toMul_smul,
    Additive.toMul_smul, toMul_unitsCoeffMap]
  exact Units.ext (by simp [absoluteGaloisGroupEquivFixingSubgroup_apply])

/-- {name}`TauCeti.unitsCoeffMap_smul` with {lean}`g` acting on $`(K^s)^x` through its image in
$`G_K`, the form the compatible pair of
{name (scope := "TauCeti.FieldTheory.GaloisCohomology.Units.Restriction")}`TauCeti.galoisResUnits`
takes once the inclusion of the subgroup fixing $`\sigma(L)` is unfolded. -/
@[simp]
theorem unitsCoeffMap_coe_smul (g : AbsoluteGaloisGroup L) (x : UnitsCoeff K) :
    unitsCoeffMap K L σ
        ((absoluteGaloisGroupEquivFixingSubgroup K L σ g : AbsoluteGaloisGroup K) • x) =
      g • unitsCoeffMap K L σ x :=
  unitsCoeffMap_smul K L σ g x

/-- The two coefficient identifications of the units are inverse to each other. -/
@[simp]
theorem unitsCoeffMapSymm_unitsCoeffMap (x : UnitsCoeff K) :
    unitsCoeffMapSymm K L σ (unitsCoeffMap K L σ x) = x :=
  Additive.toMul.injective <| Units.ext <| by simp

/-- The two coefficient identifications of the units are inverse to each other. -/
@[simp]
theorem unitsCoeffMap_unitsCoeffMapSymm (y : UnitsCoeff L) :
    unitsCoeffMap K L σ (unitsCoeffMapSymm K L σ y) = y :=
  Additive.toMul.injective <| Units.ext <| by simp

/-- {name}`TauCeti.unitsCoeffMapSymm_unitsCoeffMap` as an equality of additive maps. -/
@[simp]
theorem unitsCoeffMapSymm_comp_unitsCoeffMap :
    (unitsCoeffMapSymm K L σ).comp (unitsCoeffMap K L σ) = AddMonoidHom.id (UnitsCoeff K) :=
  AddMonoidHom.ext (unitsCoeffMapSymm_unitsCoeffMap K L σ)

/-- {name}`TauCeti.unitsCoeffMap_unitsCoeffMapSymm` as an equality of additive maps. -/
@[simp]
theorem unitsCoeffMap_comp_unitsCoeffMapSymm :
    (unitsCoeffMap K L σ).comp (unitsCoeffMapSymm K L σ) = AddMonoidHom.id (UnitsCoeff L) :=
  AddMonoidHom.ext (unitsCoeffMap_unitsCoeffMapSymm K L σ)

/-! ### Interaction with the coefficient operations -/

/-- {name}`unitsCoeffMapSymm` commutes with the {lean}`n`th power map of the Kummer sequence. -/
@[simp]
theorem unitsCoeffMapSymm_unitsCoeffPow (n : ℕ) (y : UnitsCoeff L) :
    unitsCoeffMapSymm K L σ (unitsCoeffPow L n y) = unitsCoeffPow K n (unitsCoeffMapSymm K L σ y) :=
  Additive.toMul.injective <| Units.ext <| by simp

/-- {name}`unitsCoeffMap` commutes with the {lean}`n`th power map of the Kummer sequence. -/
@[simp]
theorem unitsCoeffMap_unitsCoeffPow (n : ℕ) (x : UnitsCoeff K) :
    unitsCoeffMap K L σ (unitsCoeffPow K n x) = unitsCoeffPow L n (unitsCoeffMap K L σ x) :=
  Additive.toMul.injective <| Units.ext <| by simp

/-- {name}`unitsCoeffMapSymm` carries the invariant of $`G_L` attached to $`b \in L^x` to the
invariant of $`\operatorname{Gal}(K^s/\sigma(L))` attached to {lean}`b`. -/
@[simp]
theorem unitsCoeffMapSymm_coe_baseUnitsEquivInvariants (b : Additive Lˣ) :
    unitsCoeffMapSymm K L σ (baseUnitsEquivInvariants L b) =
      embeddedUnitsInvariants K L σ b.toMul :=
  Additive.toMul.injective <| Units.ext <| by simp [separableClosureRingEquiv_algebraMap]

/-- {name}`unitsCoeffMap` carries the invariant of $`\operatorname{Gal}(K^s/\sigma(L))` attached to
$`b \in L^x` to the invariant of $`G_L` attached to {lean}`b`, inverting
{name}`TauCeti.unitsCoeffMapSymm_coe_baseUnitsEquivInvariants`. -/
@[simp]
theorem unitsCoeffMap_coe_embeddedUnitsInvariants (b : Lˣ) :
    unitsCoeffMap K L σ (embeddedUnitsInvariants K L σ b) =
      baseUnitsEquivInvariants L (Additive.ofMul b) :=
  (congrArg (unitsCoeffMap K L σ)
    (unitsCoeffMapSymm_coe_baseUnitsEquivInvariants K L σ (.ofMul b))).symm.trans
    (unitsCoeffMap_unitsCoeffMapSymm K L σ _)

/-- {name}`unitsCoeffMap` carries the invariant of $`G_K` attached to $`a \in K^x` to the invariant
of $`G_L` attached to the image of {lean}`a` in $`L^x`. -/
@[simp]
theorem unitsCoeffMap_coe_baseUnitsEquivInvariants (a : Additive Kˣ) :
    unitsCoeffMap K L σ (baseUnitsEquivInvariants K a) =
      baseUnitsEquivInvariants L (Additive.ofMul (Units.map (algebraMap K L : K →* L) a.toMul)) :=
  Additive.toMul.injective <| Units.ext <| by
    simp [IsScalarTower.algebraMap_apply K L (SeparableClosure L)]

end TauCeti
