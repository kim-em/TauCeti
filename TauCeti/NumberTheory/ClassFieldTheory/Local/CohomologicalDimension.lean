/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.DegreeThree
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import scripts.DocRoles

set_option doc.verso true

/-!
# The third cohomology of the units of a local field

For a nonarchimedean local field $`K` with absolute Galois group $`G_K`, this file proves

```
H³(G_K, (Kˢ)ˣ) = 0
```

on Mathlib's continuous cohomology of the coefficient object
{name}`TauCeti.ClassFieldTheory.unitsRep` of $`K`
({forward}`TauCeti.ClassFieldTheory.subsingleton_h3_unitsRep`). The units formation of $`K` is a
class formation ({name}`TauCeti.ClassFieldTheory.localClassFormation`), so the continuous third
cohomology of its module vanishes by Tate's theorem on every finite layer and the finite-quotient
colimit ({name}`TauCeti.ClassFieldTheory.ClassFormation.subsingleton_continuousCohomology_three`).
The module of the units formation is $`(K^s)^x` over $`\operatorname{Gal}(K^s/K)`, while
$`\operatorname{unitsRep}(K)` is the same group over $`G_K`, on which it acts through the
restriction isomorphism {name}`TauCeti.absoluteGaloisGroupRestrictEquiv`, a topological group
isomorphism $`G_K \simeq_{t*} \operatorname{Gal}(K^s/K)`; the two continuous
cohomologies are compared along that isomorphism.

This vanishing is one input of the cohomological dimension $`cd_{\mathcal{l}} G_K = 2` of a finite
extension of $`\mathbb{Q}_p`. For a finite extension $`L/K`, the Kummer sequence
$`1 \to \mu_{\mathcal{l}} \to (L^s)^x \to (L^s)^x \to 1` and the vanishing of $`H^3(G_L, (L^s)^x)`
identify $`H^3(G_L, \mu_{\mathcal{l}})` with the cokernel of the $`\mathcal{l}`-th power map on
$`H^2(G_L, (L^s)^x)`; that cokernel vanishes by the second input, the invariant isomorphism
$`\operatorname{Br}(L) \cong \mathbb{Q}/\mathbb{Z}`, which makes $`H^2(G_L, (L^s)^x)` divisible.

## Main results

* {forward}`TauCeti.ClassFieldTheory.subsingleton_h3_unitsRep`: $`H^3(G_K, (K^s)^x) = 0`.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. II, §5.3.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (7.1.8).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open CategoryTheory ContCohomology

variable (K : Type) [Field K]

attribute [local instance] TopRep.distribMulAction

/-- The coefficient dictionary from the module of the units formation, over
$`\operatorname{Gal}(K^s/K)`, to {lean}`unitsRep K`, over $`G_K`: both are
{lean}`TauCeti.UnitsCoeff K`. -/
private def unitsFormationToUnitsRep :
    (unitsFormation K).module.V ≃ₗ[ℤ] (galRepOfModule ℤ K (UnitsCoeff K)).V :=
  ((unitsCoeffEquivUnitsFormation K).symm.trans
    (galRepOfModuleEquiv ℤ K (UnitsCoeff K))).toIntLinearEquiv

/-- The dictionary sends the image of {lean}`y : UnitsCoeff K` in the units formation to its image
in {lean}`unitsRep K`. -/
private theorem unitsFormationToUnitsRep_unitsCoeffEquivUnitsFormation (y : UnitsCoeff K) :
    unitsFormationToUnitsRep K (unitsCoeffEquivUnitsFormation K y) =
      galRepOfModuleEquiv ℤ K (UnitsCoeff K) y := by
  rw [unitsFormationToUnitsRep, AddEquiv.coe_toIntLinearEquiv, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply]

/-- The dictionary is equivariant along the restriction isomorphism
$`G_K \simeq \operatorname{Gal}(K^s/K)`. -/
private theorem unitsFormationToUnitsRep_smul (g : Field.absoluteGaloisGroup K)
    (x : (unitsFormation K).module.V) :
    unitsFormationToUnitsRep K (absoluteGaloisGroupRestrictEquiv K g • x) =
      g • unitsFormationToUnitsRep K x := by
  obtain ⟨y, rfl⟩ := (unitsCoeffEquivUnitsFormation K).surjective x
  rw [TopRep.distribMulAction_smul, TopRep.distribMulAction_smul, ← Formation.toRep_ρ_apply,
    ← unitsCoeffEquivUnitsFormation_smul, unitsFormationToUnitsRep_unitsCoeffEquivUnitsFormation,
    unitsFormationToUnitsRep_unitsCoeffEquivUnitsFormation, galRepOfModuleEquiv_smul]

/-- *Vanishing transfers from the units formation to {lean}`unitsRep K`*, along the restriction
isomorphism $`G_K \simeq_{\mathrm{t}*} \operatorname{Gal}(K^s/K)` and the coefficient dictionary. -/
private theorem subsingleton_continuousCohomology_unitsRep (n : ℕ)
    [Subsingleton (continuousCohomology n (unitsFormation K).module)] :
    Subsingleton (continuousCohomology n (unitsRep K)) := by
  have := (unitsFormation K).smooth.discreteTopology
  have := (unitsFormation K).smooth.continuousSMul
  have : Subsingleton (continuousCohomology n
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (unitsFormation K).module.V)) :=
    (ofDiscreteModuleRestrictScalarsIntEquiv (unitsFormation K).module n).injective.subsingleton
  have :=
    ContinuousCohomology.subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv
      (absoluteGaloisGroupRestrictEquiv K) (unitsFormationToUnitsRep K)
      (unitsFormationToUnitsRep_smul K) n
  rw [unitsRep]
  exact (ofDiscreteModuleRestrictScalarsIntEquiv
    (galRepOfModule ℤ K (UnitsCoeff K)) n).symm.injective.subsingleton

/-- *$`H^3(G_K, (K^s)^x) = 0`* for a nonarchimedean local field {lean}`K`: the units formation of
{lean}`K` is a class formation, whose continuous third cohomology vanishes by Tate's theorem on
every finite layer,
$`\hat{H}^3(\operatorname{Gal}(L/K), L^\times) \cong \hat{H}^1(\operatorname{Gal}(L/K), \mathbb{Z}) = 0`,
and the finite-quotient colimit. -/
theorem subsingleton_h3_unitsRep [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    Subsingleton (continuousCohomology 3 (unitsRep K)) :=
  have := (localClassFormation K).subsingleton_continuousCohomology_three
  subsingleton_continuousCohomology_unitsRep K 3

end TauCeti.ClassFieldTheory
