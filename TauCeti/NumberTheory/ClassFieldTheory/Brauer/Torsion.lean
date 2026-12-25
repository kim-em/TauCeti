/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.MuNRep
import scripts.DocRoles

set_option doc.verso true

/-!
# Roots-of-unity cohomology inside the Brauer group

For a field $`F`, this file transports the Kummer-sequence coefficient map

$`H^2(\operatorname{Gal}(F^s/F), \mu_n) \to H^2(\operatorname{Gal}(F^s/F), (F^s)^x)`

to the coefficient objects for {name}`Field.absoluteGaloisGroup` of $`F` used in local class field
theory. The result is a map {forward (full := TauCeti.ClassFieldTheory.h2MuToBr)}`h2MuToBr` from
$`H^2(G_F, \operatorname{muNRep}(n, F))` to the cohomological Brauer group $`\operatorname{Br} F`.
When $`n` is invertible in $`F`, it is injective and its image is exactly the $`n`-torsion of
$`\operatorname{Br} F`.

Thus a local invariant an additive isomorphism
$`\operatorname{Br} F \simeq_{+} \mathbb{Q}/\mathbb{Z}` restricts along
{forward (full := TauCeti.ClassFieldTheory.h2MuToBr)}`h2MuToBr` to an identification of
$`H^2(G_F, \mu_n)` with the $`n`-torsion of $`\mathbb{Q}/\mathbb{Z}`, and hence with
{forward_lean}`ZMod n`.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.h2MuToBr`: the Kummer coefficient map from roots-of-unity
  cohomology to $`\operatorname{Br} F`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.h2MuToBr_injective`: the map is injective when $`n` is
  invertible in $`F`.
* {forward}`TauCeti.ClassFieldTheory.h2MuToBr_range`: its image is then the $`n`-torsion of
  $`\operatorname{Br} F`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (6.2.1).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

universe u

variable (n : ℕ) (F : Type u) [Field F]

/-- *The Kummer coefficient map $`H^2(G_F, \mu_n) \to \operatorname{Br} F`.* It is the
Kummer-sequence coefficient map on the separable-closure model, transported to {lean}`muNRep n F`
and {lean}`unitsRep F`. It is injective when {lean}`n` is invertible in {lean}`F`
({forward}`h2MuToBr_injective`). -/
def h2MuToBr : continuousCohomology 2 (muNRep n F) →+ Br F :=
  let muEquiv :=
    (explicitH2AddEquivContinuousCohomology
      (AbsoluteGaloisGroup F) (KummerCoeff F n)).symm.trans
      (galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n))
  let unitsEquiv :=
    (explicitH2AddEquivContinuousCohomology
      (AbsoluteGaloisGroup F) (UnitsCoeff F)).symm.trans (unitsRepH2Equiv F)
  unitsEquiv.toAddMonoidHom.comp <|
    (h2KummerToUnits F n).hom.toAddMonoidHom.comp muEquiv.symm.toAddMonoidHom

/-- Every class in the image of roots-of-unity cohomology is killed by {lean}`n`. -/
@[simp]
theorem nsmul_h2MuToBr (y : continuousCohomology 2 (muNRep n F)) :
    n • h2MuToBr n F y = 0 := by
  rw [← map_nsmul, ZModModule.char_nsmul_eq_zero, map_zero]

/-- {name}`h2MuToBr` is the inverse coefficient transport to the separable-closure model, followed
by the Kummer-sequence map and the coefficient transport to {lean}`Br F`. -/
theorem h2MuToBr_apply (y : continuousCohomology 2 (muNRep n F)) :
    h2MuToBr n F y =
      unitsRepH2Equiv F
        ((explicitH2AddEquivContinuousCohomology
          (AbsoluteGaloisGroup F) (UnitsCoeff F)).symm
            ((h2KummerToUnits F n).hom
              (explicitH2AddEquivContinuousCohomology
                (AbsoluteGaloisGroup F) (KummerCoeff F n)
                  ((galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n)).symm y)))) := by
  rw [h2MuToBr]
  rfl

/-- On a class in the separable-closure model, {name}`h2MuToBr` is the Kummer-sequence map followed
by the coefficient transport to {lean}`Br F`. -/
theorem h2MuToBr_galRepOfModuleH2Equiv
    (x : H2 (AbsoluteGaloisGroup F) (KummerCoeff F n)) :
    h2MuToBr n F (galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n) x) =
      unitsRepH2Equiv F
        ((explicitH2AddEquivContinuousCohomology
          (AbsoluteGaloisGroup F) (UnitsCoeff F)).symm
            ((h2KummerToUnits F n).hom
              (explicitH2AddEquivContinuousCohomology
                (AbsoluteGaloisGroup F) (KummerCoeff F n) x))) := by
  rw [h2MuToBr_apply, AddEquiv.symm_apply_apply]

/-- On the explicit model, the Kummer-to-Brauer map is induced by the coefficient inclusion. -/
theorem h2MuToBr_galRepOfModuleH2Equiv_eq_explicitCoeff2
    (x : H2 (AbsoluteGaloisGroup F) (KummerCoeff F n)) :
    h2MuToBr n F (galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n) x) =
      unitsRepH2Equiv F
        (explicitCoeff2 _ _ (kummerCoeffInclHom F n) continuous_of_discreteTopology x) := by
  rw [h2MuToBr_galRepOfModuleH2Equiv, h2KummerToUnits_explicitH2AddEquivContinuousCohomology,
    AddEquiv.symm_apply_apply]

/-- *The map from roots-of-unity cohomology into the Brauer group is injective* when {lean}`n` is
invertible in {lean}`F`. -/
theorem h2MuToBr_injective (hn : IsUnit (n : F)) :
    Function.Injective (h2MuToBr n F) := by
  rw [h2MuToBr]
  exact
    ((explicitH2AddEquivContinuousCohomology
      (AbsoluteGaloisGroup F) (UnitsCoeff F)).symm.trans
        (unitsRepH2Equiv F)).injective.comp <|
      (h2KummerToUnits_injective hn).comp <|
        ((explicitH2AddEquivContinuousCohomology
          (AbsoluteGaloisGroup F) (KummerCoeff F n)).symm.trans
            (galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n))).symm.injective

/-- *The image of $`H^2(G_F, \mu_n)` in {lean}`Br F` is the {lean}`n`-torsion*, when {lean}`n` is
invertible in {lean}`F`. -/
theorem h2MuToBr_range (hn : IsUnit (n : F)) (x : Br F) :
    (∃ y, h2MuToBr n F y = x) ↔ n • x = 0 := by
  let muEquiv :=
    (explicitH2AddEquivContinuousCohomology
      (AbsoluteGaloisGroup F) (KummerCoeff F n)).symm.trans
      (galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n))
  let unitsEquiv :=
    (explicitH2AddEquivContinuousCohomology
      (AbsoluteGaloisGroup F) (UnitsCoeff F)).symm.trans (unitsRepH2Equiv F)
  have h_apply (y : continuousCohomology 2 (muNRep n F)) :
      h2MuToBr n F y = unitsEquiv ((h2KummerToUnits F n).hom (muEquiv.symm y)) :=
    h2MuToBr_apply n F y
  constructor
  · rintro ⟨y, hy⟩
    have hz : n • (h2KummerToUnits F n).hom (muEquiv.symm y) = 0 :=
      (h2KummerToUnits_range hn _).mp ⟨muEquiv.symm y, rfl⟩
    rw [← hy, h_apply, ← map_nsmul, hz, map_zero]
  · intro hx
    have hz : n • unitsEquiv.symm x = 0 := by
      rw [← map_nsmul, hx, map_zero]
    obtain ⟨z, hz⟩ := (h2KummerToUnits_range hn (unitsEquiv.symm x)).mpr hz
    refine ⟨muEquiv z, ?_⟩
    rw [h_apply, muEquiv.symm_apply_apply, hz, unitsEquiv.apply_symm_apply]

end TauCeti.ClassFieldTheory
