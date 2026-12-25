/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Arithmetic
public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar
import scripts.DocRoles

set_option doc.verso true

/-!
# Haar measures on $`(\Phi \to \mathbb{C})^x` and on $`(\mathbb{C}^x)^{\Phi}`

For a finite type $`\Phi`, the units of $`\Phi \to \mathbb{C}` and the family
$`\Phi \to \mathbb{C}^x` are isomorphic topological groups ({name}`ContinuousMulEquiv.piUnits`). The
product ({name (full := MeasureTheory.Measure.pi)}`Measure.pi`) of the multiplicative Haar measures
{name}`TauCeti.complexUnitsMultHaar` of the factors, carried to $`(\Phi \to \mathbb{C})^x`, is a
Haar measure {forward}`TauCeti.unitsPiMultHaar` $`\Phi` there, and
{name}`ContinuousMulEquiv.piUnits` is measure preserving from it to the product measure. Every
left-invariant measure $`\mu` on $`(\Phi \to \mathbb{C})^x` that is finite on compacts is the
multiple of {forward}`TauCeti.unitsPiMultHaar` $`\Phi` by the scalar
{name (full := MeasureTheory.Measure.haarScalarFactor)}`Measure.haarScalarFactor` (Mathlib's
{name (full := MeasureTheory.Measure.isMulLeftInvariant_eq_smul)}`Measure.isMulLeftInvariant_eq_smul`).

## Main definitions

* {forward}`TauCeti.unitsPiMultHaar` $`\Phi`: the product of the Haar measures of the factors,
  carried to $`(\Phi \to \mathbb{C})^x`. It is a Haar measure
  ({forward}`TauCeti.isHaarMeasure_unitsPiMultHaar`).

## Main results

* {forward}`TauCeti.measurePreserving_piUnits`: the measurable equivalence
  {name}`MeasurableEquiv.piUnits` (from {module}`TauCeti.MeasureTheory.Group.Arithmetic`) is measure
  preserving from {forward}`TauCeti.unitsPiMultHaar` $`\Phi` to the product measure, so integrals,
  integrability and almost-everywhere statements transfer along it with Mathlib's
  {name (full := MeasureTheory.MeasurePreserving)}`MeasurePreserving` API.

The gamma integral over $`(\Phi \to \mathbb{C})^x` is computed from this in
{module -checked}`TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar.Gamma`.
-/

public section

open MeasureTheory

namespace TauCeti

variable (Φ : Type*) [Fintype Φ]

/-- The product of the multiplicative Haar measures of the factors of $`(\mathbb{C}^x)^{\Phi}`,
carried to the units of $`\Phi \to \mathbb{C}` along {name}`ContinuousMulEquiv.piUnits`. -/
noncomputable def unitsPiMultHaar : Measure (Φ → ℂ)ˣ :=
  (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar).map
    (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm

theorem unitsPiMultHaar_def : unitsPiMultHaar Φ = (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar).map
    (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm :=
  (rfl)

instance isHaarMeasure_unitsPiMultHaar : (unitsPiMultHaar Φ).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map _ _

/-- The measurable equivalence {lean}`MeasurableEquiv.piUnits : (Φ → ℂ)ˣ ≃ᵐ (Φ → ℂˣ)` carries
{lean}`unitsPiMultHaar Φ` to the product of the multiplicative Haar measures of the factors.
Integrals and integrability transfer along it with Mathlib's
{name}`MeasurePreserving.integral_comp'` and
{name}`MeasurePreserving.integrable_comp_of_integrable`. -/
theorem measurePreserving_piUnits :
    MeasurePreserving (MeasurableEquiv.piUnits (M := fun _ : Φ ↦ ℂ)) (unitsPiMultHaar Φ)
      (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) := by
  have h := (MeasurableEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm.measurePreserving_symm
    (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar)
  rw [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_piUnits_symm] at h
  have e : ⇑(ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm = MulEquiv.piUnits.symm :=
    funext fun y ↦ Units.ext <| funext fun i ↦ by
      rw [ContinuousMulEquiv.val_piUnits_symm_apply, MulEquiv.val_piUnits_symm_apply]
  rw [unitsPiMultHaar_def, e]
  exact h

end TauCeti
