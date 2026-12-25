/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.UnitaryCancelling
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Cancellation
import scripts.DocRoles

set_option doc.verso true

/-!
# Boundary nonvanishing for ray class character L-functions

Over an arbitrary number field $`K` and modulus $`\mathfrak{m}` (a
{name (full := TauCeti.GlobalNumberFields.Modulus)}`Modulus` of $`K`), the unitary ideal weights
$`\chi \mapsto`
{name (full := TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight)}`toUnitaryIdealWeight`
of ray class characters satisfy
{name}`TauCeti.LFunctions.IsUnitaryCharacterFamily`: the trivial character's weight is the indicator
of ideals prime to $`\mathfrak{m}` (hence trivial on its good ideals), multiplication of characters
corresponds to pointwise multiplication of weights, and every imaginary norm twist of every
nontrivial character has partial-sum cancellation
({name (full := TauCeti.GlobalNumberFields.RayClassCharacter.hasCancellation_normTwist_toUnitaryIdealWeight)}`RayClassCharacter.hasCancellation_normTwist_toUnitaryIdealWeight`).

Consequently every nontrivial ray class character satisfies
{name}`TauCeti.LFunctions.UnitaryCancelling`, and its continued L-function
({name (full := TauCeti.continuedLFunctionOfWeight)}`continuedLFunctionOfWeight` of the weight
{name (full := TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight)}`toUnitaryIdealWeight`
of $`\chi`) is nonzero on $`\operatorname{Re} s \ge 1` away from $`s = 1`
in the quadratic case $`\chi^2 = 1`.

## Main results

* {forward (full := TauCeti.GlobalNumberFields.RayClassCharacter.isUnitaryCharacterFamily_toUnitaryIdealWeight)}`RayClassCharacter.isUnitaryCharacterFamily_toUnitaryIdealWeight`:
  {name (full := TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight)}`toUnitaryIdealWeight`
  on
  {name (full := TauCeti.GlobalNumberFields.RayClassCharacter)}`RayClassCharacter` $`\mathfrak{m}`
  forms a unitary character family.
* {forward (full := TauCeti.GlobalNumberFields.RayClassCharacter.unitaryCancelling_toUnitaryIdealWeight_iff)}`RayClassCharacter.unitaryCancelling_toUnitaryIdealWeight_iff`:
  {name}`TauCeti.LFunctions.UnitaryCancelling` holds for
  {name (full := TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight)}`toUnitaryIdealWeight`
  of χ if and only if $`\chi \ne 1`.
* {forward (full := TauCeti.GlobalNumberFields.RayClassCharacter.continuedLFunctionOfWeight_toUnitaryIdealWeight_ne_zero)}`RayClassCharacter.continuedLFunctionOfWeight_toUnitaryIdealWeight_ne_zero`:
  for $`\chi \ne 1` and {lean}`∀ s : ℂ, 1 ≤ s.re`,
  the continued L-function
  {name (full := TauCeti.continuedLFunctionOfWeight)}`continuedLFunctionOfWeight` of
  {name (full := TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight)}`toUnitaryIdealWeight`
  of $`\chi` does not vanish at $`s` whenever $`\chi^2 \ne 1` or $`s \ne 1`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §6 and §8.
* H. Davenport, _Multiplicative Number Theory_, Chapter 4.
-/

public section

namespace TauCeti.GlobalNumberFields.RayClassCharacter

open TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- Any imaginary norm twist of {lean}`χ.toUnitaryIdealWeight` has cancellation if and only if
$`\chi \ne 1`. -/
@[simp]
theorem hasCancellation_imaginaryNormTwist_toUnitaryIdealWeight_iff {χ : RayClassCharacter 𝔪}
    (t : ℝ) :
    HasCancellation (imaginaryNormTwist χ.toUnitaryIdealWeight t) ↔ χ ≠ 1 := by
  simp [imaginaryNormTwist_def]

/-- *Ray class characters of any modulus {lean}`𝔪` form a unitary character family.* -/
theorem isUnitaryCharacterFamily_toUnitaryIdealWeight (𝔪 : Modulus K) :
    IsUnitaryCharacterFamily (toUnitaryIdealWeight (𝔪 := 𝔪)) :=
  IsUnitaryCharacterFamily.of_mul
    (by
      rw [val_toUnitaryIdealWeight, toMultiplicativeIdealWeight_one]
      exact MultiplicativeIdealWeight.isTrivialOnGood_ofBadPrimes 𝔪.support.finite_toSet)
    toUnitaryIdealWeight_mul
    (fun hχ t ↦ (hasCancellation_imaginaryNormTwist_toUnitaryIdealWeight_iff t).mpr hχ)

/-- Every nontrivial ray class character's unitary weight satisfies {name}`UnitaryCancelling`. -/
theorem unitaryCancelling_toUnitaryIdealWeight {χ : RayClassCharacter 𝔪} (hχ : χ ≠ 1) :
    UnitaryCancelling χ.toUnitaryIdealWeight :=
  (isUnitaryCharacterFamily_toUnitaryIdealWeight 𝔪).unitaryCancelling hχ

/-- The unitary weight of the trivial ray class character never satisfies {name}`UnitaryCancelling`.
-/
theorem not_unitaryCancelling_toUnitaryIdealWeight_one :
    ¬ UnitaryCancelling (1 : RayClassCharacter 𝔪).toUnitaryIdealWeight :=
  (isUnitaryCharacterFamily_toUnitaryIdealWeight 𝔪).not_unitaryCancelling_one

/-- A ray class character's unitary weight satisfies {name}`UnitaryCancelling` if and only if
$`\chi \ne 1`. -/
@[simp]
theorem unitaryCancelling_toUnitaryIdealWeight_iff {χ : RayClassCharacter 𝔪} :
    UnitaryCancelling χ.toUnitaryIdealWeight ↔ χ ≠ 1 :=
  (isUnitaryCharacterFamily_toUnitaryIdealWeight 𝔪).unitaryCancelling_iff

/-- *Boundary nonvanishing for the continued L-function of a nontrivial ray class character* on
$`\operatorname{Re} s \ge 1`, away from $`s = 1` in the quadratic case $`\chi^2 = 1`. -/
theorem continuedLFunctionOfWeight_toUnitaryIdealWeight_ne_zero {χ : RayClassCharacter 𝔪}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) (hquad : χ ^ 2 ≠ 1 ∨ s ≠ 1) :
    continuedLFunctionOfWeight χ.toUnitaryIdealWeight s ≠ 0 :=
  (isUnitaryCharacterFamily_toUnitaryIdealWeight 𝔪).continuedLFunctionOfWeight_ne_zero hχ hs hquad

end TauCeti.GlobalNumberFields.RayClassCharacter
