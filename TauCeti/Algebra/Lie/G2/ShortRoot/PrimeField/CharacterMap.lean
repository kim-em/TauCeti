/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.G2.ShortRoot.PrimeField.SpecialIsogeny
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.CharacterMap

set_option doc.verso true

/-!
# Character pullback of the short-root G₂ special isogeny

The signed-minor special isogeny on the characteristic-three short-root carrier pulls characters
back by {lean}`TauCeti.DynkinType.g2SpecialIsogeny.weightMap`. Its torus action
$`(s_0, s_1) \mapsto (s_1, s_0^3)` uses the same fundamental-weight coordinates as the simply
connected root datum, with the short node first. The character matrix is therefore
{lean}`!![0, 3; 1, 0]`, not its transpose.

The comparison uses the torus equation
{name}`TauCeti.G2ShortRoot.PrimeField.specialIsogeny_weightTorusPoints`.
For iterates, including the odd powers defining the Ree Steinberg maps, apply
{name}`TauCeti.IsCharacterMap.pow` to
{forward}`TauCeti.G2ShortRoot.PrimeField.isCharacterMap_specialIsogeny`.
The comparison is on the existing represented carrier; no identification with a canonical
Chevalley–Demazure group is asserted.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 10, Theorem 28.
* R. W. Carter, _Simple Groups of Lie Type_, §§12.3 and 13.4.
-/

public section

namespace TauCeti.G2ShortRoot.PrimeField

noncomputable section

variable (A : Type*) [CommRing A] [Algebra (ZMod 3) A]

/-- The character pullback of the represented special isogeny is the weight map of the
pinned G₂ special root-datum isogeny. This holds over every commutative 𝔽₃-algebra. -/
theorem isCharacterMap_specialIsogeny :
    IsCharacterMap (weightTorusPoints A) (specialIsogeny A)
      DynkinType.g2SpecialIsogeny.weightMap := by
  apply isCharacterMap_iff.mpr
  intro s
  rw [specialIsogeny_weightTorusPoints]
  congr 1
  ext i
  fin_cases i <;>
    simp [torusPointMap_apply, DynkinType.g2SpecialIsogeny_weightMap,
      DynkinType.g2SpecialIsogenyMatrix_def, torusCharacter_def, Fin.prod_univ_two]

end

end TauCeti.G2ShortRoot.PrimeField
