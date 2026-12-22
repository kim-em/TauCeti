/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.StandardCarrier.SpecialIsogeny
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.CharacterMap
public import TauCeti.LinearAlgebra.RootSystem.Isogeny.Special
import scripts.DocRoles

set_option doc.verso true

/-!
# Character pullback of the rank-two symplectic special isogeny

The special isogeny of the rank-two standard carrier sends fundamental-weight torus parameters
$`(s_0, s_1)` in type-C numbering to $`(s_1, s_0^2)`. To read the same carrier in Bourbaki type-B₂
numbering, both the simple nodes and the fundamental-weight coordinates must be swapped. The
resulting torus parameters transform as $`(s_0, s_1) \mapsto (s_1^2, s_0)`, whose character pullback
is exactly {forward_lean (ns := TauCeti.SpStd)}`DynkinType.b2SpecialIsogeny.weightMap`, not its
transpose.

These identities compare the independently constructed matrix-of-minors endomorphism with the
integral root-datum map. They retain the actual torus parametrization used for this comparison.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 10, Theorem 28.
* R. W. Carter, _Simple Groups of Lie Type_, §§12.3 and 13.4.

The matrix endomorphism and its point-group transport are those of
{name}`Matrix.symplecticSpecialIsogeny` and
{name (full := TauCeti.SpStd.specialIsogeny)}`SpStd.specialIsogeny`.
-/

public section

namespace TauCeti.SpStd

open _root_.Matrix

universe v

variable (A : Type v) [CommRing A]

/-- In type-C fundamental-weight coordinates the special isogeny sends $`(s_0, s_1)` to
$`(s_1, s_0^2)`. -/
@[simp]
theorem specialIsogeny_weightTorusPoints [CharP A 2] (s : Fin 2 → Aˣ) :
    specialIsogeny A (weightTorusPoints 1 A s) =
      weightTorusPoints 1 A ![s 1, s 0 ^ 2] := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_specialIsogeny, coe_weightTorusPoints, coe_weightTorusPoints,
    UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
    UniversalEnvelopingAlgebra.kostantTorusMatrix_apply]
  rw [Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.GeneralLinearGroup.coe_diagonal_apply,
      symplecticSpecialIsogeny_diagonal]
  apply congrArg diagonal
  have hfin : (⇑(finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm) =
      ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] := by decide
  simp only [basisWeight_apply, hfin]
  funext i
  fin_cases i <;>
    simp [DynkinType.TypeC.weight_apply,
      torusCharacter_def, Fin.prod_univ_two, pow_two, mul_comm, mul_assoc]

/-- The weight torus of the rank-two symplectic carrier in type-B₂ fundamental-weight
coordinates. The swap is the B₂-to-C₂ node adapter. -/
noncomputable def b2WeightTorusPoints :
    (Fin 2 → Aˣ) →* points 1 A :=
  (weightTorusPoints 1 A).comp (MonoidHom.pi fun i =>
    Pi.evalMonoidHom (fun _ : Fin 2 => Aˣ) (Equiv.swap 0 1 i))

/-- Type-B₂ torus parameters become swapped type-C fundamental-weight parameters.
This is not a simp lemma: retaining the type-B₂ torus lets its action formulas apply. -/
theorem b2WeightTorusPoints_apply (s : Fin 2 → Aˣ) :
    b2WeightTorusPoints A s = weightTorusPoints 1 A ![s 1, s 0] := by
  rw [b2WeightTorusPoints, MonoidHom.comp_apply]
  congr 1
  ext i
  fin_cases i <;> simp

/-- In type-B₂ fundamental-weight coordinates the special isogeny sends $`(s_0, s_1)` to
$`(s_1^2, s_0)`. -/
@[simp]
theorem specialIsogeny_b2WeightTorusPoints [CharP A 2] (s : Fin 2 → Aˣ) :
    specialIsogeny A (b2WeightTorusPoints A s) =
      b2WeightTorusPoints A ![s 1 ^ 2, s 0] := by
  simp only [b2WeightTorusPoints_apply, specialIsogeny_weightTorusPoints,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The character pullback of the represented special isogeny, in type-B₂ numbering, is the
weight map of the native special root-datum isogeny. -/
theorem isCharacterMap_specialIsogeny [CharP A 2] :
    IsCharacterMap (b2WeightTorusPoints A) (specialIsogeny A)
      DynkinType.b2SpecialIsogeny.weightMap := by
  rw [isCharacterMap_iff]
  intro s
  rw [specialIsogeny_b2WeightTorusPoints]
  congr 1
  ext i
  fin_cases i <;>
    simp [torusPointMap_apply, DynkinType.b2SpecialIsogeny_weightMap,
      DynkinType.b2SpecialIsogenyMatrix_def, torusCharacter_def, Fin.prod_univ_two]

end TauCeti.SpStd
