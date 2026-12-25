/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Of.Surjective
public import TauCeti.LinearAlgebra.CliffordAlgebra.CartanDieudonne
public import TauCeti.LinearAlgebra.CliffordAlgebra.Pin.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The Pin double cover as a group extension

For a positive-dimensional finite nondegenerate quadratic space over a field in which $`2` is
invertible, the kernel equivalence from {module}`TauCeti.LinearAlgebra.CliffordAlgebra.Pin.Kernel`
and any proof that the action is surjective package the Pin double cover as a
{name}`GroupExtension`; in particular, the action is surjective over a separably closed field.

## Main definitions and results

* {forward}`CliffordAlgebra.pinDoubleCoverOfSurjective` packages any surjective Pin action as a
  group extension.
* {forward}`CliffordAlgebra.pinDoubleCover` packages
  $`1 \to \operatorname{ZMod}(2) \to \operatorname{Pin}(Q) \to O(Q) \to 1` as a group extension.
* {forward}`CliffordAlgebra.pinDoubleCoverOfSurjective_inl_ofAdd_one` and
  {forward}`CliffordAlgebra.pinDoubleCoverOfSurjective_rightHom` characterize the generic
  extension.
* {forward}`CliffordAlgebra.pinDoubleCover_inl_ofAdd_one` and
  {forward}`CliffordAlgebra.pinDoubleCover_rightHom` characterize the separably closed case.

## References

This supplies the Pin short exact sequence over a separably closed field. See H. B. Lawson and
M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I §2. The API and proof structure are adapted from
{module -checked}`TauCeti.LinearAlgebra.CliffordAlgebra.Spin.DoubleCover`.
-/

public section


namespace CliffordAlgebra

open TauCeti

universe u v

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
  [FiniteDimensional K V] [Invertible (2 : K)]

/-- A surjective Pin action on a positive-dimensional nondegenerate quadratic space over a field in
which $`2` is invertible is the group extension
$`1 \to \operatorname{ZMod}(2) \to \operatorname{Pin}(Q) \to O(Q) \to 1`. -/
noncomputable def pinDoubleCoverOfSurjective
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsurj : Function.Surjective (pinToOrthogonal Q)) :
    GroupExtension (Multiplicative (ZMod 2)) (pinGroup Q)
      (QuadraticMap.orthogonalGroup Q) :=
  GroupExtension.ofMulEquivKer hsurj (zmodTwoMulEquivKerPinToOrthogonal Q hQ)

/-- The inclusion in a Pin double cover built from a surjectivity proof sends the generator to
the scalar $`-1`. -/
@[simp]
theorem pinDoubleCoverOfSurjective_inl_ofAdd_one
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsurj : Function.Surjective (pinToOrthogonal Q)) :
    (pinDoubleCoverOfSurjective Q hQ hsurj).inl (Multiplicative.ofAdd 1) =
      spinToPin Q (spinGroup.negOne Q hQ.ne_zero) := by
  rw [pinDoubleCoverOfSurjective, GroupExtension.ofMulEquivKer_inl,
    MonoidHom.comp_apply]
  exact congrArg Subtype.val (zmodTwoMulEquivKerPinToOrthogonal_apply_ofAdd_one Q hQ)

/-- The projection in a Pin double cover built from a surjectivity proof is the Pin action. -/
@[simp]
theorem pinDoubleCoverOfSurjective_rightHom
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsurj : Function.Surjective (pinToOrthogonal Q)) :
    (pinDoubleCoverOfSurjective Q hQ hsurj).rightHom = pinToOrthogonal Q :=
  GroupExtension.ofMulEquivKer_rightHom _ _

/-- For a positive-dimensional nondegenerate quadratic space over a separably closed field in
which $`2` is invertible, the Pin action is the group extension
$`1 \to \operatorname{ZMod}(2) \to \operatorname{Pin}(Q) \to O(Q) \to 1`. -/
noncomputable def pinDoubleCover [IsSepClosed K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    GroupExtension (Multiplicative (ZMod 2)) (pinGroup Q)
      (QuadraticMap.orthogonalGroup Q) :=
  pinDoubleCoverOfSurjective Q hQ (pinToOrthogonal_surjective Q hQ)

/-- The separably closed Pin double cover is the generic construction applied to canonical
surjectivity. -/
theorem pinDoubleCover_def [IsSepClosed K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    pinDoubleCover Q hQ =
      pinDoubleCoverOfSurjective Q hQ (pinToOrthogonal_surjective Q hQ) :=
  (rfl)

/-- The inclusion in the separably closed Pin double cover sends the generator to the scalar
$`-1`. -/
@[simp]
theorem pinDoubleCover_inl_ofAdd_one [IsSepClosed K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    (pinDoubleCover Q hQ).inl (Multiplicative.ofAdd 1) =
      spinToPin Q (spinGroup.negOne Q hQ.ne_zero) := by
  rw [pinDoubleCover_def, pinDoubleCoverOfSurjective_inl_ofAdd_one]

/-- The projection in the separably closed Pin double cover is the Pin action. -/
@[simp]
theorem pinDoubleCover_rightHom [IsSepClosed K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    (pinDoubleCover Q hQ).rightHom = pinToOrthogonal Q := by
  rw [pinDoubleCover_def, pinDoubleCoverOfSurjective_rightHom]

end CliffordAlgebra
