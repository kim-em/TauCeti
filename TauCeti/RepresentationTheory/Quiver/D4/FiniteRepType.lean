/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.D4.EulerForm
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Correspondence
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`D_4` quiver has finite representation type

The Tits form of the $`D_4` quiver is positive definite ({name}`TauCeti.Quiver.D4.titsForm_posDef`),
so the Gabriel correspondence identifies its finite-dimensional indecomposable representations up to
isomorphism with the twelve positive roots counted by {name}`TauCeti.Quiver.D4.card_positiveRoots`.

Neither result classifies the indecomposables of $`D_4`. Positive definiteness alone gives finite
representation type, through {name}`TauCeti.isFiniteRepType_of_titsForm_posDef`, and the count is
the number of positive roots of the Tits form, through
{name}`TauCeti.card_skeleton_indecomposable_eq_card_positiveRoots`; that number is computed from the
form itself. This is in contrast with
{name (scope := "TauCeti.RepresentationTheory.Quiver.Kronecker.FiniteRepType")}`TauCeti.isFiniteRepType_kronecker`,
which reads the finite representation type of $`A_2` off the list of its three indecomposables in
{name (scope := "TauCeti.RepresentationTheory.Quiver.Kronecker.Indecomposable")}`TauCeti.card_skeleton_indecomposable_kronecker`.

## Main results

* {forward}`TauCeti.isFiniteRepType_d4`: *the $`D_4` quiver has finite representation type over
  every field.*
* {forward}`TauCeti.card_skeleton_indecomposable_d4`: it has exactly twelve finite-dimensional
  indecomposable representations up to isomorphism.

## References

The twelve indecomposables of $`D_4` are the standard worked example of the affirming half of
Gabriel's theorem. See Assem--Simson--Skowroński, *Elements of the Representation Theory of
Associative Algebras* I, Ch. VII.
-/

public section

namespace TauCeti

open CategoryTheory

universe u x

/-- *The $`D_4` quiver has finite representation type over every field.* Its Tits form is positive
definite, so {name}`TauCeti.isFiniteRepType_of_titsForm_posDef` bounds the isomorphism classes of
its finite-dimensional indecomposables by the roots of that form. -/
theorem isFiniteRepType_d4 (k : Type u) [Field k] :
    IsFiniteRepType.{u, 0, 1, max 1 x} k Quiver.D4 :=
  isFiniteRepType_of_titsForm_posDef Quiver.D4.titsForm_posDef

/-- *The $`D_4` quiver has exactly twelve finite-dimensional indecomposable representations up
to isomorphism*, one for each positive root of its Tits form. -/
theorem card_skeleton_indecomposable_d4 (k : Type u) [Field k] :
    Nat.card (Skeleton (ObjectProperty.FullSubcategory
      (fun M : QuiverRep.{u, 0, 1, max u 1 x} k Quiver.D4 ↦
        IsFinDim k Quiver.D4 M ∧ Indecomposable M))) = 12 :=
  (card_skeleton_indecomposable_eq_card_positiveRoots
    Quiver.D4.titsForm_posDef).trans Quiver.D4.card_positiveRoots

end TauCeti
