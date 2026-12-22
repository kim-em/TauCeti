/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyOfFiniteType.OpenImmersion
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms of adic spaces locally of finite type: basic definition

A morphism $`f : X \longrightarrow Y` of adic spaces is _locally of finite type_ (Huber 1996,
Definition 1.2.1(iii); Huber 1994, §3, p. 535; Wedhorn, Definitions 8.42 and 8.48) when the
underlying morphism of pre-adic spaces of $`f` is locally of finite type on
{forward_lean (ns := TauCeti.AdicSpace.LocallyOfFiniteType)}`PreAdicSpace`. This module defines
{forward}`TauCeti.AdicSpace.LocallyOfFiniteType` and establishes its basic closure properties
(identities, isomorphism invariance, open immersions, and empty sources); chart refinement,
composition, cancellation, and affinoid comparisons are developed in
{module -checked}`TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.FiniteType.Chart`.

## Main results

* {forward}`TauCeti.AdicSpace.LocallyOfFiniteType`,
  {forward (full := TauCeti.AdicSpace.locallyOfFiniteType_iff)}`locallyOfFiniteType_iff`,
  {forward (full := TauCeti.AdicSpace.locallyOfFiniteType_iff_chartLocally)}`locallyOfFiniteType_iff_chartLocally`.
* {forward (full := TauCeti.AdicSpace.LocallyOfFiniteType.containsIdentities)}`LocallyOfFiniteType.containsIdentities`,
  {forward (full := TauCeti.AdicSpace.LocallyOfFiniteType.respectsIso)}`LocallyOfFiniteType.respectsIso`,
  {forward (full := TauCeti.AdicSpace.LocallyOfFiniteType.of_isOpenImmersion)}`LocallyOfFiniteType.of_isOpenImmersion`,
  {forward (full := TauCeti.AdicSpace.LocallyOfFiniteType.of_isEmpty)}`LocallyOfFiniteType.of_isEmpty`.

## References

* R. Huber, _A generalization of formal schemes and rigid analytic varieties_, Math. Z. 217
  (1994), §3, p. 535; _Étale cohomology_ (1996), Definition 1.2.1(iii).
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Definitions 8.42 and 8.48.
-/

public section

open CategoryTheory

namespace TauCeti.AdicSpace

open PreAdicSpace

universe u

/-- *Morphisms locally of finite type* (Huber 1996, Definition 1.2.1(iii); Huber 1994, §3, p. 535;
Wedhorn, Definitions 8.42 and 8.48): {lean}`fun (f : X ⟶ Y) => f.hom` is locally of finite type on
{name}`PreAdicSpace`. -/
def LocallyOfFiniteType : MorphismProperty AdicSpace.{u} := fun _ _ f ↦
  PreAdicSpace.LocallyOfFiniteType f.hom

variable {X Y : AdicSpace.{u}}

/-- Unfolding lemma for {name}`TauCeti.AdicSpace.LocallyOfFiniteType` in terms of
{name}`TauCeti.PreAdicSpace.LocallyOfFiniteType`. -/
theorem locallyOfFiniteType_iff (f : X ⟶ Y) :
    LocallyOfFiniteType f ↔ PreAdicSpace.LocallyOfFiniteType f.hom := Iff.rfl

/-- Unfolding lemma for {name}`TauCeti.AdicSpace.LocallyOfFiniteType` in terms of
{name}`TauCeti.PreAdicSpace.chartLocally`. -/
theorem locallyOfFiniteType_iff_chartLocally (f : X ⟶ Y) :
    LocallyOfFiniteType f ↔ chartLocally (fun φ ↦ φ.IsTopologicallyFiniteType) f.hom :=
  PreAdicSpace.locallyOfFiniteType_iff f.hom

/-- *Identities on adic spaces are locally of finite type.* -/
instance LocallyOfFiniteType.containsIdentities :
    LocallyOfFiniteType.{u}.ContainsIdentities where id_mem X := locallyOfFiniteType_id X.property

/-- *Being locally of finite type is invariant under isomorphisms.* -/
instance LocallyOfFiniteType.respectsIso :
    MorphismProperty.RespectsIso (@LocallyOfFiniteType.{u}) :=
  .inverseImage (@PreAdicSpace.LocallyOfFiniteType.{u}) (ObjectProperty.ι PreAdicSpace.isAdic)

/-- *Open immersions of adic spaces are locally of finite type.* -/
theorem LocallyOfFiniteType.of_isOpenImmersion (f : X ⟶ Y)
    [PreAdicSpace.IsOpenImmersion f.hom] : LocallyOfFiniteType f :=
  locallyOfFiniteType_of_isOpenImmersion f.hom X.property

/-- *Every morphism out of an empty adic space is locally of finite type.* -/
theorem LocallyOfFiniteType.of_isEmpty (f : X ⟶ Y) [IsEmpty X.obj] : LocallyOfFiniteType f :=
  (locallyOfFiniteType_iff_chartLocally f).mpr <| (chartLocally_iff _).mpr fun x ↦ isEmptyElim x

end TauCeti.AdicSpace
