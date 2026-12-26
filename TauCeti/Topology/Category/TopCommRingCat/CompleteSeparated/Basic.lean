/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Topology.Category.TopCommRingCat
public import Mathlib.Topology.Algebra.UniformRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The category of complete separated topological commutative rings

Wedhorn's structure presheaves take values among _complete separated_ topological rings
(_Adic Spaces_, arXiv:1910.05934v1, §8.1). This file defines the predicate and the full
subcategory of {name}`TopCommRingCat` it cuts out.

A bare topological ring carries no uniformity, so completeness is stated for the canonical group
uniformity {name}`IsTopologicalAddGroup.rightUniformSpace` of the additive topological group.
Nothing is lost against any other compatible choice: {name}`IsUniformAddGroup.rightUniformSpace_eq`
says every uniformity making the ring a uniform additive group with this topology _equals_ the
canonical one, and the introduction and elimination lemmas below package that transfer so consumers
never perform it by hand. Separatedness is stated as {name}`T0Space`, with
{forward (full := TauCeti.TopCommRingCat.IsCompleteSeparated.t2Space)}`IsCompleteSeparated.t2Space`
providing the Hausdorff form the equalizer arguments consume.

The predicate pins that uniformity explicitly, so that it does not depend on what is in scope; the
scoped instances {forward (full := TauCeti.TopCommRingCat.uniformSpace)}`uniformSpace` and
{forward (full := TauCeti.TopCommRingCat.isUniformAddGroup)}`isUniformAddGroup` then make it
ambient, so proofs inside this namespace speak of {name}`CompleteSpace` $`R` directly
instead of opening with a uniformity preamble.

## Main definitions

* {forward}`TauCeti.TopCommRingCat.IsCompleteSeparated`: complete and Hausdorff for the group
  uniformity of the topology.
* {forward}`TauCeti.TopCommRingCat.isCompleteSeparated`: the same, as a named
  {name (full := CategoryTheory.ObjectProperty)}`ObjectProperty`.
* {forward}`TauCeti.TopCommRingCat.uniformSpace` and
  {forward}`TauCeti.TopCommRingCat.isUniformAddGroup`: that group uniformity on every object, as
  scoped instances.
* {forward}`TauCeti.CompleteSeparatedTopCommRingCat`: the full subcategory of {name}`TopCommRingCat`
  on the complete separated objects, with
  {forward (full := TauCeti.CompleteSeparatedTopCommRingCat.of)}`CompleteSeparatedTopCommRingCat.of`
  and element coercion.

## Main results

* {forward}`TauCeti.TopCommRingCat.isCompleteSeparated_of_iff_completeSpace_and_t0Space` and
  {forward}`TauCeti.TopCommRingCat.isCompleteSeparated_of_completeSpace_of_t0Space` : for a ring
  carrying its own compatible uniformity, the predicate is completeness and separatedness for
  that uniformity; the second is the introduction direction in instance form. Applied at a
  completion it gives the canonical witnesses — the family the structure presheaf's values
  come from — as the example below records.
* {forward}`TauCeti.TopCommRingCat.IsCompleteSeparated.t2Space` : separatedness in Hausdorff form.
* {forward}`TauCeti.TopCommRingCat.IsCompleteSeparated.of_isClosedEmbedding` : a closed subobject of
  a complete separated ring is complete separated. Closedness of the range is what supplies
  completeness, and separatedness is inherited along the embedding. Its consumers are the
  {name (full := CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms)}`IsClosedUnderIsomorphisms`
  instance below, which needs no Hausdorffness because an isomorphism is already a closed embedding,
  and the equalizer closure in
  {module -checked}`TauCeti.Topology.Category.TopCommRingCat.CompleteSeparated.Limits`, which is
  where the Hausdorffness input sits.
* The {name}`CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms` instance for
  {forward}`TauCeti.TopCommRingCat.isCompleteSeparated` : the property transfers along isomorphisms,
  an isomorphism being in particular a closed embedding — read off {name}`TopCat.homeoOfIso`.
* {forward}`TauCeti.TopCommRingCat.IsCompleteSeparated.pi` : a product of complete separated objects
  is complete separated. This is the closure half for products; the closure instance it feeds, the
  products that instance supplies to
  {forward (full := TauCeti.CompleteSeparatedTopCommRingCat)}`CompleteSeparatedTopCommRingCat`, and
  their creation by the inclusion
  {forward_lean (ns := TauCeti)}`CategoryTheory.Functor CompleteSeparatedTopCommRingCat TopCommRingCat`
  are in {module -checked}`TauCeti.Topology.Category.TopCommRingCat.CompleteSeparated.Limits`.
-/

public section

universe v u

open CategoryTheory

namespace TauCeti.TopCommRingCat

/-- A topological commutative ring is *complete separated* when it is complete and
Hausdorff for the group uniformity {name}`IsTopologicalAddGroup.rightUniformSpace` of its
topology. This is Wedhorn's standing convention that "complete" includes "Hausdorff"
(_Adic Spaces_, §5.3); separatedness is stated as {name}`T0Space`, with
{forward}`IsCompleteSeparated.t2Space` supplying the Hausdorff form. -/
structure IsCompleteSeparated (R : TopCommRingCat.{u}) : Prop where
  /-- Completeness for the group uniformity of the topology. -/
  completeSpace :
    letI : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R
    CompleteSpace R
  /-- Separatedness; {name}`T0Space` suffices. -/
  t0Space : T0Space R

/-- The group uniformity of the topology, on every object. It is scoped because it is a convention
of this namespace rather than of {name}`TopCommRingCat` at large: it is the uniformity
{name}`IsCompleteSeparated` is stated for, so with it in scope a proof can say
{lean}`CompleteSpace R` without first installing the uniformity by hand. -/
noncomputable scoped instance uniformSpace (R : TopCommRingCat.{u}) : UniformSpace R :=
  IsTopologicalAddGroup.rightUniformSpace R

/-- The group uniformity of {name}`uniformSpace` is a uniformity of additive groups. -/
scoped instance isUniformAddGroup (R : TopCommRingCat.{u}) : IsUniformAddGroup R :=
  isUniformAddGroup_of_addCommGroup

/-- *The predicate for a native uniformity*: a uniform topological ring is complete separated
as a topological ring exactly when it is complete and separated for its own uniformity, since
the group uniformity of its topology equals the given uniformity. -/
@[simp]
theorem isCompleteSeparated_of_iff_completeSpace_and_t0Space (R : Type u) [CommRing R]
    [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R] :
    IsCompleteSeparated (TopCommRingCat.of R) ↔ CompleteSpace R ∧ T0Space R := by
  have hu := IsUniformAddGroup.rightUniformSpace_eq (G := R)
  exact ⟨fun h ↦ ⟨hu ▸ h.completeSpace, h.t0Space⟩, fun h ↦ ⟨by rw [hu]; exact h.1, h.2⟩⟩

/-- *Introduction from a native uniformity*, in instance form: a complete Hausdorff uniform
topological ring is complete separated as a topological ring. This is how completions,
valued rings ({name (scope := "Mathlib.Topology.Algebra.Valued.ValuationTopology")}`Valued`),
and closed subrings enter the subcategory. -/
theorem isCompleteSeparated_of_completeSpace_of_t0Space (R : Type u) [CommRing R] [UniformSpace R]
    [IsTopologicalRing R] [IsUniformAddGroup R] [CompleteSpace R] [T0Space R] :
    IsCompleteSeparated (TopCommRingCat.of R) :=
  (isCompleteSeparated_of_iff_completeSpace_and_t0Space R).mpr ⟨‹_›, ‹_›⟩

-- The canonical witnesses: the completion of any uniform commutative topological ring is a
-- complete separated object — the family the structure presheaf's values come from. This is
-- recorded as an `example` rather than a named theorem because it is the introduction lemma
-- above at the completion instances, which callers can apply directly.
example (B : Type u) [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] :
    IsCompleteSeparated (TopCommRingCat.of (UniformSpace.Completion B)) :=
  isCompleteSeparated_of_completeSpace_of_t0Space _

/-- Separatedness of a complete separated object, in Hausdorff form: for a topological
additive group, {name}`T0Space` upgrades to {name}`T2Space`. -/
theorem IsCompleteSeparated.t2Space {R : TopCommRingCat.{u}} (h : IsCompleteSeparated R) :
    T2Space R := by
  have := h.t0Space
  infer_instance

/-- *A product of complete separated topological rings is complete separated*: the product
carries the product uniformity, for which it is complete and Hausdorff. -/
theorem IsCompleteSeparated.pi {β : Type v} {f : β → TopCommRingCat.{max u v}}
    (hf : ∀ b, IsCompleteSeparated (f b)) :
    IsCompleteSeparated (TopCommRingCat.of (∀ b, f b)) := by
  have := fun b ↦ (hf b).completeSpace
  have := fun b ↦ (hf b).t0Space
  refine ⟨?_, inferInstance⟩
  -- The group uniformity of the product topology is the product of the group uniformities.
  rw [IsUniformAddGroup.rightUniformSpace_eq (u := Pi.uniformSpace _)]
  infer_instance

/-- A closed embedding of topological rings pulls the complete separated property back: a
closed subring of a complete separated ring, with the subspace topology, is complete
separated. -/
theorem IsCompleteSeparated.of_isClosedEmbedding {R S : TopCommRingCat.{u}} (f : R ⟶ S)
    (hf : Topology.IsClosedEmbedding f) (hS : IsCompleteSeparated S) :
    IsCompleteSeparated R := by
  have : T0Space S := hS.t0Space
  refine ⟨?_, hf.toIsEmbedding.t0Space⟩
  have : CompleteSpace S := hS.completeSpace
  -- The range is closed in a complete space, hence complete, and the embedding is uniformly
  -- inducing for the group uniformities, so completeness pulls back along it.
  exact (AddMonoidHom.isUniformInducing_of_isInducing (f := f.val) hf.toIsInducing).completeSpace
    hf.isClosed_range.isComplete

/-- The complete separated objects, as a named {name}`ObjectProperty` — the form the subcategory
and its instance machinery key on. Consumers go through {forward}`isCompleteSeparated_iff` and the
object instances rather than the definition. -/
def isCompleteSeparated : ObjectProperty TopCommRingCat.{u} :=
  IsCompleteSeparated

/-- Membership in the object property is the predicate. -/
@[simp]
theorem isCompleteSeparated_iff (R : TopCommRingCat.{u}) :
    isCompleteSeparated R ↔ IsCompleteSeparated R := (Iff.rfl)

/-- The complete separated property transfers along isomorphisms of topological commutative
rings. -/
instance : (isCompleteSeparated.{u}).IsClosedUnderIsomorphisms where
  -- An isomorphism is in particular a closed embedding: the homeomorphism induced by `e` has
  -- underlying function `e.inv` by `rfl`, through `forget₂`, `mapIso` and `TopCat.homeoOfIso`.
  of_iso e hR :=
    (isCompleteSeparated_iff _).mpr <|
      IsCompleteSeparated.of_isClosedEmbedding e.inv
        (TopCat.homeoOfIso
          ((forget₂ TopCommRingCat.{u} TopCat.{u}).mapIso e)).symm.isClosedEmbedding
        ((isCompleteSeparated_iff _).mp hR)

end TauCeti.TopCommRingCat

open scoped TauCeti.TopCommRingCat

namespace TauCeti

/-- The category of complete separated topological commutative rings: the full subcategory
of {name}`TopCommRingCat` on the objects that are complete and Hausdorff for the group uniformity
of their topology. This is the codomain of the adic structure presheaf. -/
noncomputable abbrev CompleteSeparatedTopCommRingCat : Type (u + 1) :=
  TopCommRingCat.isCompleteSeparated.{u}.FullSubcategory

namespace CompleteSeparatedTopCommRingCat

instance : CoeSort CompleteSeparatedTopCommRingCat.{u} (Type u) :=
  ⟨fun X ↦ X.obj⟩

/-- Build an object of {name}`CompleteSeparatedTopCommRingCat` from a complete Hausdorff uniform
topological ring. -/
noncomputable def of (R : Type u) [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsUniformAddGroup R] [CompleteSpace R] [T0Space R] :
    CompleteSeparatedTopCommRingCat.{u} :=
  ⟨TopCommRingCat.of R, TopCommRingCat.isCompleteSeparated_of_completeSpace_of_t0Space R⟩

@[simp]
theorem of_obj (R : Type u) [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsUniformAddGroup R] [CompleteSpace R] [T0Space R] :
    (of R).obj = TopCommRingCat.of R := (rfl)

instance (X : CompleteSeparatedTopCommRingCat.{u}) : T2Space X.obj :=
  ((TopCommRingCat.isCompleteSeparated_iff _).mp X.property).t2Space

instance (X : CompleteSeparatedTopCommRingCat.{u}) : CompleteSpace X.obj :=
  ((TopCommRingCat.isCompleteSeparated_iff _).mp X.property).completeSpace

end CompleteSeparatedTopCommRingCat

end TauCeti
