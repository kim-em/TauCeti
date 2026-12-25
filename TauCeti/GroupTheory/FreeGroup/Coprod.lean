/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import TauCeti.GroupTheory.FreeGroup.Primitive
import scripts.DocRoles

set_option doc.verso true

/-!
# Free products of free groups

The free product $`G * H` of two free groups is free: free bases $`b` of $`G` and $`b'` of $`H` give
the free basis {forward}`FreeGroupBasis.coprod` of $`G * H` built from $`b` and $`b'`, indexed by
the disjoint union of their index types, whose elements are the images of the basis elements of the
two factors. This is the binary analogue of
Mathlib's {name (scope := "Mathlib.GroupTheory.CoprodI")}`Monoid.CoprodI.FreeGroupBasis.coprodI` for
the indexed free product {name (scope := "Mathlib.GroupTheory.CoprodI")}`Monoid.CoprodI`.

## Main definitions

* {forward}`FreeGroupBasis.coprod`: the free basis of $`G * H` given by free bases of $`G` and $`H`.

## Main results

* {forward}`FreeGroupBasis.coprod_apply_inl`, {forward}`FreeGroupBasis.coprod_apply_inr`: its
  elements.
* {forward}`FreeGroupBasis.coprod_repr_inl`, {forward}`FreeGroupBasis.coprod_repr_inr`: the
  coordinates in it of the elements of the two factors.
* The instance {name}`IsFreeGroup` $`(G * H)` for free groups $`G` and $`H`.
* {forward}`Monoid.Coprod.isPrimitive_inl`, {forward}`Monoid.Coprod.isPrimitive_inr`: a primitive
  element of a free group stays primitive in its free product with any free group.
-/

public section

open Monoid Coprod

namespace FreeGroupBasis

variable {ι ι' G H : Type*} [Group G] [Group H]

/-- The free basis of the free product $`G * H` indexed by $`\iota \oplus \iota'`, given by free
bases of {lean}`G` indexed by {lean}`ι` and of {lean}`H` indexed by {lean}`ι'`; the binary analogue
of {name (scope := "Mathlib.GroupTheory.CoprodI")}`Monoid.CoprodI.FreeGroupBasis.coprodI`. -/
def coprod (b : FreeGroupBasis ι G) (b' : FreeGroupBasis ι' H) :
    FreeGroupBasis (ι ⊕ ι') (G ∗ H) :=
  .ofRepr <| MonoidHom.toMulEquiv
    (Coprod.lift ((FreeGroup.map Sum.inl).comp b.repr.toMonoidHom)
      ((FreeGroup.map Sum.inr).comp b'.repr.toMonoidHom))
    (FreeGroup.lift (Sum.elim (inl ∘ b) (inr ∘ b')))
    (hom_ext (b.ext_hom _ _ fun i ↦ by simp) (b'.ext_hom _ _ fun i ↦ by simp))
    (FreeGroup.ext_hom _ _ (by rintro (i | i) <;> simp))

@[simp]
theorem coprod_apply_inl (b : FreeGroupBasis ι G) (b' : FreeGroupBasis ι' H) (i : ι) :
    b.coprod b' (.inl i) = inl (b i) :=
  -- `b.coprod b' j` is by definition the image of `FreeGroup.of j` under the inverse isomorphism.
  FreeGroup.lift_apply_of (f := Sum.elim (inl ∘ b) (inr ∘ b')) (x := .inl i)

@[simp]
theorem coprod_apply_inr (b : FreeGroupBasis ι G) (b' : FreeGroupBasis ι' H) (i : ι') :
    b.coprod b' (.inr i) = inr (b' i) :=
  FreeGroup.lift_apply_of (f := Sum.elim (inl ∘ b) (inr ∘ b')) (x := .inr i)

/-- The coordinates of an element of {lean}`G` in the free basis {lean}`b.coprod b'` of $`G * H` are
its coordinates in {lean}`b`, with the indices sent into the left summand. -/
@[simp]
theorem coprod_repr_inl (b : FreeGroupBasis ι G) (b' : FreeGroupBasis ι' H) (x : G) :
    (b.coprod b').repr (inl x) = FreeGroup.map Sum.inl (b.repr x) := by
  simp [coprod]

/-- The coordinates of an element of {lean}`H` in the free basis {lean}`b.coprod b'` of $`G * H` are
its coordinates in {lean}`b'`, with the indices sent into the right summand. -/
@[simp]
theorem coprod_repr_inr (b : FreeGroupBasis ι G) (b' : FreeGroupBasis ι' H) (y : H) :
    (b.coprod b').repr (inr y) = FreeGroup.map Sum.inr (b'.repr y) := by
  simp [coprod]

end FreeGroupBasis

namespace Monoid.Coprod

variable {G H : Type*} [Group G] [Group H]

/-- The free product of two free groups is free. -/
instance [IsFreeGroup G] [IsFreeGroup H] : IsFreeGroup (G ∗ H) :=
  ((IsFreeGroup.basis G).coprod (IsFreeGroup.basis H)).isFreeGroup

/-- A primitive element of {lean}`G`, an element of some free basis of {lean}`G`, is primitive in
$`G * H` for every free group {lean}`H`. -/
theorem isPrimitive_inl [IsFreeGroup H] {x : G} (hx : Group.IsPrimitive x) :
    Group.IsPrimitive (inl x : G ∗ H) := by
  obtain ⟨ι, b, i, rfl⟩ := Group.isPrimitive_iff.1 hx
  simpa using (b.coprod (IsFreeGroup.basis H)).isPrimitive (.inl i)

/-- A primitive element of {lean}`H`, an element of some free basis of {lean}`H`, is primitive in
$`G * H` for every free group {lean}`G`. -/
theorem isPrimitive_inr [IsFreeGroup G] {x : H} (hx : Group.IsPrimitive x) :
    Group.IsPrimitive (inr x : G ∗ H) := by
  obtain ⟨ι, b, i, rfl⟩ := Group.isPrimitive_iff.1 hx
  simpa using ((IsFreeGroup.basis G).coprod b).isPrimitive (.inr i)

end Monoid.Coprod
