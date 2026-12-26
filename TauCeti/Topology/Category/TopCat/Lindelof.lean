/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Compactness.Lindelof
import scripts.DocRoles

set_option doc.verso true

/-!
# Lindelöf colimits in {name}`TopCat`

The corner of a pushout square in {name}`TopCat` is a quotient of the disjoint union of the two
sides opposite the source, and the colimit of a diagram is a quotient of the disjoint union of its
objects. Hence attaching a Lindelöf space to a Lindelöf space gives a Lindelöf space
({forward}`TauCeti.TopCat.lindelofSpace_of_isPushout`), and the colimit of a countable diagram of
Lindelöf spaces is Lindelöf ({forward}`TauCeti.TopCat.lindelofSpace_of_isColimit`).
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti.TopCat

/-- Attaching a Lindelöf space {lean}`B` to a Lindelöf space {lean}`X` gives a Lindelöf space: the
corner of a pushout square in {name}`TopCat` is Lindelöf when the two sides opposite the source are.
-/
theorem lindelofSpace_of_isPushout {A B X P : TopCat.{u}} {g : A ⟶ X} {m : A ⟶ B} {f : X ⟶ P}
    {g₂ : B ⟶ P} (sq : IsPushout g m f g₂) [LindelofSpace X] [LindelofSpace B] :
    LindelofSpace P := by
  refine LindelofSpace.of_continuous_surjective (f := Sum.elim f g₂)
    (f.hom.continuous.sumElim g₂.hom.continuous) fun p ↦ ?_
  obtain ⟨x, rfl⟩ | ⟨b, rfl⟩ := Types.eq_or_eq_of_isPushout ((forget TopCat).map_isPushout sq) p
  exacts [⟨.inl x, rfl⟩, ⟨.inr b, rfl⟩]

/-- The colimit of a countable diagram of Lindelöf spaces in {name}`TopCat` is Lindelöf. -/
theorem lindelofSpace_of_isColimit {J : Type w} [Category.{v} J] [Countable J]
    {F : J ⥤ TopCat.{u}} {c : Cocone F} (hc : IsColimit c) [∀ j, LindelofSpace (F.obj j)] :
    LindelofSpace c.pt :=
  LindelofSpace.of_continuous_surjective (f := fun p : Σ j, F.obj j ↦ c.ι.app p.1 p.2)
    (continuous_sigma fun j ↦ (c.ι.app j).hom.continuous)
    (Concrete.from_union_surjective_of_isColimit F hc)

end TauCeti.TopCat
