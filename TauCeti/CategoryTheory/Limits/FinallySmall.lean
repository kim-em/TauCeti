/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.FinallySmall
import scripts.DocRoles

set_option doc.verso true

/-!
# Initial smallness of categories of elements

This file records that initial smallness of the category of elements $`\operatorname{Elements}(G)`
of a functor $`G` from $`C` to $`\operatorname{Type}\ w'` is invariant under natural isomorphism
({forward (full := CategoryTheory.initiallySmall_elements_of_iso)}`initiallySmall_elements_of_iso`).
-/

public section

universe w w'

namespace CategoryTheory

/-- If $`G_1 \cong G_2` is a natural isomorphism of functors to types, then {lean}`G₁.Elements`
inherits {name}`InitiallySmall` from {lean}`G₂.Elements`. -/
lemma initiallySmall_elements_of_iso {C : Type*} [Category* C] {G₁ G₂ : C ⥤ Type w'}
    (e : G₁ ≅ G₂) [InitiallySmall.{w} G₂.Elements] :
    InitiallySmall.{w} G₁.Elements :=
  let eqv : G₁.Elements ≌ G₂.Elements := Cat.equivOfIso (Functor.elementsFunctor.mapIso e)
  initiallySmall_of_initial_of_initiallySmall eqv.inverse

end CategoryTheory
