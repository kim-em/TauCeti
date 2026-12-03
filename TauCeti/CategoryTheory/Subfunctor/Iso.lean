/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Images of subfunctors along isomorphisms

The image of a subfunctor along an isomorphism of functors is its preimage along the inverse
isomorphism.
-/

public section

universe w v u

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {P Q : C ⥤ Type w}

/-- The image of a subfunctor along an isomorphism is its preimage along the inverse. -/
lemma image_hom_eq_preimage_inv (G : Subfunctor P) (e : P ≅ Q) :
    G.image e.hom = G.preimage e.inv := by
  ext X y
  refine ⟨?_, fun hy ↦ ⟨e.inv.app X y, hy, by simp⟩⟩
  rintro ⟨z, hz, rfl⟩
  simpa using hz

end CategoryTheory.Subfunctor
