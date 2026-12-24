/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Bind
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of multisets

The image of a product {forward_lean}`s ×ˢ t` of multisets under a product map
{forward_lean}`Prod.map f g` is the product of the images ({forward}`Multiset.prodMap_map_product`),
the multiset form of {name (scope := "Mathlib.Data.Finset.Prod")}`Finset.prodMap_map_product`.
-/

public section

namespace Multiset

/-- The image of {lean}`s ×ˢ t` under {lean}`Prod.map f g` is the product of the images of {lean}`s`
and {lean}`t`. -/
theorem prodMap_map_product {α β γ δ : Type*} (f : α → γ) (g : β → δ) (s : Multiset α)
    (t : Multiset β) : (s ×ˢ t).map (Prod.map f g) = s.map f ×ˢ t.map g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

end Multiset
