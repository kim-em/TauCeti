/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Group structures on families indexed by a sum type

A family {forward_lean}`Sum.elim G₁ G₂` indexed by $`\alpha \oplus \beta` takes the value $`G_1 a`
at {forward_lean}`Sum.inl a` and $`G_2 b` at {forward_lean}`Sum.inr b`. When $`G_1` and $`G_2` are
families of groups, each value of {forward_lean}`Sum.elim G₁ G₂` is a group
({forward}`Sum.instGroupElim`). This is the family of isotropy groups of a product of implicit
atlases, in the sense of Pardon.
-/

public section

namespace Sum

universe u

variable {α β : Type*} {G₁ : α → Type u} {G₂ : β → Type u}

/-- The family {lean}`Sum.elim G₁ G₂` indexed by $`\alpha \oplus \beta` is a family of groups when
{lean}`G₁` and {lean}`G₂` are. -/
instance instGroupElim [∀ a, Group (G₁ a)] [∀ b, Group (G₂ b)] :
    ∀ i : α ⊕ β, Group (Sum.elim G₁ G₂ i)
  | .inl a => inferInstanceAs (Group (G₁ a))
  | .inr b => inferInstanceAs (Group (G₂ b))

end Sum
