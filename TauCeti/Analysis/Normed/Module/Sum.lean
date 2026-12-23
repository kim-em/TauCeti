/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Normed spaces indexed by a sum type

A family {forward_lean}`Sum.elim E₁ E₂` indexed by $`\alpha \oplus \beta` takes the value $`E_1 a`
at {forward_lean}`Sum.inl a` and $`E_2 b` at {forward_lean}`Sum.inr b`. When $`E_1` and $`E_2` are
families of normed groups, normed spaces over $`\mathbb{k}` or finite-dimensional spaces over
$`\mathbb{k}`, so is {forward_lean}`Sum.elim E₁ E₂`. These are the obstruction spaces of a product
of implicit atlases, in the sense of Pardon.
-/

public section

namespace Sum

universe u

variable {α β : Type*} {E₁ : α → Type u} {E₂ : β → Type u}

/-- The family {lean}`Sum.elim E₁ E₂` indexed by $`\alpha \oplus \beta` is a family of normed groups
when {lean}`E₁` and {lean}`E₂` are. -/
instance instNormedAddCommGroupElim [∀ a, NormedAddCommGroup (E₁ a)]
    [∀ b, NormedAddCommGroup (E₂ b)] : ∀ i : α ⊕ β, NormedAddCommGroup (Sum.elim E₁ E₂ i)
  | .inl a => inferInstanceAs (NormedAddCommGroup (E₁ a))
  | .inr b => inferInstanceAs (NormedAddCommGroup (E₂ b))

variable (𝕜 : Type*) [NormedField 𝕜] [∀ a, NormedAddCommGroup (E₁ a)]
  [∀ b, NormedAddCommGroup (E₂ b)]

/-- The family {lean}`Sum.elim E₁ E₂` indexed by $`\alpha \oplus \beta` is a family of normed spaces
over {lean}`𝕜` when {lean}`E₁` and {lean}`E₂` are. -/
instance instNormedSpaceElim [∀ a, NormedSpace 𝕜 (E₁ a)] [∀ b, NormedSpace 𝕜 (E₂ b)] :
    ∀ i : α ⊕ β, NormedSpace 𝕜 (Sum.elim E₁ E₂ i)
  | .inl a => inferInstanceAs (NormedSpace 𝕜 (E₁ a))
  | .inr b => inferInstanceAs (NormedSpace 𝕜 (E₂ b))

/-- The family {lean}`Sum.elim E₁ E₂` indexed by $`\alpha \oplus \beta` is a family of
finite-dimensional spaces over {lean}`𝕜` when {lean}`E₁` and {lean}`E₂` are. -/
instance instFiniteDimensionalElim [∀ a, NormedSpace 𝕜 (E₁ a)] [∀ b, NormedSpace 𝕜 (E₂ b)]
    [∀ a, FiniteDimensional 𝕜 (E₁ a)] [∀ b, FiniteDimensional 𝕜 (E₂ b)] :
    ∀ i : α ⊕ β, FiniteDimensional 𝕜 (Sum.elim E₁ E₂ i)
  | .inl a => inferInstanceAs (FiniteDimensional 𝕜 (E₁ a))
  | .inr b => inferInstanceAs (FiniteDimensional 𝕜 (E₂ b))

end Sum
