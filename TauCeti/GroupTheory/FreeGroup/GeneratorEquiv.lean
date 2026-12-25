/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation of the canonical $`\mathbb{Z}`-basis of {name}`FreeAddCommGroup`

Provides the simp lemma {forward}`FreeAddCommGroup.basis_apply` showing that Mathlib's canonical
$`\mathbb{Z}`-basis {forward_lean}`FreeAddCommGroup.basis α` sends a generator $`x : \alpha` to
{forward_lean}`FreeAddCommGroup.of x`.
-/

public section

namespace FreeAddCommGroup

/-- The canonical $`\mathbb{Z}`-basis of {lean}`FreeAddCommGroup α` sends each generator {lean}`x`
to {lean}`of x`. -/
@[simp]
theorem basis_apply (α : Type*) (x : α) : FreeAddCommGroup.basis α x = FreeAddCommGroup.of x :=
  (FreeAddCommGroup.basis α).repr.injective <| by simp [FreeAddCommGroup.basis]

end FreeAddCommGroup
