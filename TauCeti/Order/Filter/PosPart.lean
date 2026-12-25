/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.PartialSups
import scripts.DocRoles

set_option doc.verso true

/-!
# Eventual positive parts along a filter

A function that is eventually nonnegative along a filter agrees eventually with its positive part
({forward}`Filter.EventuallyLE.posPart_eq`), and if the terminal term $`g(i)` of a family is
eventually nonnegative then the finite running supremum $`\operatorname{partialSups}(g^+, i)` agrees
eventually with $`\operatorname{partialSups}(g, i)`
({forward}`Filter.EventuallyLE.partialSups_posPart_eq`).
-/

public section

namespace Filter.EventuallyLE

variable {α β : Type*} [Lattice β] [DivInvMonoid β] {l : Filter α} {f : α → β}

/-- A function eventually bounded below by $`1` agrees eventually with its {name}`oneLePart`. -/
@[to_additive /-- An eventually nonnegative function agrees eventually with its positive part. -/]
theorem oneLePart_eq (hf : 1 ≤ᶠ[l] f) : f⁺ᵐ =ᶠ[l] f :=
  hf.mono fun _ ↦ oneLePart_eq_self.2

/-- If {lean}`g i` is eventually bounded below by $`1` along {lean}`l`, then
{lean}`partialSups (g⁺ᵐ) i` agrees eventually with {lean}`partialSups g i`. -/
@[to_additive /-- If {lean}`g i` is eventually nonnegative along {lean}`l`, then
{lean}`partialSups (g⁺) i` agrees eventually with {lean}`partialSups g i`. -/]
theorem partialSups_oneLePart_eq {ι : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    {g : ι → α → β} {i : ι} (hg : 1 ≤ᶠ[l] g i) :
    partialSups (g⁺ᵐ) i =ᶠ[l] partialSups g i :=
  map_partialSups (⟨(·⁺ᵐ), fun _ _ ↦ oneLePart_max _ _⟩ : SupHom (α → β) (α → β)) g i ▸
    (hg.trans (.of_forall (le_partialSups g i))).oneLePart_eq

end Filter.EventuallyLE
