/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Hom.Basic

set_option doc.verso true

/-!
# Range of lifted order homomorphisms

Mathlib's {name}`OrderHom.uliftMap` lifts an order homomorphism $`f : \alpha \to o \beta` to
{lean}`∀ {α β : Type} [Preorder α] [Preorder β], ULift α →o ULift β`. This file records that its
range consists of the lifts of the elements of the range of $`f`. For instance, the coface maps the
lifts $`\operatorname{uliftMap}` of the order homomorphisms underlying $`\delta_j` between the
{lean}`ULift (Fin _)` index types of simplicial thickenings inherit their range from
{name (scope := "Mathlib.Data.Fin.SuccPred")}`Fin.succAbove`. (Injectivity of the lift is Mathlib's
{name (scope := "Mathlib.Data.ULift")}`ULift.map_injective`, since the underlying function of
{name}`OrderHom.uliftMap` of $`f` is {name (scope := "Mathlib.Data.ULift")}`ULift.map` applied to
$`f`.)
-/

public section

namespace OrderHom

variable {α β : Type*} [Preorder α] [Preorder β] {f : α →o β}

/-- An element of {lean}`ULift β` is in the range of {lean}`f.uliftMap` if and only if its
underlying element is in the range of {lean}`f`. -/
theorem mem_range_uliftMap_iff {x : ULift β} : x ∈ Set.range f.uliftMap ↔ x.down ∈ Set.range f :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y.down, congrArg ULift.down hy⟩, fun ⟨y, hy⟩ ↦ ⟨⟨y⟩, ULift.ext hy⟩⟩

end OrderHom

end
