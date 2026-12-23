/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Synonym
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinates of finite sums in $`C^{\star\mathrm{mod}}(A, \Pi_i E_i)`

Mathlib computes the coordinates of $`0`, $`x + y`, $`x - y`, $`-x` and $`c \cdot x` in the type
synonym $`C^{\star\mathrm{mod}}(A, \Pi_i E_i)` ({name}`WithCStarModule.add_apply` and its siblings).
This file adds the same statement for finite sums, {forward}`WithCStarModule.sum_apply`.
-/

public section

open scoped WithCStarModule

namespace WithCStarModule

variable {A ι κ : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)]

/-- A coordinate of a finite sum in {lean}`C⋆ᵐᵒᵈ(A, Π i, E i)` is the sum of the coordinates. -/
@[simp]
theorem sum_apply (s : Finset κ) (x : κ → C⋆ᵐᵒᵈ(A, Π i, E i)) (i : ι) :
    (∑ k ∈ s, x k) i = ∑ k ∈ s, x k i :=
  Finset.sum_apply i s fun k ↦ equiv A (Π i, E i) (x k)

end WithCStarModule
