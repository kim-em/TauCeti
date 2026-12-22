/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Correcting a lift along a ladder

Given a commutative diagram of additive homomorphisms

```
M₁ --f--> M₂ --g--> M₃
|α        |β        |γ
N₁ --f'-> N₂ --g'-> N₃
```

whose top row composes to zero, whose bottom row is exact and whose left map $`\alpha` is
surjective, every $`y \in M_2` with $`\gamma(g(y)) = 0` has some $`w \in M_1` such that $`y + f(w)`
lies in $`\ker \beta` and has the same image as $`y` under $`g`
({forward}`Function.Exact.exists_apply_eq_zero_and_apply_eq_of_surjective`). This is the lifting
step of the snake lemma at $`\ker \gamma` when $`\operatorname{coker}(\alpha) = 0`. The maps $`f`
and $`f'` need not be injective, and only $`N_2` has to be an additive group, not necessarily
commutative.
-/

public section

/-- *Correcting a lift into a kernel.* Given a commutative diagram of additive homomorphisms

```
M₁ --f--> M₂ --g--> M₃
|α        |β        |γ
N₁ --f'-> N₂ --g'-> N₃
```

whose top row composes to zero, whose bottom row is exact and whose left map {lean}`α` is
surjective, every $`y \in M_2` with {lean}`γ (g y) = 0` has some $`w \in M_1` with
$`y + f w \in \ker \beta` and $`g(y + f(w)) = g(y)`. This is the lifting step of the snake lemma at
$`\ker \gamma` when $`\operatorname{coker}(\alpha) = 0`; the maps {lean}`f` and {lean}`f'` need not
be injective, and only {lean}`N₂` needs negation. -/
theorem Function.Exact.exists_apply_eq_zero_and_apply_eq_of_surjective
    {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddZeroClass M₁] [AddZeroClass M₂] [AddZeroClass M₃]
    [AddZeroClass N₁] [AddGroup N₂] [AddZeroClass N₃] {f : M₁ →+ M₂} {g : M₂ →+ M₃}
    {f' : N₁ →+ N₂} {g' : N₂ →+ N₃} {α : M₁ →+ N₁} {β : M₂ →+ N₂} {γ : M₃ →+ N₃}
    (hfg' : Exact f' g') (hfg : ∀ x, g (f x) = 0) (hα : Surjective α)
    (hαβ : ∀ x, β (f x) = f' (α x)) (hβγ : ∀ y, γ (g y) = g' (β y)) {y : M₂}
    (hy : γ (g y) = 0) : ∃ w, β (y + f w) = 0 ∧ g (y + f w) = g y := by
  -- `g' (-β y) = 0` (`N₃` need not be a group, so this goes through `g' (-β y) + g' (β y) = 0`),
  -- so `-β y = f' (α w) = β (f w)` for some `w ∈ M₁`
  have h : g' (β y) = 0 := (hβγ y).symm.trans hy
  obtain ⟨x, hx⟩ := (hfg' (-β y)).1 <| by simpa [h] using (map_add g' (-β y) (β y)).symm
  obtain ⟨w, rfl⟩ := hα x
  exact ⟨w, by simp [hαβ, hx], by simp [hfg]⟩
