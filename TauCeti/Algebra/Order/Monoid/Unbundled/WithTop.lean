/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import scripts.DocRoles

set_option doc.verso true

/-!
# Natural scalar multiplication and unique divisibility on {name}`WithTop`

For an additive monoid $`\alpha` and a nonzero natural number $`n`, left multiplication by $`n`
fixes {forward_lean}`(⊤ : WithTop α)` in {forward_lean}`WithTop α` and therefore acts as
{name}`WithTop.map` applied to $`n \cdot (\cdot)`. Consequently, {forward_lean}`WithTop α` inherits
{name}`HasUniqueDiv` from $`\alpha`.

## Main results

* {forward}`WithTop.nsmul_top_of_ne_zero`:
  {forward_lean}`∀ {α : Type} [AddMonoid α] (n : ℕ), n • (⊤ : WithTop α) = ⊤` for $`n \ne 0`.
* {forward}`WithTop.nsmul_eq_map_of_ne_zero`:
  {forward_lean}`∀ {α : Type} [AddMonoid α] (n : ℕ) (x : WithTop α), n • x = x.map (n • ·)` for
  $`n \ne 0`.
* {forward}`WithTop.instHasUniqueDiv`: {name}`HasUniqueDiv` passes from $`\alpha` to
  {forward_lean}`WithTop α`.
-/

public section

namespace WithTop

/-- Multiplying {lean}`⊤ : WithTop α` by a nonzero natural number returns
{forward_lean}`(⊤ : WithTop α)`. -/
@[simp]
theorem nsmul_top_of_ne_zero {α : Type*} [AddMonoid α] {n : ℕ} (hn : n ≠ 0) :
    n • (⊤ : WithTop α) = ⊤ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [succ_nsmul, WithTop.add_top]

/-- For a nonzero natural number {lean}`n`, $`n \cdot \cdot` on {lean}`WithTop α` agrees with
{name}`WithTop.map` applied to $`n \cdot (\cdot)`. -/
theorem nsmul_eq_map_of_ne_zero {α : Type*} [AddMonoid α] {n : ℕ} (hn : n ≠ 0)
    (x : WithTop α) : n • x = x.map (n • ·) := by
  cases x <;> simp [nsmul_top_of_ne_zero hn]

/-- {lean}`WithTop α` has unique division by nonzero natural numbers whenever {lean}`α` does. -/
instance instHasUniqueDiv {α : Type*} [AddMonoid α] [HasUniqueDiv α] :
    HasUniqueDiv (WithTop α) where
  nsmul_right_injective _ hn _ _ h :=
    WithTop.map_injective (nsmul_right_injective hn)
      (by rwa [← nsmul_eq_map_of_ne_zero hn, ← nsmul_eq_map_of_ne_zero hn])

end WithTop
