/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# CM types on $`\mathbb{Q}(i) \times \mathbb{Q}(\sqrt{-}3)`

This file checks the product API of {name}`TauCeti.CMType` on
$`\mathbb{Q}(i) \times \mathbb{Q}(\sqrt{-}3)`, with $`\mathbb{Q}(i)` the fourth cyclotomic field
{lean}`CyclotomicField 4 ℚ` and $`\mathbb{Q}(\sqrt{-}3)` the third cyclotomic field
{lean}`CyclotomicField 3 ℚ` ($`\zeta_3 = (-1 + \sqrt{-}3) / 2`). Both are quadratic, so every CM
type on the product has $`(2 + 2) / 2 = 2` elements
({forward (full := TauCeti.CMTypeProdExample.natCard_eq_two)}`natCard_eq_two`).
-/

public section

namespace TauCeti.CMTypeProdExample

/-- $`\mathbb{Q}(i)`, as the fourth cyclotomic field. -/
abbrev K₄ : Type := CyclotomicField 4 ℚ

/-- $`\mathbb{Q}(\sqrt{-}3)`, as the third cyclotomic field. -/
abbrev K₃ : Type := CyclotomicField 3 ℚ

local instance instIsCyclotomicExtensionK₄ : IsCyclotomicExtension {4} ℚ K₄ :=
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  CyclotomicField.isCyclotomicExtension 4 ℚ

local instance instIsCyclotomicExtensionK₃ : IsCyclotomicExtension {3} ℚ K₃ :=
  have : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  CyclotomicField.isCyclotomicExtension 3 ℚ

/-- $`\mathbb{Q}(i)` is quadratic. -/
theorem finrank_K₄ : Module.finrank ℚ K₄ = 2 := by
  rw [IsCyclotomicExtension.Rat.finrank 4 K₄]
  decide

/-- $`\mathbb{Q}(\sqrt{-}3)` is quadratic. -/
theorem finrank_K₃ : Module.finrank ℚ K₃ = 2 := by
  rw [IsCyclotomicExtension.Rat.finrank 3 K₃]
  decide

/-- *Every CM type on $`\mathbb{Q}(i) \times \mathbb{Q}(\sqrt{-}3)` has two elements.* -/
theorem natCard_eq_two (Φ : CMType (K₄ × K₃)) : Nat.card Φ = 2 := by
  have h := Φ.two_mul_natCard_eq_finrank_add_finrank
  rw [finrank_K₄, finrank_K₃] at h
  omega

end TauCeti.CMTypeProdExample
