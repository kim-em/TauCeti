/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# Subgradients for the inner product and for the evaluation pairing

On a real inner product space $`E` a function $`f : E \to \operatorname{EReal}` has two natural
subdifferentials:
$`\operatorname{subdifferential}(\operatorname{inner}_{\ell}(E), f, x) \subseteq E`, for the inner
product, and
$`\operatorname{subdifferential}(\operatorname{flip}(\operatorname{topDualPairing}(\mathbb{R}, E)), f, x) \subseteq \operatorname{StrongDual}(\mathbb{R}, E)`,
for the evaluation pairing of $`E` with its continuous dual. A vector $`y` is a subgradient for the
first exactly when the functional
$`\operatorname{innerSL}(\mathbb{R}, y) = \langle y, \cdot \rangle` is one for the second, and on a
Hilbert space, where every continuous linear functional is of this form, the second subdifferential
is the image of the first under {name}`InnerProductSpace.toDual`.

## Main results

* {forward}`TauCeti.mem_subdifferential_innerₗ_iff`: $`y` is a subgradient for the inner product
  exactly when $`\operatorname{innerSL}(\mathbb{R}, y)` is a subgradient for the evaluation pairing.
* {forward}`TauCeti.subdifferential_innerₗ_zero`: the only subgradient of the zero function for the
  inner product is $`0`.
* {forward}`TauCeti.subdifferential_topDualPairing_flip_eq_image_toDual`: on a real Hilbert space
  the continuous linear subgradients are the images under {name}`InnerProductSpace.toDual` of the
  subgradients for the inner product.
-/

public section

namespace TauCeti

open InnerProductSpace RealInnerProductSpace

/-- A vector {lean}`y` is a subgradient of {lean}`f` at {lean}`x` for the inner product exactly when
the functional {lean}`innerSL ℝ y` $`= \langle y, \cdot \rangle` is a subgradient of {lean}`f` at
{lean}`x` for the evaluation pairing. -/
theorem mem_subdifferential_innerₗ_iff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {x y : E} :
    y ∈ subdifferential (innerₗ E) f x ↔
      innerSL ℝ y ∈ subdifferential (topDualPairing ℝ E).flip f x := by
  simp [real_inner_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → EReal} {x : E}

/-- For the inner product, the only subgradient of the zero function is $`0`. -/
@[simp]
theorem subdifferential_innerₗ_zero (x : E) :
    subdifferential (innerₗ E) (0 : E → EReal) x = {0} := by
  ext y
  rw [Set.mem_singleton_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- the subgradient inequality at `x + y` reads `⟪y, y⟫ ≤ 0`
    have hy := (mem_subdifferential_iff _).1 h |>.2.2 (x + y)
    simp only [Pi.zero_apply, add_sub_cancel_left, innerₗ_apply_apply, zero_add,
      EReal.coe_nonpos] at hy
    exact inner_self_eq_zero.1 (le_antisymm hy real_inner_self_nonneg)
  · rw [h, mem_subdifferential_iff]
    exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun z => by simp⟩

/-- On a real Hilbert space the continuous linear subgradients of {lean}`f` at {lean}`x` are the
images under {name}`InnerProductSpace.toDual` of its subgradients for the inner product. -/
theorem subdifferential_topDualPairing_flip_eq_image_toDual [CompleteSpace E] :
    subdifferential (topDualPairing ℝ E).flip f x =
      toDual ℝ E '' subdifferential (innerₗ E) f x := by
  ext u
  rw [← (toDual ℝ E).apply_symm_apply u, (toDual ℝ E).injective.mem_set_image]
  exact mem_subdifferential_innerₗ_iff.symm

end TauCeti
