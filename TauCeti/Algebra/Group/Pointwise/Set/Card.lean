/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# Overlaps of translates of a set along a homomorphism

Let $`\varphi : I \to G` be a homomorphism of groups, $`G` commutative, and $`K \subseteq G`. A
point $`y` lies in the translate $`\varphi(i) \cdot K` for at most $`\#\varphi^{-1}(K^{-1} \cdot K)`
indices $`i` ({forward}`Set.encard_setOf_div_mem_le`): if $`y` lies in $`\varphi(i_0) \cdot K`, then
$`i \mapsto i / i_0` maps those indices injectively into $`\varphi^{-1}(K^{-1} \cdot K)`. This is
the counting step of amalgam (Wiener-type) bounds, where the translates of a compact neighbourhood
of $`0` by a discrete set of points overlap boundedly.

## Main results

* {forward}`Set.encard_setOf_div_mem_le`, and its additive version
  {forward}`Set.encard_setOf_sub_mem_le`.

## Provenance

Extracted from the proof of the source's Wiener bound theorem in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/Weil/Construction/WeilOperators.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/Lib/Weil/Construction/WeilOperators.lean).
-/

public section

open scoped Pointwise

namespace Set

variable {I G : Type*} [Group I] [CommGroup G]

/-- A point {lean}`y` lies in at most $`\#\varphi^{-1}(K^{-1} \cdot K)` of the translates
$`\varphi(i) \cdot K`. -/
@[to_additive /-- A point {lean}`y` lies in at most $`\#\varphi^{-1}(-K + K)` of the translates
$`\varphi i + K`. -/]
theorem encard_setOf_div_mem_le (φ : I →* G) (K : Set G) (y : G) :
    {i : I | y / φ i ∈ K}.encard ≤ (φ ⁻¹' (K⁻¹ * K)).encard := by
  obtain h_empty | ⟨i₀, hi₀⟩ := {i : I | y / φ i ∈ K}.eq_empty_or_nonempty
  · simp [h_empty]
  · have h_mem (i : I) (hi : y / φ i ∈ K) : φ (i / i₀) ∈ K⁻¹ * K := by
      refine ⟨(y / φ i)⁻¹, inv_mem_inv.2 hi, y / φ i₀, hi₀, ?_⟩
      simp only [map_div, inv_div, div_mul_div_cancel]
    exact encard_le_encard_of_injOn (f := (· / i₀)) h_mem div_left_injective.injOn

end Set
