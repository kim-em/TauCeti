/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Intrinsic
import scripts.DocRoles

set_option doc.verso true

/-!
# The value {lean}`(⊥ : EReal)` on the relative interior of the effective domain

On a real topological vector space, a function $`f : E \to \operatorname{EReal}` with convex real
epigraph that takes the value {lean}`(⊥ : EReal)` somewhere is {lean}`(⊥ : EReal)` at every point of
the relative interior $`\operatorname{intrinsicInterior}(\mathbb{R})` of its effective domain
$`\{x \mid f(x) \ne \top\}` ({forward}`Convex.apply_eq_bot_of_mem_intrinsicInterior`): every such
point lies inside a segment of the domain starting at a point where $`f` is {lean}`(⊥ : EReal)`.

## References

* R. T. Rockafellar, _Convex Analysis_, Princeton Mathematical Series 28, 1970, Theorem 7.2.
-/

public section

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {f : E → EReal}

/-- A function with convex real epigraph that takes the value {lean}`(⊥ : EReal)` somewhere is
{lean}`(⊥ : EReal)` at every point of the relative interior of its effective domain. -/
theorem _root_.Convex.apply_eq_bot_of_mem_intrinsicInterior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {z x : E} (hz : f z = ⊥)
    (hx : x ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}) : f x = ⊥ := by
  -- `x` lies inside a segment of the domain starting at `z`.
  obtain ⟨w, hw, a, b, ha, hb, hab, rfl⟩ :=
    exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hx (y := z) (by simp [hz])
  exact hf.apply_smul_add_smul_eq_bot_of_convex_epigraph hz hw ha hb.le hab

end TauCeti
