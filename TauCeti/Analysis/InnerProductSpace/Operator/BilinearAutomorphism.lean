/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.Normed.Algebra.Derivation.Exponential
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary operators preserving a bilinear map

Let $`E` be a complete inner product space over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`,
$`\beta : E \times E \to E` a continuous bilinear map and $`\Theta` a bounded operator on $`E`. The
unitary operators $`T` on $`E` that preserve $`\beta`, $`T(\beta(x, y)) = \beta(T(x), T(y))`, and
commute with $`\Theta` form a closed set, compact when $`E` is finite-dimensional. For a
skew-adjoint operator $`D` satisfying the Leibniz rule
$`D(\beta(x, y)) = \beta(D(x), y) + \beta(x, D(y))` and commuting with $`\Theta`, the exponential
$`\exp D` is such an operator, so left multiplication by $`\exp D` maps this set into itself.

For the bracket $`\beta` of a real Lie algebra with a Cartan involution $`\Theta`, made an inner
product space by the twisted Killing form, these are the automorphisms of the Lie algebra that
commute with $`\Theta` and preserve the twisted Killing form; the $`\exp D` are the inner
automorphisms $`\exp(\operatorname{ad}(X))` for $`X` fixed by $`\Theta`.

## Main results

* {forward}`ContinuousLinearMap.isCompact_setOf_mem_unitary_map_apply_apply_commute`: on a
  finite-dimensional space, the unitary operators preserving $`\beta` and commuting with $`\Theta`
  form a compact set.
* {forward}`ContinuousLinearMap.exp_mul_mem_setOf_mem_unitary_map_apply_apply_commute`: that set is
  stable under left multiplication by $`\exp D` for a skew-adjoint $`D` satisfying the Leibniz rule
  for $`\beta` and commuting with $`\Theta`.
-/

public section

open NormedSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- *The unitary operators preserving a bilinear map form a compact set.* On a finite-dimensional
inner product space, the unitary operators $`T` with $`T(\beta(x, y)) = \beta(T(x), T(y))` for all
$`x`, $`y` that commute with {lean}`Θ` form a compact set. -/
theorem isCompact_setOf_mem_unitary_map_apply_apply_commute [FiniteDimensional 𝕜 E]
    (β : E →L[𝕜] E →L[𝕜] E) (Θ : E →L[𝕜] E) :
    IsCompact {T | T ∈ unitary (E →L[𝕜] E) ∧ (∀ x y, T (β x y) = β (T x) (T y)) ∧ Commute Θ T} := by
  have := FiniteDimensional.proper 𝕜 (E →L[𝕜] E)
  have hβ : IsClosed {T : E →L[𝕜] E | ∀ x y, T (β x y) = β (T x) (T y)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq (by fun_prop)
      (β.continuous₂.comp ((apply 𝕜 E x).continuous.prodMk (apply 𝕜 E y).continuous))
  have hΘ : IsClosed {T : E →L[𝕜] E | Θ * T = T * Θ} := isClosed_eq (by fun_prop) (by fun_prop)
  exact isCompact_unitary.inter_right (hβ.inter hΘ)

/-- *Exponentials of skew-adjoint derivations preserve the unitary operators preserving a bilinear
map.* If {lean}`D` is skew-adjoint, satisfies $`D(\beta(x, y)) = \beta(D(x), y) + \beta(x, D(y))`
and commutes with {lean}`Θ`, then left multiplication by {lean}`exp D` maps the unitary operators
preserving {lean}`β` and commuting with {lean}`Θ` into themselves. -/
theorem exp_mul_mem_setOf_mem_unitary_map_apply_apply_commute (β : E →L[𝕜] E →L[𝕜] E)
    {Θ D T : E →L[𝕜] E} (hD : D ∈ skewAdjoint (E →L[𝕜] E))
    (hDβ : ∀ x y, D (β x y) = β (D x) y + β x (D y)) (hDΘ : Commute Θ D)
    (hT : T ∈ {T | T ∈ unitary (E →L[𝕜] E) ∧ (∀ x y, T (β x y) = β (T x) (T y)) ∧
      Commute Θ T}) :
    exp D * T ∈ {T | T ∈ unitary (E →L[𝕜] E) ∧ (∀ x y, T (β x y) = β (T x) (T y)) ∧
      Commute Θ T} := by
  let _ : NormedAlgebra ℚ (E →L[𝕜] E) := .restrictScalars ℚ 𝕜 (E →L[𝕜] E)
  refine ⟨mul_mem (exp_mem_unitary_of_mem_skewAdjoint hD) hT.1, fun x y ↦ ?_,
    hDΘ.exp_right.mul_right hT.2.2⟩
  simp only [mul_apply_eq_comp, hT.2.1, β.exp_apply_apply_of_leibniz hDβ]

end ContinuousLinearMap
