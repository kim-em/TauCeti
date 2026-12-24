/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Basic
import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
import scripts.DocRoles

set_option doc.verso true

/-!
# Y-slices in dimension one

On a manifold of dimension $`1` every critical point has index $`0` or $`1`, the unstable manifold
of a critical point of index $`0` is the point itself, and so is the stable manifold of a critical
point of index $`1`. So a Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(c)`, with
$`\operatorname{ind}(p) = \operatorname{ind}(q)` and $`c` of positive index, is contained in
$`\{c\}`, and also in $`\{p\}` when $`\operatorname{ind}(p) = 0` and in $`\{q\}` otherwise. It is
empty as soon as $`c` differs from $`p` when $`\operatorname{ind}(p) = 0` and from $`q` when
$`\operatorname{ind}(q) \ne 0`; for instance when no critical point of $`f_2` is a critical point of
$`f_0` or of $`f_1`.

This is the emptiness hypothesis of the unit laws of the augmentation for the cup product
({module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Unit`), at the critical points
of positive index of the leaf carrying the augmentation. For the other order of the leaves, exchange
them with {name}`TauCeti.IsAdaptedPseudoGradient.morseYSlice_comm`.

## Main results

* {forward}`TauCeti.IsAdaptedPseudoGradient.morseYSlice_eq_empty_of_finrank_eq_one`: the Y-slices in
  dimension one at a leaf critical point of positive index are empty unless it is one of the other
  two critical points.

## References

* S. Mescher, _Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology_,
  arXiv:1611.07916, §§1–5 (Y-flow lines and the Morse cup product).
-/

public section

open Module Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂)

/-- *Empty Y-slices in dimension one.* On a manifold of dimension $`1`, let {lean}`p` and {lean}`q`
be critical points of {lean}`f₀` and {lean}`f₁` of the same index, and {lean}`c` a critical point of
{lean}`f₂` of positive index. If $`c \ne p` when {lean}`p` has index $`0`, and $`c \ne q` when
{lean}`q` has positive index, then the Y-slice from {lean}`p` to {lean}`q` and {lean}`c` is empty: a
point of it is {lean}`c`, and also {lean}`p` or {lean}`q`. -/
theorem morseYSlice_eq_empty_of_finrank_eq_one (hE : finrank ℝ E = 1) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {p q c : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀) (hq : q ∈ criticalPoints 𝓘(ℝ, E) f₁)
    (hc : c ∈ criticalPoints 𝓘(ℝ, E) f₂)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    (hc0 : manifoldMorseIndex 𝓘(ℝ, E) f₂ c ≠ 0)
    (hcp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0 → c ≠ p)
    (hcq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q ≠ 0 → c ≠ q) :
    hX₀.morseYSlice hX₁ hX₂ p q c = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy ↦ ?_
  obtain ⟨hyp, hyq, hyc⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy
  obtain rfl := hX₂.eq_of_mem_stableSet_of_finrank_eq_one hE
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hc) hc0 hyc
  by_cases hp0 : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0
  · rw [hX₀.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf₀
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp) hp0, mem_singleton_iff] at hyp
    exact hcp hp0 hyp
  · exact hcq (hpq ▸ hp0) (hX₁.eq_of_mem_stableSet_of_finrank_eq_one hE
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq) (hpq ▸ hp0) hyq)

end IsAdaptedPseudoGradient

end TauCeti
