/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SignedChainMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral continuation map is a chain map

Let $`f_0` and $`f_1` be Morse functions on a compact boundaryless manifold $`M`, with Morse–Smale
pseudo-gradients $`X_0` and $`X_1` adapted to them, and orientation data $`\mathfrak{o}_0` and
$`\mathfrak{o}_1` orienting their unstable manifolds. The integral continuation map along a
diffeomorphism $`\Phi` of $`M` ({name}`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap`) is
the signed pair map of $`(X_0, \Phi^* X_1)` followed by the bijection of critical points
$`\Phi^{-1} q \mapsto q`. When $`(X_0, \Phi^* X_1)` is a Morse–Smale pair, it commutes with the
integral Morse boundaries, over every ring
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap)}`IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`): the criterion
{name (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap_eq_iff)}`IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap_eq_iff`
asks for the signed counts of the configurations of $`(X_0, \Phi^* X_1)` broken at the source and at
the target to agree, which is
{name (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.finsum_mem_targetBrokenPairSign_eq_finsum_mem_sourceBrokenPairSign)}`IsMorseSmalePair.finsum_mem_targetBrokenPairSign_eq_finsum_mem_sourceBrokenPairSign`.

For a transverse continuation along a smooth field, the pair $`(X_0, \Phi^* X_1)` is Morse–Smale
along the transition diffeomorphisms $`\Phi` from $`a` to $`b` once $`a` is very negative and $`b`
very positive ({name}`TauCeti.isTransverseContinuation_iff_eventually_isMorseSmalePair`), so the
integral continuation map along them is a chain map
({forward}`TauCeti.IsTransverseContinuation.eventually_signedMorseBoundary_comp_signedContinuationMap`).
It is the integral counterpart of
{name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.ChainMap")}`TauCeti.IsTransverseContinuation.morseBoundary_comp_morseContinuationMap`.

## Main results

* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap`:
  the integral continuation map along $`\Phi` is a chain map when $`(X_0, \Phi^* X_1)` is a
  Morse–Smale pair.
* {forward}`TauCeti.IsTransverseContinuation.eventually_signedMorseBoundary_comp_signedContinuationMap`:
  the integral continuation map of a transverse continuation is a chain map along the transition
  diffeomorphisms from all sufficiently negative to all sufficiently positive times.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (the continuation map over $`\mathbb{Z}` is a chain map).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open Filter
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- *The integral continuation map is a chain map.* Let {lean}`X₀` and {lean}`X₁` be Morse–Smale
pseudo-gradients adapted to Morse functions on a compact boundaryless manifold, and {lean}`Φ` a
diffeomorphism such that $`(X_0, \Phi^* X_1)` is a Morse–Smale pair. For any orientation data, the
integral continuation map along {lean}`Φ` with coefficients in any ring {lean}`R` commutes with the
integral Morse boundaries: $`\partial_1 \circ \Phi = \Phi \circ \partial_0`. -/
theorem IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    {Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (h : IsMorseSmalePair hX₀ (hX₁.mpullback Φ))
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
    {R : Type*} [Ring R] :
    hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R := by
  have hΦ := Φ.mfderiv_apply_mpullback (by simp) X₁
  exact (h.signedMorseBoundary_comp_signedContinuationMap_eq_iff hf₁ h₀ h₁ hf₀).2 fun p r ↦
    congrArg _ (h.finsum_mem_targetBrokenPairSign_eq_finsum_mem_sourceBrokenPairSign h₀
      (h₁.pullback hΦ) hf₀ (hf₁.comp_isLocalDiffeomorph Φ.isLocalDiffeomorph) 𝔬₀
      (𝔬₁.pullback (σ := Φ) rfl hΦ) p r)

end IsAdaptedPseudoGradient

namespace IsTransverseContinuation

variable {C : ℝ} {V : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- *The integral continuation map of a transverse continuation is a chain map.* For a transverse
continuation along a smooth field between Morse–Smale pseudo-gradients adapted to Morse functions,
and any orientation data, the integral continuation map along the transition diffeomorphism from
$`a` to $`b`, with coefficients in any ring {lean}`R`, commutes with the integral Morse boundaries
for all sufficiently negative $`a` and sufficiently positive $`b`. -/
theorem eventually_signedMorseBoundary_comp_signedContinuationMap
    (hT : IsTransverseContinuation C V hX₀ hX₁)
    (hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞
      fun z ↦ (⟨z, V z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
    (R : Type*) [Ring R] :
    ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ
          hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ R =
        hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ R ∘ₗ
          hX₀.signedMorseBoundary 𝔬₀ hf₀ R := by
  filter_upwards [(isTransverseContinuation_iff_eventually_isMorseSmalePair hVs).1 hT] with a ha
  filter_upwards [ha] with b hb
  exact hb.signedMorseBoundary_comp_signedContinuationMap h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁

end IsTransverseContinuation

end TauCeti
