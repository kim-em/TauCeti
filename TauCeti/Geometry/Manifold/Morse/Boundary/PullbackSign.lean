/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
import TauCeti.LinearAlgebra.Orientation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Signs of orientation data pulled back along a diffeomorphism

Let $`\sigma : M \to M'` be a diffeomorphism between compact boundaryless manifolds, $`f` and $`f'`
Morse functions with $`f' \circ \sigma = f`, and $`X`, $`X'` pseudo-gradients adapted to $`f` and
$`f'` which $`\sigma` intertwines. Orientation data $`\mathfrak{o}'` for $`(f', X')` pull back to
orientation data for $`(f, X)` ({name}`TauCeti.MorseOrientation.pullback`). This file compares the
signs of the integral Morse complex for the two:

* the augmentation signs agree ({forward}`TauCeti.MorseOrientation.augmentationSign_pullback`), so
  the bijection of critical points induced by $`\sigma` intertwines the augmentations
  ({forward}`TauCeti.MorseOrientation.signedMorseAugmentation_comp_domLCongr`);
* the fundamental signs agree when $`\sigma` preserves the orientations of the manifolds
  ({forward}`TauCeti.IsAdaptedPseudoGradient.fundamentalSign_pullback`): the derivative of $`\sigma`
  carries the unstable frames of the pullback to those of $`X'`.

## Main results

* {forward}`TauCeti.MorseOrientation.augmentationSign_pullback`: augmentation signs pull back.
* {forward}`TauCeti.MorseOrientation.signedMorseAugmentation_comp_domLCongr`: the augmentations are
  natural under diffeomorphisms.
* {forward}`TauCeti.IsAdaptedPseudoGradient.fundamentalSign_pullback`: fundamental signs pull back
  along orientation-preserving diffeomorphisms.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the descending manifolds).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 4 (the Morse complex with integer coefficients).
-/

public section

open Module

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']
  [CompactSpace M'] [T2Space M']
  {f : M → ℝ} {f' : M' → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X' : (x : M') → TangentSpace 𝓘(ℝ, E) x} {σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M'}
  (hf : f' ∘ σ = f) (hσX : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X y) = X' (σ y))
  (𝔬' : MorseOrientation f' X')

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M']
  [CompactSpace M'] [T2Space M'] in
/-- *Augmentation signs pull back.* The augmentation sign of the orientation data pulled back along
{lean}`σ` at a critical point {lean}`p` is the augmentation sign of {lean}`𝔬'` at {lean}`σ p`. -/
@[simp]
theorem MorseOrientation.augmentationSign_pullback (p : criticalPoints 𝓘(ℝ, E) f) :
    (𝔬'.pullback hf hσX).augmentationSign p =
      𝔬'.augmentationSign (criticalPointsEquivOfComp hf p) := by
  have hind : manifoldMorseIndex 𝓘(ℝ, E) f p =
      manifoldMorseIndex 𝓘(ℝ, E) f' (criticalPointsEquivOfComp hf p) :=
    (𝔬'.chart (criticalPointsEquivOfComp hf p)).manifoldMorseIndex_eq_of_comp hf
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f p = 0
  · rw [augmentationSign_of_morseIndex_eq_zero _ hp,
      augmentationSign_of_morseIndex_eq_zero _ (hind ▸ hp), pullback_orientation]
    -- Bases of the zero space indexed by an empty type agree.
    rw [show Module.finBasisOfFinrankEq ℝ _
        ((𝔬'.pullback hf hσX).chart p).finrank_negativeWeight_fun =
        (Module.finBasisOfFinrankEq ℝ _
          (𝔬'.chart (criticalPointsEquivOfComp hf p)).finrank_negativeWeight_fun).reindex
          (finCongr hind.symm) from
        Module.Basis.eq_of_apply_eq fun i ↦ absurd i.isLt (by omega)]
    exact congrArg _ (Orientation.signBasis_reindex _ _ _)
  · rw [augmentationSign_of_morseIndex_ne_zero _ hp,
      augmentationSign_of_morseIndex_ne_zero _ (hind ▸ hp)]

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M']
  [CompactSpace M'] [T2Space M'] in
/-- *The augmentations are natural*: the bijection between the critical points of {lean}`f` and of
{lean}`f'` induced by {lean}`σ` intertwines the augmentation of the pulled-back orientation data
with that of {lean}`𝔬'`, over every ring of coefficients. -/
theorem MorseOrientation.signedMorseAugmentation_comp_domLCongr (R : Type*) [Ring R] :
    𝔬'.signedMorseAugmentation R ∘ₗ
        (Finsupp.domLCongr (criticalPointsEquivOfComp hf)).toLinearMap =
      (𝔬'.pullback hf hσX).signedMorseAugmentation R :=
  Finsupp.lhom_ext fun p a ↦ by
    simp [MorseOrientation.augmentationSign_pullback]

variable {hX : IsAdaptedPseudoGradient f X} {hX' : IsAdaptedPseudoGradient f' X'}

/-- *Fundamental signs pull back along orientation-preserving diffeomorphisms.* If {lean}`σ` carries
the orientation {lean}`oM` of {lean}`M` to the orientation {lean}`oM'` of {lean}`M'` at a critical
point {lean}`p` of {lean}`f`, the fundamental sign of the orientation data pulled back along
{lean}`σ` at {lean}`p`, for {lean}`oM`, is the fundamental sign of {lean}`𝔬'` at {lean}`σ p`, for
{lean}`oM'`: the derivative of {lean}`σ` at {lean}`p` carries the unstable frame of the pullback at
{lean}`p` to the unstable frame of {lean}`X'` at {lean}`σ p`. -/
theorem IsAdaptedPseudoGradient.fundamentalSign_pullback (hf' : IsMorse 𝓘(ℝ, E) f')
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
    (oM' : Manifold.Orientation 𝓘(ℝ, E) M' (Fin (finrank ℝ E))) {p : criticalPoints 𝓘(ℝ, E) f}
    (hσ : oM.IsOrientationPreservingAt oM' σ p) :
    hX.fundamentalSign (𝔬'.pullback hf hσX) oM p =
      hX'.fundamentalSign 𝔬' oM' (criticalPointsEquivOfComp hf p) := by
  classical
  set p' := criticalPointsEquivOfComp hf p
  have hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f' p' :=
    (𝔬'.chart p').manifoldMorseIndex_eq_of_comp hf
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E
  · have hp' : manifoldMorseIndex 𝓘(ℝ, E) f' p' = finrank ℝ E := hind ▸ hp
    rw [fundamentalSign_of_morseIndex_eq hp, fundamentalSign_of_morseIndex_eq hp']
    refine if_congr ?_ rfl rfl
    obtain ⟨e, he, hmap⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff oM oM' σ p).1 hσ
    rw [← (Orientation.map _ e.toLinearEquiv).injective.eq_iff, hmap, unstableOrientation_def,
      unstableOrientation_def, ← Orientation.map_trans, MorseOrientation.pullback_orientation]
    -- The coordinates of negative weight of the pulled-back chart are those of the chart of `𝔬'`
    -- only up to unfolding `MorseChart.pullback_weight`, so the two rewrites below match up to
    -- definitional equality.
    erw [Orientation.reindex_finCongr_reindex_finCongr]
    -- The derivative of `σ` carries the unstable frame of the pullback to that of `X'`.
    have hF : (LinearEquiv.ofBijective
        (hX.unstableFrame ((𝔬'.pullback hf hσX).chart p) p).toLinearMap
        (bijective_unstableFrame_self (hX := hX) (𝔬'.pullback hf hσX) hp)).trans e.toLinearEquiv =
        LinearEquiv.ofBijective (hX'.unstableFrame (𝔬'.chart p') p').toLinearMap
          (bijective_unstableFrame_self (hX := hX') 𝔬' hp') := by
      refine LinearEquiv.ext fun c ↦ ?_
      rw [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        ← ContinuousLinearEquiv.coe_coe, he]
      exact mfderiv_unstableFrame_pullback hf hX hX' hσX (𝔬'.coord_mfderiv_chart p') hf'
        (hX.mem_unstableSet_inter_stableSet_self
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property)).1 c
    erw [hF]
    rfl
  · have hp' : manifoldMorseIndex 𝓘(ℝ, E) f' p' ≠ finrank ℝ E := hind ▸ hp
    rw [fundamentalSign_of_morseIndex_ne hp, fundamentalSign_of_morseIndex_ne hp']

end TauCeti
