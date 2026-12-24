/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.TwistedComplex
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Diffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# The DG Morse complex under diffeomorphisms

Let $`\sigma : M \to M'` be a diffeomorphism between compact boundaryless manifolds, $`f'` a Morse
function on $`M'` with an adapted pseudo-gradient $`X'`, and $`X` a pseudo-gradient adapted to
$`f' \circ \sigma` which $`\sigma` intertwines with $`X'`, such as the pullback $`\sigma^* X'`
({name}`TauCeti.IsAdaptedPseudoGradient.mpullback`). The DG Morse complex
({name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex`) of $`f'` is built from a twisting chain
system $`S'` on the trajectory spaces of $`X'` and a map $`\theta : M' \to Y` sending every critical
point to $`y_0`, through which trajectories are evaluated into Moore loops. This file transports it
to $`M`.

$`\sigma` matches the critical points of $`f' \circ \sigma` with those of $`f'`
({name}`TauCeti.criticalPointsEquivOfComp`), preserving the Morse indices
({name}`TauCeti.IsAdaptedPseudoGradient.manifoldMorseIndex_criticalPointsEquivOfComp`), and carries
the trajectory spaces of $`X` homeomorphically onto those of $`X'`, compatibly with the composition
maps
({name}`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph`).
So $`S'`, reindexed along the bijection of critical points and pushed forward along the inverse
homeomorphisms, is a twisting chain system on the trajectory spaces of $`X`, the *pullback* of $`S'`
({forward}`TauCeti.IsAdaptedPseudoGradient.chainSystemPullback`). The Moore path of a broken
trajectory of $`X` is carried by $`\sigma` to the Moore path of its image
({name}`TauCeti.IsAdaptedPseudoGradient.morseLevelPath_comp`), so its loop through
$`\theta \circ \sigma` is the loop of its image through $`\theta`
({forward}`TauCeti.IsAdaptedPseudoGradient.morseLoopEvaluation_comp_diffeomorph`). Hence the
Barraud–Cornea cocycle of the pullback, evaluated through $`\theta \circ \sigma`, has at $`(x, y)`
the entry of the Barraud–Cornea cocycle of $`S'` at $`(\sigma x, \sigma y)`
({forward}`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_chainSystemPullback_m`), and the two
DG Morse complexes are isomorphic, with coefficients in every DG local system on $`(Y, y_0)`
({forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexChainSystemPullbackIso`), by the
continuation isomorphism of the bijection of critical points
({name}`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfEquiv`),
$`\alpha \otimes x \mapsto \alpha \otimes \sigma x`.

## Main definitions

* {forward}`TauCeti.IsAdaptedPseudoGradient.chainSystemPullback`: the pullback along $`\sigma` of a
  twisting chain system on the trajectory spaces of $`X'`.
* {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexChainSystemPullbackIso`: the isomorphism
  of DG Morse complexes.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.morseLoopEvaluation_comp_diffeomorph)}`morseLoopEvaluation_comp_diffeomorph`:
  the loop of a broken trajectory through $`\theta \circ \sigma` is the loop of its image through
  $`\theta`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_chainSystemPullback_m)}`barraudCorneaCocycle_chainSystemPullback_m`:
  the Barraud–Cornea cocycle of the pullback is the Barraud–Cornea cocycle of $`S'`, read along the
  bijection of critical points.

## References

* J.-F. Barraud, O. Cornea, _Lagrangian intersections and the Serre spectral sequence_, Ann. of
  Math. (2) 166 (2007), 657–722, §2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5, 6 and 9.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M M' : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']
  [CompactSpace M'] [T2Space M']
  {f' : M' → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X' : (x : M') → TangentSpace 𝓘(ℝ, E) x} {σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M'} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient (f' ∘ σ) X) (hX' : IsAdaptedPseudoGradient f' X')
  (hσX : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X y) = X' (σ y)) (hf : IsMorse 𝓘(ℝ, E) f')
  {c : ι → ℝ} (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f', Ioo (f' y) (f' x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f'), c i ≠ f' x)
  {Y : Type*} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f', θ x = y₀)

include hσX

/-- *The loop of a broken trajectory through $`\theta \circ \sigma` is the loop of its image through
{lean}`θ`*: for critical points {lean}`x`, {lean}`y` of $`f' \circ \sigma`, evaluating a broken
trajectory of {lean}`X` from {lean}`x` to {lean}`y` into Moore loops through $`\theta \circ \sigma`
gives the loop of its image under {lean}`σ`, a broken trajectory of {lean}`X'` from {lean}`σ x` to
{lean}`σ y`, through {lean}`θ`. -/
theorem morseLoopEvaluation_comp_diffeomorph (x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ))
    (w : hX.morseBrokenTrajectorySpace c x y) :
    hX'.morseLoopEvaluation hf hdense hθ (criticalPointsEquivOfComp rfl x)
        (criticalPointsEquivOfComp rfl y)
        (inclusion (morseBrokenTrajectorySpace_subset _ _)
          (hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c x y w)) =
      hX.morseLoopEvaluation ((isMorse_comp_diffeomorph_iff σ).2 hf)
        (Ioo_subset_closure_range_of_comp rfl hdense) (comp_apply_eq_of_comp rfl hθ) x
        y (inclusion (morseBrokenTrajectorySpace_subset _ _) w) :=
  MooreLoopSpace.ext <| by
    -- `σ` carries the Moore path of `w` to the Moore path of its image.
    have hpath := morseLevelPath_comp hX hX' hσX hf
      (subset_closure_range_domRestrict_preimage isOpen_Ioo
        (hdense (criticalPointsEquivOfComp rfl x) (criticalPointsEquivOfComp rfl y)))
      (inclusion (morseBrokenTrajectorySpace_subset _ _) w)
      (w' := inclusion (morseBrokenTrajectorySpace_subset _ _)
        (hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c x y w))
      (by simp only [morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_apply,
        coe_morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_apply])
    rw [toMoorePath_morseLoopEvaluation, toMoorePath_morseLoopEvaluation, ← MoorePath.map_map,
      ← hpath]
    -- The two sides differ only in their implicit end points, `criticalPointsEquivOfComp rfl x` and
    -- `σ x`, which agree by definition (`coe_criticalPointsEquivOfComp_apply` is `rfl`). The type
    -- of `morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph` already relies on this,
    -- and the end points occur in the types of the trajectories, so they cannot be rewritten.
    rfl

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) (f' ∘ σ))]
  [Fintype (criticalPoints 𝓘(ℝ, E) f')]

/-- *The pullback of a twisting chain system along a diffeomorphism.* A twisting chain system
{lean}`S'` on the trajectory spaces of {lean}`X'`, graded by the Morse index of {lean}`f'`,
reindexed along the bijection of critical points {lean}`σ` and pushed forward along the inverses of
the homeomorphisms $`L(x, y) \simeq_t L'(\sigma(x), \sigma(y))` of trajectory spaces, is a twisting
chain system on the trajectory spaces of {lean}`X`, graded by the Morse index of $`f' \circ \sigma`.
-/
def chainSystemPullback
    (S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f' ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f' x : ℤ)) (hX'.morseBrokenTrajectorySpaceComp hc) R) :
    TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) (f' ∘ σ) ↦
      (manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) x : ℤ))
        (hX.morseBrokenTrajectorySpaceComp (ne_apply_of_comp rfl hc)) R :=
  (S'.reindex (criticalPointsEquivOfComp rfl)
      fun x ↦ congrArg Nat.cast (hX'.manifoldMorseIndex_criticalPointsEquivOfComp rfl x)).map
    (fun x y ↦ ContinuousMap.ofClass
      (hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c x y).symm)
    fun x z y u v ↦ by
    simp only [ContinuousMap.coe_ofClass, Homeomorph.symm_apply_eq, Homeomorph.apply_symm_apply,
      morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_morseBrokenTrajectorySpaceComp
        hX hX' hσX hc]

/-- The chains of the pullback of a twisting chain system are the push-forwards of its chains along
the inverses of the homeomorphisms of trajectory spaces. -/
@[simp]
theorem chainSystemPullback_chain
    (S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f' ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f' x : ℤ)) (hX'.morseBrokenTrajectorySpaceComp hc) R)
    (x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ)) :
    (hX.chainSystemPullback hX' hσX hc S').chain x y =
      cubicalChainSumMap R (ContinuousMap.ofClass
        (hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c x y).symm)
        (S'.chain (criticalPointsEquivOfComp rfl x) (criticalPointsEquivOfComp rfl y)) := by
  rw [chainSystemPullback]
  exact (TwistingChainSystem.map_chain _ _ _ _).trans
    (congrArg _ (TwistingChainSystem.reindex_chain _ _ _ x y))

/-- *The Barraud–Cornea cocycle of the pullback* of a twisting chain system, evaluated through
$`\theta \circ \sigma`, has at $`(x, y)` the entry at {lean}`(σ x, σ y)` of the Barraud–Cornea
cocycle of the system, evaluated through {lean}`θ`. -/
theorem barraudCorneaCocycle_chainSystemPullback_m
    (S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f' ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f' x : ℤ)) (hX'.morseBrokenTrajectorySpaceComp hc) R)
    (x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ)) :
    (hX.barraudCorneaCocycle ((isMorse_comp_diffeomorph_iff σ).2 hf)
        (Ioo_subset_closure_range_of_comp rfl hdense) (comp_apply_eq_of_comp rfl hθ)
        (ne_apply_of_comp rfl hc) (hX.chainSystemPullback hX' hσX hc S')).m x y =
      (hX'.barraudCorneaCocycle hf hdense hθ hc S').m (criticalPointsEquivOfComp rfl x)
        (criticalPointsEquivOfComp rfl y) := by
  rw [barraudCorneaCocycle_m, barraudCorneaCocycle_m, chainSystemPullback_chain,
    ← LinearMap.comp_apply, ← cubicalChainSumMap_comp]
  -- The evaluation of the preimage of a broken trajectory of `X'` is that of the trajectory.
  refine congrArg (cubicalChainSumMap R · _) (ContinuousMap.ext fun w ↦ ?_)
  have h := morseLoopEvaluation_comp_diffeomorph hX hX' hσX hf hdense hθ x y
    ((hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c x y).symm w)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) (f' ∘ σ))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f')]

/-- *The DG Morse complex under a diffeomorphism.* The DG Morse complex of $`f' \circ \sigma` of the
pullback of a twisting chain system {lean}`S'`, evaluated through $`\theta \circ \sigma`, is
isomorphic to the DG Morse complex of {lean}`f'` of {lean}`S'`, evaluated through {lean}`θ`, with
coefficients in every DG local system {lean}`𝓕` on $`(Y, y_0)`: the isomorphism sends
$`\alpha \otimes x` to $`\alpha \otimes \sigma x`. -/
def dgMorseComplexChainSystemPullbackIso
    (S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f' ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f' x : ℤ)) (hX'.morseBrokenTrajectorySpaceComp hc) R)
    (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseComplex ((isMorse_comp_diffeomorph_iff σ).2 hf)
        (Ioo_subset_closure_range_of_comp rfl hdense) (comp_apply_eq_of_comp rfl hθ)
        (ne_apply_of_comp rfl hc) (hX.chainSystemPullback hX' hσX hc S') 𝓕 ≅
      hX'.dgMorseComplex hf hdense hθ hc S' 𝓕 :=
  TwistingCocycle.twistedCochainComplexIsoOfEquiv (criticalPointsEquivOfComp rfl)
    (fun x ↦ congrArg Nat.cast (hX'.manifoldMorseIndex_criticalPointsEquivOfComp rfl x))
    (fun x y ↦ (barraudCorneaCocycle_chainSystemPullback_m hX hX' hσX hf hdense hc hθ S' x y).symm)
    𝓕.isDGRightModule

/-- The isomorphism of DG Morse complexes under a diffeomorphism is the isomorphism of twisted
complexes of the bijection of critical points. -/
@[simp]
theorem dgMorseComplexChainSystemPullbackIso_hom
    (S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f' ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f' x : ℤ)) (hX'.morseBrokenTrajectorySpaceComp hc) R)
    (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseComplexChainSystemPullbackIso hX' hσX hf hdense hc hθ S' 𝓕).hom =
      (TwistingCocycle.twistedCochainComplexIsoOfEquiv (criticalPointsEquivOfComp rfl)
        (fun x ↦ congrArg Nat.cast (hX'.manifoldMorseIndex_criticalPointsEquivOfComp rfl x))
        (fun x y ↦
          (barraudCorneaCocycle_chainSystemPullback_m hX hX' hσX hf hdense hc hθ S' x y).symm)
        𝓕.isDGRightModule).hom :=
  (rfl)

/-- The inverse of the isomorphism of DG Morse complexes under a diffeomorphism is the inverse of
the isomorphism of twisted complexes of the bijection of critical points. -/
@[simp]
theorem dgMorseComplexChainSystemPullbackIso_inv
    (S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f' ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f' x : ℤ)) (hX'.morseBrokenTrajectorySpaceComp hc) R)
    (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseComplexChainSystemPullbackIso hX' hσX hf hdense hc hθ S' 𝓕).inv =
      (TwistingCocycle.twistedCochainComplexIsoOfEquiv (criticalPointsEquivOfComp rfl)
        (fun x ↦ congrArg Nat.cast (hX'.manifoldMorseIndex_criticalPointsEquivOfComp rfl x))
        (fun x y ↦
          (barraudCorneaCocycle_chainSystemPullback_m hX hX' hσX hf hdense hc hθ S' x y).symm)
        𝓕.isDGRightModule).inv :=
  (rfl)

end IsAdaptedPseudoGradient

end TauCeti
