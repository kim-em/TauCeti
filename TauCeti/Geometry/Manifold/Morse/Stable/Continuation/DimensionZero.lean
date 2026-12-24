/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Representing
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.DimensionZero
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuation along a map out of a zero-dimensional manifold

Let $`M` be a compact manifold modelled on a zero-dimensional space $`E`, a finite set of points,
such as the point $`\mathbb{R}^0`, and let $`f_1` be a Morse function on a compact boundaryless
manifold $`M'`, with a Morse–Smale pseudo-gradient $`X_1` adapted to it. Every function $`f_0` on
$`M` is a Morse function all of whose critical points have index $`0`, and every vector field $`X_0`
on $`M` is a pseudo-gradient adapted to it, with stable and unstable manifolds the points themselves
({module}`TauCeti.Geometry.Manifold.Morse.PseudoGradient.DimensionZero`), and Morse–Smale
({name}`TauCeti.IsAdaptedPseudoGradient.isMorseSmale_of_subsingleton`, in
{module}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.DimensionZero`). A map
$`\varphi : M \to M'` then picks finitely many points of $`M'`, possibly with repetitions. When
$`\varphi` is injective it is the inclusion of these points, and for a single point $`b` it is the
inclusion $`i : \{b\} \to M'` whose shriek map $`i_!` detects the classes living over the
fundamental class of $`M'` (Barraud–Damian–Humilière–Oancea).

This file supplies the Morse data along such a map.

* *Transversality.* The tangent spaces of $`M` are zero, so $`\varphi` is Morse–Smale for
  $`(X_0, X_1)` exactly when the tangent space of the stable manifold $`W^s_{X_1}(b)` is all of
  $`T_{\varphi y} M'` at every point $`y` of $`M` with $`\varphi y \in W^s_{X_1}(b)`. That tangent
  space has dimension $`n - \operatorname{ind}(b)`, so this says that $`\varphi` sends every point
  into the stable manifold of a critical point of index $`0`, the basin of attraction of a minimum
  ({name}`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_iff_of_subsingleton`). In particular a map
  onto critical points of index $`0` is Morse–Smale
  ({name}`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_of_subsingleton_of_forall_mem_criticalPoints`),
  and so is the constant map at almost every point
  ({name (scope := "TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Generic")}`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmaleMap_const`).
  These live with the rest of the Morse–Smale map API, in
  {module}`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold` and
  {module -checked}`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Generic`.
* *Representing continuation chain systems.* Every critical point of $`f_0` has index $`0`, so every
  continuation space along $`\varphi` is rigid, and a map out of a discrete space is smooth. So,
  with coefficients in a commutative ring $`k` whose only unit is $`1`, such as {lean}`ZMod 2`, the
  continuation spaces along a Morse–Smale $`\varphi` have fundamental classes, and between any
  twisting chain systems on the trajectory spaces of $`X_0` and of $`X_1` some continuation chain
  system represents them
  ({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_subsingleton`).
  These are the data of the continuation cocycle along $`\varphi`, and so of the direct map
  $`\varphi_* : H_*(M; \varphi^* \mathcal{F}) \to H_*(M'; \mathcal{F})` and the Umkehr map
  $`\varphi_! : H_*(M'; \mathcal{F}) \to H_{* - n}(M; \varphi^* \mathcal{F})` of DG Morse homology.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_subsingleton)}`IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_subsingleton`:
  along a Morse–Smale map out of a zero-dimensional manifold, the continuation spaces have
  fundamental classes, represented by a continuation chain system between any two twisting chain
  systems.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 10 (the direct and
  Umkehr maps along a map, through its continuation cocycle).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (the shriek map of the inclusion of a
  point and the classes living over the fundamental class).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Representing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Subsingleton E] {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {φ : C(M, M')} {c₀ c₁ : ι → ℝ}

/-- *Representing continuation chain systems along a map out of a zero-dimensional manifold.* Let
{lean}`M` be modelled on a zero-dimensional space, {lean}`X₀` a pseudo-gradient on {lean}`M` adapted
to {lean}`f₀`, {lean}`X₁` a Morse–Smale pseudo-gradient adapted to a Morse function {lean}`f₁` on
{lean}`M'`, and $`\varphi : M \to M'` a Morse–Smale map for $`(X_0, X_1)`, such as the inclusion of
a point lying in the basin of attraction of a minimum of {lean}`f₁`. Record broken half-trajectories
on countably many levels {lean}`c₀` and {lean}`c₁` avoiding the critical values. Let {lean}`k` be a
commutative ring whose only unit is $`1`, such as {lean}`ZMod 2`.

Then every continuation space $`N(x, y)` along {lean}`φ` has a class $`\nu x y` of
$`H_{\operatorname{ind} x - \operatorname{ind} y}(N(x, y), \partial N(x, y); k)` generating its
local homology at every configuration, its fundamental class, and for any twisting chain systems
{lean}`S₀` and {lean}`S₁` on the trajectory spaces of {lean}`X₀` and of {lean}`X₁` some continuation
chain system from {lean}`S₀` to {lean}`S₁` represents these classes: every critical point of
{lean}`f₀` has index $`0`, so every continuation space is rigid. -/
theorem IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_subsingleton
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₁ : hX₁.IsMorseSmale)
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] (k : Type)
    [CommRing k] [Subsingleton kˣ]
    (S₀ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
      (hX₀.morseBrokenTrajectorySpaceComp hc₀) k)
    (S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E') f₁ ↦
        TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) k) :
    ∃ ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
        ((TopPair.ofSubset
          (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat,
      (∀ x y, IsFundamentalClassRel (ν x y)) ∧
      ∃ T : ContinuationChainSystem
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁,
        T.IsRepresenting
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) ν :=
  have : DiscreteTopology M := ChartedSpace.discreteTopology E M
  h.exists_continuationChainSystem_isRepresenting_of_forall_le (isMorseSmale_of_subsingleton hX₀)
    h₁ isMorse_of_subsingleton contMDiff_of_discreteTopology hc₀ hc₁ k
    (fun x y ↦ by simp) S₀ S₁

end Representing

end IsAdaptedPseudoGradient

end TauCeti
