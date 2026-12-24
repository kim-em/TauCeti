/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Flow
import TauCeti.Geometry.Manifold.Flow.Related
import scripts.DocRoles

set_option doc.verso true

/-!
# Related Morse–Bott pseudo-gradients

Let $`X` be a pseudo-gradient on $`B` adapted to $`f` in the Morse–Bott sense, $`Y` a
pseudo-gradient on $`Z` adapted in the Morse–Bott sense to some function $`g`, both on compact
boundaryless manifolds, and $`\pi : Z \to B` a differentiable map relating them:
$`d\pi(Y(z)) = X(\pi(z))` for every $`z`. Then $`\pi` carries the flow of $`Y` to the flow of $`X`
({forward}`TauCeti.IsBottAdaptedPseudoGradient.apply_flow`), and therefore the forward and backward
endpoint maps of $`Y` to those of $`X`. So for a set $`S` of points of $`B`, the stable and unstable
manifolds of $`\pi^{-1} S` for $`Y` are the preimages of those of $`S` for $`X`.

Two cases are used: a submersion $`\pi` with $`Y` a lift of $`X` adapted to $`f \circ \pi`
(the bundle transversality file), and a symmetry $`\pi : B \to B` of $`X` with $`Y = X`
(the symmetry file).

## Main results

In the namespace {name}`TauCeti.IsBottAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsBottAdaptedPseudoGradient.apply_flow)}`apply_flow`,
  {forward (full := TauCeti.IsBottAdaptedPseudoGradient.apply_stableEndpoint)}`apply_stableEndpoint`,
  {forward (full := TauCeti.IsBottAdaptedPseudoGradient.apply_unstableEndpoint)}`apply_unstableEndpoint`:
  $`\pi` intertwines the flows and the endpoint maps.
* {forward (full := TauCeti.IsBottAdaptedPseudoGradient.biUnion_stableSet_preimage)}`biUnion_stableSet_preimage`,
  {forward (full := TauCeti.IsBottAdaptedPseudoGradient.biUnion_unstableSet_preimage)}`biUnion_unstableSet_preimage`:
  the stable and unstable manifolds of the preimage of a set are the preimages of its stable and
  unstable manifolds.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ, F) ∞ Z]
  [CompactSpace B] [T2Space B] [CompactSpace Z] [T2Space Z]
  {f : B → ℝ} {g : Z → ℝ} {X : (x : B) → TangentSpace 𝓘(ℝ, E) x}
  {Y : (z : Z) → TangentSpace 𝓘(ℝ, F) z} {π : Z → B}

namespace IsBottAdaptedPseudoGradient

variable (hX : IsBottAdaptedPseudoGradient f X)
  (hY : IsBottAdaptedPseudoGradient g Y) (hπ : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, E) π)
  (hYX : ∀ z, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z (Y z) = X (π z))
include hX hY hπ hYX

/-- *Related flows.* If $`d\pi` carries {lean}`Y` to {lean}`X`, then {lean}`π` carries the flow of
{lean}`Y` to the flow of {lean}`X`. -/
theorem apply_flow (t : ℝ) (z : Z) : π (hY.flow t z) = hX.flow t (π z) := by
  rw [hY.flow_apply, hX.flow_apply, ← flowOf_apply, ← flowOf_apply]
  exact hπ.apply_flowOf (hX.contMDiff.of_le (by simp)) hYX
    (hY.isCompleteVectorField.mem_flowDomain t z)

/-- *The forward endpoint of a trajectory of {lean}`Y` lies over the forward endpoint of its
image.* -/
theorem apply_stableEndpoint (z : Z) : π (hY.stableEndpoint z) = hX.stableEndpoint (π z) := by
  refine tendsto_nhds_unique ?_ (hX.tendsto_flow_stableEndpoint (π z))
  refine ((hπ.continuous.tendsto _).comp (hY.tendsto_flow_stableEndpoint z)).congr fun t ↦ ?_
  rw [comp_apply, hX.apply_flow hY hπ hYX]

/-- *The backward endpoint of a trajectory of {lean}`Y` lies over the backward endpoint of its
image.* -/
theorem apply_unstableEndpoint (z : Z) :
    π (hY.unstableEndpoint z) = hX.unstableEndpoint (π z) := by
  refine tendsto_nhds_unique ?_ (hX.tendsto_flow_unstableEndpoint (π z))
  refine ((hπ.continuous.tendsto _).comp (hY.tendsto_flow_unstableEndpoint z)).congr fun t ↦ ?_
  rw [comp_apply, hX.apply_flow hY hπ hYX]

/-- *The stable manifold of a preimage is the preimage of the stable manifold.* For a set {lean}`S`
of points of {lean}`B`, the points of {lean}`Z` whose trajectory converges forward to a point of
$`\pi^{-1} S` are those lying over the stable manifold of {lean}`S`. -/
theorem biUnion_stableSet_preimage (S : Set B) :
    ⋃ p ∈ π ⁻¹' S, hY.flow.stableSet p = π ⁻¹' ⋃ q ∈ S, hX.flow.stableSet q := by
  ext z
  rw [mem_preimage, hY.mem_biUnion_stableSet_iff, hX.mem_biUnion_stableSet_iff, mem_preimage,
    hX.apply_stableEndpoint hY hπ hYX]

/-- *The unstable manifold of a preimage is the preimage of the unstable manifold.* -/
theorem biUnion_unstableSet_preimage (S : Set B) :
    ⋃ p ∈ π ⁻¹' S, hY.flow.unstableSet p = π ⁻¹' ⋃ q ∈ S, hX.flow.unstableSet q := by
  ext z
  rw [mem_preimage, hY.mem_biUnion_unstableSet_iff, hX.mem_biUnion_unstableSet_iff, mem_preimage,
    hX.apply_unstableEndpoint hY hπ hYX]

end IsBottAdaptedPseudoGradient

end TauCeti
