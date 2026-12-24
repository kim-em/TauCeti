/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PullbackGroupoid
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothable spaces

A topological space $`M` is *smoothable*, for a model with corners $`I` on $`H`, when it admits a
smooth structure compatible with its topology: some atlas of charts to $`H` makes it a $`C^{\infty}`
manifold for $`I` ({forward}`TauCeti.IsSmoothable` of $`I` and $`M`). The topology of $`M` is fixed;
only the atlas is chosen. This is the predicate of the smoothing problems of four-dimensional
topology, where a closed topological $`4`-manifold may or may not carry a smooth structure:
Freedman's fake projective plane $`{*}\mathbb{CP}^2` does not, and by Ruberman and Stern the
connected sum $`{*}\mathbb{RP}^4 \# {*}\mathbb{CP}^2` does.

Every $`C^{\infty}` manifold is smoothable ({forward}`TauCeti.IsSmoothable.of_isManifold`), and
smoothability is invariant under homeomorphisms ({forward}`Homeomorph.isSmoothable_congr`): a smooth
atlas of $`M` is pulled back along a homeomorphism $`N \simeq_{t} M` to a smooth atlas of $`N`
({name}`Homeomorph.pullback_isManifold`).

## Main definitions

* {forward}`TauCeti.IsSmoothable` of $`I` and $`M`: the space $`M` admits a $`C^{\infty}` manifold
  structure modelled on $`I`.

## Main results

* {forward}`TauCeti.isSmoothable_iff`: a smoothable space is one with a smooth atlas.
* {forward}`TauCeti.IsSmoothable.of_isManifold`: a $`C^{\infty}` manifold is smoothable.
* {forward}`TauCeti.IsSmoothable.of_homeomorph`, {forward}`Homeomorph.isSmoothable_congr`:
  smoothability is invariant under homeomorphisms.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [TopologicalSpace M] {N : Type*} [TopologicalSpace N]

/-- A topological space {lean}`M` is *smoothable* for the model {lean}`I` if it admits a smooth
structure: an atlas of charts to the model space for which {lean}`M` is a $`C^{\infty}` manifold.
The topology of {lean}`M` is the given one. -/
def IsSmoothable : Prop :=
  ∃ _ : ChartedSpace H M, IsManifold I ∞ M

variable {I M}

/-- A space is smoothable exactly when some atlas of charts to {lean}`H` makes it a $`C^{\infty}`
manifold for {lean}`I`. -/
theorem isSmoothable_iff : IsSmoothable I M ↔ ∃ _ : ChartedSpace H M, IsManifold I ∞ M :=
  Iff.rfl

/-- A $`C^{\infty}` manifold is smoothable. -/
theorem IsSmoothable.of_isManifold [ChartedSpace H M] [IsManifold I ∞ M] : IsSmoothable I M :=
  ⟨inferInstance, inferInstance⟩

/-- Smoothability is transported backwards along a homeomorphism: a smooth atlas of {lean}`M` pulls
back along {lean}`e : N ≃ₜ M` to a smooth atlas of {lean}`N`. -/
theorem IsSmoothable.of_homeomorph (h : IsSmoothable I M) (e : N ≃ₜ M) : IsSmoothable I N := by
  obtain ⟨_, _⟩ := h
  exact ⟨e.pullbackChartedSpace, Homeomorph.pullback_isManifold I ∞ e⟩

end TauCeti

namespace Homeomorph

open TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]

/-- Smoothability is invariant under homeomorphisms. -/
theorem isSmoothable_congr (e : N ≃ₜ M) : IsSmoothable I N ↔ IsSmoothable I M :=
  ⟨fun h => h.of_homeomorph e.symm, fun h => h.of_homeomorph e⟩

end Homeomorph
