/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.Normed.Module.Bases.CoordinateLattice
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option doc.verso true

/-!
# Determinants of lattice-preserving orthogonal compressions

An auxiliary map that clears the compression into the coordinate lattice supplies a determinant
bound for the compression, in terms of the lower bound on the auxiliary determinant.

## References

* L. Sernau, [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit 72fead1,
  [New/OneLift/LiftVolumeHeight.lean](https://github.com/lsernau/grh-lean/blob/72fead1/New/OneLift/LiftVolumeHeight.lean)
  (the source's lemma bounding the $`p`-adic norm of the determinant of the lift compression).
-/

public section

namespace RingHom

open TauCeti

/-- If applying {lean}`Λ` after compressing {lean}`U` to {lean}`Z` preserves the coordinate lattice
on {lean}`Z`, then the lower bound {lean}`Real.exp (-c) ≤ ‖place (LinearMap.det Λ)‖` gives the upper
bound $`\exp c` for the determinant norm of the compression. -/
theorem norm_det_orthogonalCompression_le {ι 𝕜 E K : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedField K] [IsUltrametricDist K] (place : 𝕜 →+* K) (b : Module.Basis ι 𝕜 E)
    (Z : Submodule 𝕜 E) (U : Module.End 𝕜 E) (Λ : Module.End 𝕜 Z)
    (c : ℝ) (hdet : Real.exp (-c) ≤ ‖place (LinearMap.det Λ)‖)
    (hΛ_projection : ∀ z : Z, (z : E) ∈ coordinateIntegralLattice place b →
      ((Λ (Z.orthogonalProjectionOnto (U z)) : Z) : E) ∈ coordinateIntegralLattice place b) :
    ‖place (LinearMap.det (Z.orthogonalCompression U))‖ ≤ Real.exp c := by
  have hle := norm_det_le_inv_of_comp_preserves_coordinateIntegralLattice place b Z
    (Z.orthogonalCompression U) Λ (Real.exp_pos (-c)) hdet fun z hz ↦ by
      simpa only [Submodule.orthogonalCompression_apply] using hΛ_projection z hz
  simpa [Real.exp_neg] using hle

end RingHom
