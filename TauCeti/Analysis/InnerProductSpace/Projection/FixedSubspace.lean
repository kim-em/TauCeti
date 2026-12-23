/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Projections onto subspaces fixed by linear isometries

Let $`K` be a subspace of an inner product space $`E` with an orthogonal projection, and let
$`f \colon E \to E` (a $`\Bbbk`-linear map) be a linear isometry fixing $`K` pointwise. Then $`f`
also maps $`K^\perp` into $`K^\perp`, because
$`\langle u, f(w)\rangle = \langle f(u), f(w)\rangle = \langle u, w\rangle` for $`u \in K`, so $`f`
commutes with the projection to $`K` ({name}`LinearMap.map_starProjection_eq_of_le_comap`) and the
projections of $`f(y)` and $`y` to $`K` agree. Surjectivity of $`f` is not needed.

Summing over a finite family of such isometries, the projection of $`\sum_{i \in s} U_i(y)` is
{name}`Finset.card` of $`s` times {name}`Submodule.starProjection` of $`K` applied to $`y`.

## Main results

* {forward}`Submodule.starProjection_linearIsometry_apply`:
  $`\operatorname{starProjection}_K(f(y)) = \operatorname{starProjection}_K(y)` when $`f` fixes $`K`
  pointwise.
* {forward}`Submodule.starProjection_sum_linearIsometry_apply`: the projection of a finite sum of
  such translates is {name}`Finset.card` of $`s` times the projection.

## References

The orbit-sum projection identity is adapted from Tau Ceti PR #48137 by suii00 (the proof here
instead uses {name}`LinearMap.map_starProjection_eq_of_le_comap`).
-/

public section

open scoped InnerProductSpace

namespace Submodule

variable {𝕜 E κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]

/-- A linear isometry fixing {lean}`K` pointwise commutes with the orthogonal projection to
{lean}`K` in the sense that {lean}`K.starProjection (f y) = K.starProjection y`. -/
theorem starProjection_linearIsometry_apply (f : E →ₗᵢ[𝕜] E) (hf : ∀ v ∈ K, f v = v) (y : E) :
    K.starProjection (f y) = K.starProjection y := by
  have hK : K ≤ K.comap f.toLinearMap := fun v hv ↦ by
    rwa [mem_comap, LinearIsometry.coe_toLinearMap, hf v hv]
  have hKperp : Kᗮ ≤ Kᗮ.comap f.toLinearMap := fun w hw ↦ by
    rw [mem_comap, mem_orthogonal]
    intro u hu
    rw [LinearIsometry.coe_toLinearMap, ← hf u hu, f.inner_map_map]
    exact (mem_orthogonal K w).1 hw u hu
  have h := f.toLinearMap.map_starProjection_eq_of_le_comap hK hKperp y
  rwa [LinearIsometry.coe_toLinearMap, hf _ (K.starProjection_apply_mem y), eq_comm] at h

/-- The orthogonal projection to {lean}`K` of a finite sum of translates of {lean}`y` by linear
isometries fixing {lean}`K` pointwise is the number of translates times the projection of {lean}`y`.
-/
theorem starProjection_sum_linearIsometry_apply (U : κ → E →ₗᵢ[𝕜] E) (s : Finset κ)
    (hU : ∀ i ∈ s, ∀ v ∈ K, U i v = v) (y : E) :
    K.starProjection (∑ i ∈ s, U i y) = s.card • K.starProjection y := by
  rw [map_sum, Finset.sum_congr rfl fun i hi ↦
    K.starProjection_linearIsometry_apply (U i) (hU i hi) y, Finset.sum_const]

end Submodule
